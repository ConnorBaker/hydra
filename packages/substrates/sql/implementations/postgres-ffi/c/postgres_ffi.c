#define _POSIX_C_SOURCE 200809L
#include <errno.h>
#include <fcntl.h>
#include <lean/lean.h>
#include <libpq-fe.h>
#include <limits.h>
#include <poll.h>
#include <pthread.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <strings.h>
#include <sys/stat.h>
#include <time.h>
#include <unistd.h>

#ifdef __APPLE__
#define HYDRA_STAT_MTIME_SEC(st) ((int64_t)(st).st_mtimespec.tv_sec)
#define HYDRA_STAT_MTIME_NSEC(st) ((int64_t)(st).st_mtimespec.tv_nsec)
#else
#define HYDRA_STAT_MTIME_SEC(st) ((int64_t)(st).st_mtim.tv_sec)
#define HYDRA_STAT_MTIME_NSEC(st) ((int64_t)(st).st_mtim.tv_nsec)
#endif

#define HYDRA_PG_STMT_CACHE_CAP 64

typedef struct {
  int occupied;
  char name[16];
  char *sql;
  size_t sql_len;
  int nparams;
  Oid *oids;
  uint64_t last_used;
} hydra_pg_stmt_slot;

typedef struct {
  pthread_mutex_t mu;
  PGconn *conn;
  int closed;
  int saw_warning;
  char *service_file;
  int have_stat;
  dev_t dev;
  ino_t ino;
  int64_t mtime_sec;
  int64_t mtime_nsec;
  int64_t size;
  mode_t mode;
  hydra_pg_stmt_slot stmt_cache[HYDRA_PG_STMT_CACHE_CAP];
  uint64_t stmt_lru_tick;
} hydra_pg_conn;

static void clear_stmt_slot(hydra_pg_stmt_slot *slot) {
  slot->occupied = 0;
  free(slot->sql);
  slot->sql = NULL;
  slot->sql_len = 0;
  slot->nparams = 0;
  free(slot->oids);
  slot->oids = NULL;
  slot->last_used = 0;
}

static void clear_stmt_cache(hydra_pg_conn *c) {
  for (int i = 0; i < HYDRA_PG_STMT_CACHE_CAP; ++i) {
    clear_stmt_slot(&c->stmt_cache[i]);
  }
  c->stmt_lru_tick = 0;
}

static pthread_once_t g_pg_class_once = PTHREAD_ONCE_INIT;
static lean_external_class *g_pg_conn_class = NULL;

static void wipe_and_free(char *buf, size_t len) {
  if (!buf) return;
  volatile char *p = (volatile char *)buf;
  for (size_t i = 0; i < len; ++i) p[i] = 0;
  free(buf);
}

static void pg_conn_finalize(void *p) {
  hydra_pg_conn *c = (hydra_pg_conn *)p;
  if (!c) return;
  if (c->conn) {
    PQfinish(c->conn);
    c->conn = NULL;
  }
  clear_stmt_cache(c);
  c->closed = 1;
  free(c->service_file);
  c->service_file = NULL;
  pthread_mutex_destroy(&c->mu);
  free(c);
}

static void noop_foreach(void *p, b_lean_obj_arg a) {
  (void)p;
  (void)a;
}

static void init_pg_class(void) {
  g_pg_conn_class = lean_register_external_class(pg_conn_finalize, noop_foreach);
}

static lean_external_class *pg_conn_class(void) {
  pthread_once(&g_pg_class_once, init_pg_class);
  return g_pg_conn_class;
}

static lean_obj_res mk_user_error(const char *msg) {
  return lean_io_result_mk_error(lean_mk_io_user_error(lean_mk_string(msg ? msg : "PostgreSQL error")));
}

static int cstr_has_embedded_nul(b_lean_obj_arg s) {
  const char *cstr = lean_string_cstr(s);
  size_t sz = lean_string_size(s);
  return sz == 0 || strlen(cstr) != sz - 1;
}

static void pg_notice_receiver(void *arg, const PGresult *res) {
  hydra_pg_conn *c = (hydra_pg_conn *)arg;
  if (!c || !res) return;
  const char *sev = PQresultErrorField(res, PG_DIAG_SEVERITY_NONLOCALIZED);
  if (!sev) sev = PQresultErrorField(res, PG_DIAG_SEVERITY);
  if (!sev) {
    c->saw_warning = 1;
    return;
  }
  if (strcmp(sev, "WARNING") == 0 || strcmp(sev, "ERROR") == 0 ||
      strcmp(sev, "FATAL") == 0 || strcmp(sev, "PANIC") == 0) {
    c->saw_warning = 1;
  }
}

typedef struct {
  char *data;
  size_t len;
  size_t cap;
} str_buf;

static int buf_append(str_buf *b, const char *s, size_t n) {
  if (n == 0) return 1;
  if (n > ((size_t)-1) - b->len - 1) return 0;
  if (b->len + n + 1 > b->cap) {
    size_t ncap = b->cap == 0 ? 256 : b->cap;
    while (ncap < b->len + n + 1) {
      if (ncap > ((size_t)-1) / 2) return 0;
      ncap *= 2;
    }
    char *nd = (char *)realloc(b->data, ncap);
    if (!nd) return 0;
    b->data = nd;
    b->cap = ncap;
  }
  memcpy(b->data + b->len, s, n);
  b->len += n;
  b->data[b->len] = '\0';
  return 1;
}

static int is_ascii_ws(char ch) {
  return ch == ' ' || ch == '\t' || ch == '\n' || ch == '\r' || ch == '\v' || ch == '\f';
}

static lean_obj_res buf_to_trimmed_lean_string(const str_buf *b) {
  if (!b->data || b->len == 0) return lean_mk_string("");
  size_t start = 0;
  size_t end = b->len;
  while (start < end && is_ascii_ws(b->data[start])) start++;
  while (end > start && is_ascii_ws(b->data[end - 1])) end--;
  return lean_mk_string_from_bytes(b->data + start, end - start);
}

static lean_obj_res mk_pg_result_error(const char *prefix, const PGresult *res) {
  const char *sqlstate = res ? PQresultErrorField(res, PG_DIAG_SQLSTATE) : NULL;
  const char *primary = res ? PQresultErrorField(res, PG_DIAG_MESSAGE_PRIMARY) : NULL;
  char buf[512];
  if (sqlstate && primary) {
    snprintf(buf, sizeof(buf), "%s (SQLSTATE %s): %s", prefix, sqlstate, primary);
  } else if (sqlstate) {
    snprintf(buf, sizeof(buf), "%s (SQLSTATE %s)", prefix, sqlstate);
  } else if (primary) {
    snprintf(buf, sizeof(buf), "%s: %s", prefix, primary);
  } else {
    snprintf(buf, sizeof(buf), "%s", prefix);
  }
  return mk_user_error(buf);
}

lean_obj_res hydra_pg_check_service_permissions(b_lean_obj_arg service_file_obj,
                                                b_lean_obj_arg service_obj) {
  if (cstr_has_embedded_nul(service_file_obj) || cstr_has_embedded_nul(service_obj)) {
    return mk_user_error("PostgreSQL service configuration contains embedded NUL byte");
  }
  const char *service_file = lean_string_cstr(service_file_obj);
  const char *service = lean_string_cstr(service_obj);
  int fd = open(service_file, O_RDONLY | O_NONBLOCK);
  if (fd < 0) {
    return lean_io_result_mk_ok(lean_box(0));
  }
  struct stat st;
  if (fstat(fd, &st) != 0) {
    close(fd);
    return mk_user_error("failed to inspect PostgreSQL service configuration file");
  }
  if (!S_ISREG(st.st_mode)) {
    close(fd);
    return mk_user_error("PostgreSQL service configuration must be a regular file");
  }
  if ((st.st_mode & 0077) == 0) {
    close(fd);
    return lean_io_result_mk_ok(lean_box(0));
  }
  FILE *f = fdopen(fd, "r");
  if (!f) {
    close(fd);
    return lean_io_result_mk_ok(lean_box(0));
  }
  char *line = NULL;
  size_t line_cap = 0;
  ssize_t nread;
  int in_section = 0;
  int saw_password = 0;
  size_t service_len = strlen(service);
  while ((nread = getline(&line, &line_cap, f)) != -1) {
    if (memchr(line, '\0', (size_t)nread) != NULL) break;
    size_t start = 0;
    size_t end = (size_t)nread;
    while (start < end && is_ascii_ws(line[start])) start++;
    while (end > start && is_ascii_ws(line[end - 1])) end--;
    if (start == end || line[start] == '#') continue;
    if (line[start] == '[') {
      if (line[end - 1] != ']') break;
      if (in_section) break;
      size_t hdr_len = (end - 1) - (start + 1);
      if (hdr_len == service_len && memcmp(line + start + 1, service, hdr_len) == 0) {
        in_section = 1;
      }
      continue;
    }
    if (!in_section) continue;
    char *eq = (char *)memchr(line + start, '=', end - start);
    if (!eq) continue;
    size_t k_end = (size_t)(eq - line);
    while (k_end > start && is_ascii_ws(line[k_end - 1])) k_end--;
    if (k_end - start == 8 && strncasecmp(line + start, "password", 8) == 0) {
      saw_password = 1;
      break;
    }
  }
  if (line) wipe_and_free(line, line_cap);
  fclose(f);
  if (saw_password) {
    return mk_user_error("PostgreSQL service configuration file with inline password must not be group- or world-accessible");
  }
  return lean_io_result_mk_ok(lean_box(0));
}

static int append_pg_kv(char **keys, char **vals, size_t *count, const char *k, const char *v) {
  char *kd = strdup(k);
  char *vd = strdup(v);
  if (!kd || !vd) {
    free(kd);
    if (vd) wipe_and_free(vd, strlen(vd));
    return 0;
  }
  keys[*count] = kd;
  vals[*count] = vd;
  (*count)++;
  return 1;
}

static uint64_t mono_ns(void) {
  struct timespec ts;
  clock_gettime(CLOCK_MONOTONIC, &ts);
  return (uint64_t)ts.tv_sec * 1000000000ULL + (uint64_t)ts.tv_nsec;
}

static int poll_pg_connect_socket(int sock, short events, uint64_t deadline_ns) {
  for (;;) {
    uint64_t now = mono_ns();
    if (now >= deadline_ns) return 0;
    uint64_t rem_ms = (deadline_ns - now + 999999ULL) / 1000000ULL;
    if (rem_ms > (uint64_t)INT_MAX) rem_ms = (uint64_t)INT_MAX;
    struct pollfd pfd;
    pfd.fd = sock;
    pfd.events = events;
    pfd.revents = 0;
    int rc = poll(&pfd, 1, (int)rem_ms);
    if (rc < 0) {
      if (errno == EINTR) continue;
      return -1;
    }
    if (rc == 0) return 0;
    if (pfd.revents & POLLNVAL) return -1;
    return (int)pfd.revents;
  }
}

static int buf_append_quoted_conninfo_kv(str_buf *b, const char *k, const char *v) {
  if (b->len > 0 && !buf_append(b, " ", 1)) return 0;
  if (!buf_append(b, k, strlen(k))) return 0;
  if (!buf_append(b, "='", 2)) return 0;
  for (const char *p = v; *p != '\0'; ++p) {
    if (*p == '\'' || *p == '\\') {
      if (!buf_append(b, "\\", 1)) return 0;
    }
    if (!buf_append(b, p, 1)) return 0;
  }
  if (!buf_append(b, "'", 1)) return 0;
  return 1;
}

static int has_pg_key_ci(char **keys, size_t count, const char *kw) {
  for (size_t i = 0; i < count; ++i) {
    if (strcasecmp(keys[i], kw) == 0) return 1;
  }
  return 0;
}

static const char *fallback_for_env_kw(const char *kw, const char *compiled) {
  if (compiled != NULL) return compiled;
  if (strcasecmp(kw, "sslcertmode") == 0) return "allow";
  if (strcasecmp(kw, "require_auth") == 0) return "password,md5,gss,sspi,scram-sha-256,none";
  if (strcasecmp(kw, "min_protocol_version") == 0) return "3.0";
  if (strcasecmp(kw, "max_protocol_version") == 0) return "latest";
  return "";
}

__attribute__((constructor))
static void hydra_pg_scrub_ambient_service_env(void) {
  unsetenv("PGSERVICE");
  unsetenv("PGSERVICEFILE");
}

static int build_isolated_conninfo(char **keys, char **vals, size_t count, str_buf *ci) {
  for (size_t i = 0; i < count; ++i) {
    if (!buf_append_quoted_conninfo_kv(ci, keys[i], vals[i])) return 0;
  }
  PQconninfoOption *opts = PQconndefaults();
  if (!opts) return 0;
  int ok = 1;
  for (PQconninfoOption *opt = opts; opt->keyword != NULL; ++opt) {
    if (opt->envvar == NULL) continue;
    if (strcasecmp(opt->keyword, "service") == 0) continue;
    if (getenv(opt->envvar) == NULL) continue;
    if (has_pg_key_ci(keys, count, opt->keyword)) continue;
    const char *val = fallback_for_env_kw(opt->keyword, opt->compiled);
    if (!buf_append_quoted_conninfo_kv(ci, opt->keyword, val)) {
      ok = 0;
      break;
    }
  }
  PQconninfoFree(opts);
  return ok && ci->data != NULL;
}

static lean_obj_res hydra_pg_open_impl(b_lean_obj_arg service_file_obj, b_lean_obj_arg service_obj,
                                       uint32_t connect_timeout_sec, int use_deadline_ms,
                                       uint32_t timeout_ms) {
  uint64_t deadline_ns = use_deadline_ms ? (mono_ns() + (uint64_t)timeout_ms * 1000000ULL) : 0;
  const char *ambient_pgservice = getenv("PGSERVICE");
  if (ambient_pgservice != NULL && ambient_pgservice[0] != '\0') {
    return mk_user_error("ambient PGSERVICE environment variable is not permitted");
  }
  if (cstr_has_embedded_nul(service_file_obj) || cstr_has_embedded_nul(service_obj)) {
    return mk_user_error("PostgreSQL service configuration contains embedded NUL byte");
  }
  const char *service_file = lean_string_cstr(service_file_obj);
  const char *service = lean_string_cstr(service_obj);

  char timeout_buf[32];
  snprintf(timeout_buf, sizeof(timeout_buf), "%u", (unsigned)connect_timeout_sec);

  int fd = open(service_file, O_RDONLY | O_NONBLOCK);
  if (fd < 0) {
    return mk_user_error("failed to open PostgreSQL service configuration file");
  }
  struct stat st;
  if (fstat(fd, &st) != 0) {
    close(fd);
    return mk_user_error("failed to inspect PostgreSQL service configuration file");
  }
  if (!S_ISREG(st.st_mode)) {
    close(fd);
    return mk_user_error("PostgreSQL service configuration must be a regular file");
  }
  FILE *f = fdopen(fd, "r");
  if (!f) {
    close(fd);
    return mk_user_error("failed to open PostgreSQL service configuration file");
  }

  size_t count = 0;
  size_t cap = 32;
  char **keys = (char **)calloc(cap, sizeof(char *));
  char **vals = (char **)calloc(cap, sizeof(char *));
  if (!keys || !vals) {
    free(keys);
    free(vals);
    fclose(f);
    return mk_user_error("out of memory reading PostgreSQL service configuration");
  }

  char *line = NULL;
  size_t line_cap = 0;
  ssize_t nread;
  int in_section = 0;
  int found_section = 0;
  int has_timeout = 0;
  int has_keepalives = 0;
  int has_keepalives_idle = 0;
  int has_keepalives_interval = 0;
  int has_keepalives_count = 0;
  int has_tcp_user_timeout = 0;
  int saw_password = 0;
  int have_stat = 1;
  const char *parse_err = NULL;
  size_t service_len = strlen(service);

  while ((nread = getline(&line, &line_cap, f)) != -1) {
    if (memchr(line, '\0', (size_t)nread) != NULL) {
      parse_err = "PostgreSQL service configuration contains embedded NUL byte";
      break;
    }
    size_t start = 0;
    size_t end = (size_t)nread;
    while (start < end && is_ascii_ws(line[start])) start++;
    while (end > start && is_ascii_ws(line[end - 1])) end--;
    if (start == end || line[start] == '#') continue;

    if (line[start] == '[') {
      if (line[end - 1] != ']') {
        parse_err = "malformed section header in PostgreSQL service configuration";
        break;
      }
      if (in_section) break;
      size_t hdr_len = (end - 1) - (start + 1);
      if (hdr_len == service_len && memcmp(line + start + 1, service, hdr_len) == 0) {
        in_section = 1;
        found_section = 1;
      }
      continue;
    }

    if (!in_section) continue;

    char *eq = (char *)memchr(line + start, '=', end - start);
    if (!eq) {
      parse_err = "malformed entry in PostgreSQL service configuration";
      break;
    }
    size_t k_end = (size_t)(eq - line);
    while (k_end > start && is_ascii_ws(line[k_end - 1])) k_end--;
    if (k_end == start) {
      parse_err = "empty key in PostgreSQL service configuration";
      break;
    }
    for (size_t j = start; j < k_end; ++j) {
      unsigned char ch = (unsigned char)line[j];
      if (!((ch >= 'a' && ch <= 'z') || (ch >= 'A' && ch <= 'Z') ||
            (ch >= '0' && ch <= '9') || ch == '_')) {
        parse_err = "invalid character in PostgreSQL service key";
        break;
      }
    }
    if (parse_err) break;

    size_t v_start = (size_t)(eq - line) + 1;
    while (v_start < end && is_ascii_ws(line[v_start])) v_start++;

    size_t k_len = k_end - start;
    size_t v_len = end - v_start;
    char *k_dup = (char *)malloc(k_len + 1);
    char *v_dup = (char *)malloc(v_len + 1);
    if (!k_dup || !v_dup) {
      free(k_dup);
      wipe_and_free(v_dup, v_len);
      parse_err = "out of memory parsing PostgreSQL service configuration";
      break;
    }
    memcpy(k_dup, line + start, k_len);
    k_dup[k_len] = '\0';
    memcpy(v_dup, line + v_start, v_len);
    v_dup[v_len] = '\0';

    if (strcasecmp(k_dup, "password") == 0) {
      saw_password = 1;
    }
    if (strcasecmp(k_dup, "service") == 0) {
      free(k_dup);
      wipe_and_free(v_dup, v_len);
      continue;
    }
    if (strcasecmp(k_dup, "connect_timeout") == 0) {
      has_timeout = 1;
    } else if (strcasecmp(k_dup, "keepalives") == 0) {
      has_keepalives = 1;
    } else if (strcasecmp(k_dup, "keepalives_idle") == 0) {
      has_keepalives_idle = 1;
    } else if (strcasecmp(k_dup, "keepalives_interval") == 0) {
      has_keepalives_interval = 1;
    } else if (strcasecmp(k_dup, "keepalives_count") == 0) {
      has_keepalives_count = 1;
    } else if (strcasecmp(k_dup, "tcp_user_timeout") == 0) {
      has_tcp_user_timeout = 1;
    }

    if (count + 8 >= cap) {
      size_t ncap = cap * 2;
      char **nkeys = (char **)realloc(keys, ncap * sizeof(char *));
      char **nvals = (char **)realloc(vals, ncap * sizeof(char *));
      if (!nkeys || !nvals) {
        if (nkeys) keys = nkeys;
        if (nvals) vals = nvals;
        free(k_dup);
        wipe_and_free(v_dup, v_len);
        parse_err = "out of memory resizing PostgreSQL parameters";
        break;
      }
      keys = nkeys;
      vals = nvals;
      cap = ncap;
    }
    keys[count] = k_dup;
    vals[count] = v_dup;
    count++;
  }

  if (line) wipe_and_free(line, line_cap);
  fclose(f);

  if (!parse_err && !found_section) {
    parse_err = "PostgreSQL connection failed for configured libpq service";
  }
  if (!parse_err && saw_password && (!have_stat || !S_ISREG(st.st_mode) || (st.st_mode & 0077) != 0)) {
    parse_err = "PostgreSQL service configuration file with inline password must not be group- or world-accessible";
  }

  PGconn *conn = NULL;
  if (!parse_err) {
    if (!has_timeout && !append_pg_kv(keys, vals, &count, "connect_timeout", timeout_buf)) {
      parse_err = "out of memory appending PostgreSQL connect_timeout";
    }
    if (!parse_err && !has_keepalives && !append_pg_kv(keys, vals, &count, "keepalives", "1")) {
      parse_err = "out of memory appending PostgreSQL keepalives";
    }
    if (!parse_err && !has_keepalives_idle && !append_pg_kv(keys, vals, &count, "keepalives_idle", "5")) {
      parse_err = "out of memory appending PostgreSQL keepalives_idle";
    }
    if (!parse_err && !has_keepalives_interval && !append_pg_kv(keys, vals, &count, "keepalives_interval", "2")) {
      parse_err = "out of memory appending PostgreSQL keepalives_interval";
    }
    if (!parse_err && !has_keepalives_count && !append_pg_kv(keys, vals, &count, "keepalives_count", "3")) {
      parse_err = "out of memory appending PostgreSQL keepalives_count";
    }
    if (!parse_err && !has_tcp_user_timeout && !append_pg_kv(keys, vals, &count, "tcp_user_timeout", "15000")) {
      parse_err = "out of memory appending PostgreSQL tcp_user_timeout";
    }
    if (!parse_err) {
      str_buf ci = { NULL, 0, 0 };
      if (!build_isolated_conninfo(keys, vals, count, &ci)) {
        if (ci.data) wipe_and_free(ci.data, ci.cap);
        parse_err = "out of memory building PostgreSQL connection string";
      } else {
        conn = use_deadline_ms ? PQconnectStart(ci.data) : PQconnectdb(ci.data);
        wipe_and_free(ci.data, ci.cap);
      }
    }
  }

  for (size_t i = 0; i < count; ++i) {
    free(keys[i]);
    if (vals[i]) wipe_and_free(vals[i], strlen(vals[i]));
  }
  free(keys);
  free(vals);

  if (parse_err) {
    if (conn) PQfinish(conn);
    return mk_user_error(parse_err);
  }
  if (!conn) {
    return mk_user_error("PostgreSQL connection allocation failed");
  }
  if (use_deadline_ms && PQstatus(conn) != CONNECTION_BAD) {
    PostgresPollingStatusType flag = PGRES_POLLING_WRITING;
    int timed_out = 0;
    int poll_failed = 0;
    while (flag != PGRES_POLLING_OK && flag != PGRES_POLLING_FAILED) {
      if (mono_ns() >= deadline_ns) {
        timed_out = 1;
        break;
      }
      int sock = PQsocket(conn);
      if (sock < 0) {
        poll_failed = 1;
        break;
      }
      short ev = (flag == PGRES_POLLING_READING) ? POLLIN : POLLOUT;
      int rev = poll_pg_connect_socket(sock, ev, deadline_ns);
      if (rev == 0) {
        timed_out = 1;
        break;
      }
      if (rev < 0) {
        poll_failed = 1;
        break;
      }
      flag = PQconnectPoll(conn);
    }
    if (timed_out) {
      PQfinish(conn);
      return mk_user_error("PostgreSQL read deadline expired");
    }
    if (poll_failed) {
      PQfinish(conn);
      return mk_user_error("PostgreSQL connection failed for configured libpq service");
    }
  }
  if (PQstatus(conn) != CONNECTION_OK) {
    /* Zero credential logging: never echo service file contents, hosts, or raw PQerrorMessage. */
    const char *raw = PQerrorMessage(conn);
    const char *reason = (raw && strstr(raw, "session is read-only") != NULL)
      ? "PostgreSQL connection failed for configured libpq service: session is read-only"
      : (raw && strstr(raw, "timeout expired") != NULL)
        ? "PostgreSQL connection failed for configured libpq service: timeout expired"
        : "PostgreSQL connection failed for configured libpq service";
    PQfinish(conn);
    return mk_user_error(reason);
  }

  hydra_pg_conn *c = (hydra_pg_conn *)calloc(1, sizeof(hydra_pg_conn));
  if (!c) {
    PQfinish(conn);
    return mk_user_error("out of memory allocating PostgreSQL connection");
  }
  if (pthread_mutex_init(&c->mu, NULL) != 0) {
    free(c);
    PQfinish(conn);
    return mk_user_error("failed to initialize PostgreSQL connection mutex");
  }
  c->service_file = strdup(service_file);
  if (!c->service_file) {
    pthread_mutex_destroy(&c->mu);
    free(c);
    PQfinish(conn);
    return mk_user_error("out of memory copying PostgreSQL service path");
  }
  c->have_stat = have_stat;
  if (have_stat) {
    c->dev = st.st_dev;
    c->ino = st.st_ino;
    c->mtime_sec = HYDRA_STAT_MTIME_SEC(st);
    c->mtime_nsec = HYDRA_STAT_MTIME_NSEC(st);
    c->size = (int64_t)st.st_size;
    c->mode = st.st_mode;
  }
  c->conn = conn;
  c->closed = 0;
  c->saw_warning = 0;
  for (int i = 0; i < HYDRA_PG_STMT_CACHE_CAP; ++i) {
    snprintf(c->stmt_cache[i].name, sizeof(c->stmt_cache[i].name), "hydra_p%d", i);
  }
  PQsetNoticeReceiver(conn, pg_notice_receiver, c);
  return lean_io_result_mk_ok(lean_alloc_external(pg_conn_class(), c));
}

lean_obj_res hydra_pg_open(b_lean_obj_arg service_file_obj, b_lean_obj_arg service_obj,
                           uint32_t connect_timeout_sec) {
  return hydra_pg_open_impl(service_file_obj, service_obj, connect_timeout_sec, 0, 0);
}

/* Note: PQconnectStart performs synchronous getaddrinfo() DNS resolution when
 * `host` is a hostname rather than an IP literal (`hostaddr`), so callers needing
 * strict connect deadlines should supply numeric IP literals via hostaddr/host. */
lean_obj_res hydra_pg_open_timeout(b_lean_obj_arg service_file_obj, b_lean_obj_arg service_obj,
                                   uint32_t timeout_ms) {
  uint64_t sec64 = ((uint64_t)timeout_ms + 999ULL) / 1000ULL;
  if (sec64 < 1ULL) sec64 = 1ULL;
  if (sec64 > (uint64_t)INT_MAX) sec64 = (uint64_t)INT_MAX;
  return hydra_pg_open_impl(service_file_obj, service_obj, (uint32_t)sec64, 1, timeout_ms);
}

lean_obj_res hydra_pg_close(b_lean_obj_arg conn_obj) {
  hydra_pg_conn *c = (hydra_pg_conn *)lean_get_external_data(conn_obj);
  pthread_mutex_lock(&c->mu);
  if (!c->closed && c->conn) {
    PQfinish(c->conn);
    c->conn = NULL;
    c->closed = 1;
  }
  clear_stmt_cache(c);
  pthread_mutex_unlock(&c->mu);
  return lean_io_result_mk_ok(lean_box(0));
}

static int append_pg_tuples(const PGresult *res, str_buf *out, int *any_row) {
  int nrows = PQntuples(res);
  int ncols = PQnfields(res);
  for (int r = 0; r < nrows; ++r) {
    if (*any_row) {
      if (!buf_append(out, "\n", 1)) {
        return 0;
      }
    }
    *any_row = 1;
    for (int col = 0; col < ncols; ++col) {
      if (col > 0) {
        if (!buf_append(out, "|", 1)) {
          return 0;
        }
      }
      if (!PQgetisnull(res, r, col)) {
        const char *val = PQgetvalue(res, r, col);
        int len = PQgetlength(res, r, col);
        if (val && len > 0) {
          if (!buf_append(out, val, (size_t)len)) {
            return 0;
          }
        }
      }
    }
  }
  return 1;
}

static lean_obj_res format_pg_tuples(const PGresult *res) {
  str_buf out = { NULL, 0, 0 };
  int any_row = 0;
  if (!append_pg_tuples(res, &out, &any_row)) {
    free(out.data);
    return mk_user_error("out of memory formatting PostgreSQL rows");
  }
  lean_obj_res s = buf_to_trimmed_lean_string(&out);
  free(out.data);
  return lean_io_result_mk_ok(s);
}

static lean_obj_res format_pg_row_array(const PGresult *res) {
  int nrows = PQntuples(res);
  int ncols = PQnfields(res);
  lean_obj_res arr = lean_alloc_array(0, (size_t)nrows);
  str_buf row = { NULL, 0, 0 };
  for (int r = 0; r < nrows; ++r) {
    row.len = 0;
    if (row.data) row.data[0] = '\0';
    for (int col = 0; col < ncols; ++col) {
      if (col > 0) {
        if (!buf_append(&row, "|", 1)) {
          free(row.data);
          lean_dec_ref(arr);
          return mk_user_error("out of memory formatting PostgreSQL rows");
        }
      }
      if (!PQgetisnull(res, r, col)) {
        const char *val = PQgetvalue(res, r, col);
        int len = PQgetlength(res, r, col);
        if (val && len > 0) {
          if (!buf_append(&row, val, (size_t)len)) {
            free(row.data);
            lean_dec_ref(arr);
            return mk_user_error("out of memory formatting PostgreSQL rows");
          }
        }
      }
    }
    lean_obj_res s = (row.data && row.len > 0)
      ? lean_mk_string_from_bytes(row.data, row.len)
      : lean_mk_string("");
    arr = lean_array_push(arr, s);
  }
  free(row.data);
  return lean_io_result_mk_ok(arr);
}

static lean_obj_res format_pg_cell_array(const PGresult *res) {
  int nrows = PQntuples(res);
  int ncols = PQnfields(res);
  lean_obj_res rows = lean_alloc_array(0, (size_t)nrows);
  for (int r = 0; r < nrows; ++r) {
    lean_obj_res row = lean_alloc_array(0, (size_t)ncols);
    for (int col = 0; col < ncols; ++col) {
      lean_obj_res cell;
      if (PQgetisnull(res, r, col)) {
        cell = lean_box(0);
      } else {
        const char *val = PQgetvalue(res, r, col);
        int len = PQgetlength(res, r, col);
        lean_obj_res s = (val && len > 0)
          ? lean_mk_string_from_bytes(val, (size_t)len)
          : lean_mk_string("");
        lean_obj_res opt = lean_alloc_ctor(1, 1, 0);
        lean_ctor_set(opt, 0, s);
        cell = opt;
      }
      row = lean_array_push(row, cell);
    }
    rows = lean_array_push(rows, row);
  }
  return lean_io_result_mk_ok(rows);
}

static void free_binary_params(Oid *param_oids, const char **param_values,
                               int *param_lengths, int *param_formats,
                               char **owned_text, size_t nparams) {
  if (owned_text) {
    for (size_t i = 0; i < nparams; ++i) free(owned_text[i]);
    free(owned_text);
  }
  free(param_oids);
  free((void *)param_values);
  free(param_lengths);
  free(param_formats);
}

static lean_obj_res run_pg_binary_impl(b_lean_obj_arg conn_obj, b_lean_obj_arg sql_obj,
                                       b_lean_obj_arg oids_obj, b_lean_obj_arg formats_obj,
                                       b_lean_obj_arg values_obj,
                                       int use_cache, int as_array) {
  static const char k_empty_param[] = "";
  if (cstr_has_embedded_nul(sql_obj)) {
    return mk_user_error("PostgreSQL query contains embedded NUL byte");
  }
  const char *sql = lean_string_cstr(sql_obj);
  size_t sql_len = lean_string_size(sql_obj) - 1;

  size_t nparams = lean_array_size(values_obj);
  if (nparams > (size_t)INT_MAX || nparams > ((size_t)-1) / 4) {
    return mk_user_error("too many PostgreSQL parameters");
  }
  if (lean_sarray_size(oids_obj) != nparams * 4) {
    return mk_user_error("invalid PostgreSQL parameter OID buffer length");
  }
  if (lean_sarray_size(formats_obj) != nparams) {
    return mk_user_error("invalid PostgreSQL parameter format buffer length");
  }

  Oid *param_oids = NULL;
  const char **param_values = NULL;
  int *param_lengths = NULL;
  int *param_formats = NULL;
  char **owned_text = NULL;

  if (nparams > 0) {
    param_oids = (Oid *)calloc(nparams, sizeof(Oid));
    param_values = (const char **)calloc(nparams, sizeof(const char *));
    param_lengths = (int *)calloc(nparams, sizeof(int));
    param_formats = (int *)calloc(nparams, sizeof(int));
    owned_text = (char **)calloc(nparams, sizeof(char *));
    if (!param_oids || !param_values || !param_lengths || !param_formats || !owned_text) {
      free_binary_params(param_oids, param_values, param_lengths, param_formats, owned_text, nparams);
      return mk_user_error("out of memory allocating PostgreSQL parameters");
    }
    const uint8_t *ob = lean_sarray_cptr(oids_obj);
    const uint8_t *fb = lean_sarray_cptr(formats_obj);
    for (size_t i = 0; i < nparams; ++i) {
      uint32_t oid = ((uint32_t)ob[i * 4] << 24) |
                     ((uint32_t)ob[i * 4 + 1] << 16) |
                     ((uint32_t)ob[i * 4 + 2] << 8) |
                     (uint32_t)ob[i * 4 + 3];
      param_oids[i] = (Oid)oid;
      uint8_t fmt = fb[i];
      if (fmt != 0 && fmt != 1) {
        free_binary_params(param_oids, param_values, param_lengths, param_formats, owned_text, nparams);
        return mk_user_error("invalid PostgreSQL parameter format");
      }
      param_formats[i] = (int)fmt;
      b_lean_obj_arg opt = lean_array_get_core(values_obj, i);
      if (lean_is_scalar(opt)) {
        param_values[i] = NULL;
        param_lengths[i] = 0;
      } else {
        b_lean_obj_arg ba = lean_ctor_get(opt, 0);
        size_t sz = lean_sarray_size(ba);
        const uint8_t *ptr = lean_sarray_cptr(ba);
        if (sz > (size_t)INT_MAX) {
          free_binary_params(param_oids, param_values, param_lengths, param_formats, owned_text, nparams);
          return mk_user_error("PostgreSQL parameter exceeds maximum size");
        }
        if (fmt == 0) {
          if (sz > 0 && memchr(ptr, '\0', sz) != NULL) {
            free_binary_params(param_oids, param_values, param_lengths, param_formats, owned_text, nparams);
            return mk_user_error("PostgreSQL parameter contains embedded NUL byte");
          }
          char *copy = (char *)malloc(sz + 1);
          if (!copy) {
            free_binary_params(param_oids, param_values, param_lengths, param_formats, owned_text, nparams);
            return mk_user_error("out of memory copying PostgreSQL text parameter");
          }
          if (sz > 0) memcpy(copy, ptr, sz);
          copy[sz] = '\0';
          owned_text[i] = copy;
          param_values[i] = copy;
          param_lengths[i] = (int)sz;
        } else {
          param_values[i] = (sz == 0) ? k_empty_param : (const char *)ptr;
          param_lengths[i] = (int)sz;
        }
      }
    }
  }

  hydra_pg_conn *c = (hydra_pg_conn *)lean_get_external_data(conn_obj);
  pthread_mutex_lock(&c->mu);
  if (c->closed || !c->conn) {
    pthread_mutex_unlock(&c->mu);
    free_binary_params(param_oids, param_values, param_lengths, param_formats, owned_text, nparams);
    return mk_user_error("PostgreSQL connection is closed");
  }
  c->saw_warning = 0;

  PGresult *res = NULL;
  if (!use_cache) {
    res = PQexecParams(c->conn, sql, (int)nparams, param_oids,
                       param_values, param_lengths, param_formats, 0);
  } else {
    int slot_idx = -1;
    int empty_idx = -1;
    int lru_idx = 0;
    uint64_t lru_tick = UINT64_MAX;
    for (int i = 0; i < HYDRA_PG_STMT_CACHE_CAP; ++i) {
      hydra_pg_stmt_slot *s = &c->stmt_cache[i];
      if (!s->occupied) {
        if (empty_idx < 0) empty_idx = i;
        continue;
      }
      if (s->sql_len == sql_len && s->nparams == (int)nparams &&
          memcmp(s->sql, sql, sql_len) == 0 &&
          (nparams == 0 || memcmp(s->oids, param_oids, nparams * sizeof(Oid)) == 0)) {
        slot_idx = i;
        break;
      }
      if (s->last_used < lru_tick) {
        lru_tick = s->last_used;
        lru_idx = i;
      }
    }

    if (slot_idx >= 0) {
      hydra_pg_stmt_slot *s = &c->stmt_cache[slot_idx];
      s->last_used = ++c->stmt_lru_tick;
      res = PQexecPrepared(c->conn, s->name, (int)nparams,
                           param_values, param_lengths, param_formats, 0);
      if (res) {
        ExecStatusType st = PQresultStatus(res);
        if (st != PGRES_COMMAND_OK && st != PGRES_TUPLES_OK) {
          const char *sqlstate = PQresultErrorField(res, PG_DIAG_SQLSTATE);
          PGTransactionStatusType post_tx = PQtransactionStatus(c->conn);
          if (sqlstate && (strcmp(sqlstate, "26000") == 0 || strcmp(sqlstate, "0A000") == 0)) {
            int is_plan_change = (strcmp(sqlstate, "0A000") == 0);
            if (post_tx != PQTRANS_IDLE && post_tx != PQTRANS_INTRANS) {
              /* Cannot re-prepare inside an aborted transaction; evict slot so a
               * future transaction re-prepares cleanly and return the original error. */
              clear_stmt_slot(s);
            } else {
              /* Cached server-side statement was dropped (e.g., DEALLOCATE ALL /
               * DISCARD ALL) or its cached plan result type changed: evict,
               * re-prepare, and retry once. */
              PQclear(res);
              res = NULL;
              c->saw_warning = 0;
              if (is_plan_change) {
                char dealloc_sql[64];
                snprintf(dealloc_sql, sizeof(dealloc_sql), "DEALLOCATE %s", s->name);
                PGresult *dres = PQexec(c->conn, dealloc_sql);
                if (dres) {
                  ExecStatusType dst = PQresultStatus(dres);
                  if (dst != PGRES_COMMAND_OK) {
                    const char *dsqlstate = PQresultErrorField(dres, PG_DIAG_SQLSTATE);
                    PGTransactionStatusType post_dtx = PQtransactionStatus(c->conn);
                    if (post_dtx == PQTRANS_INERROR || (dsqlstate && strcmp(dsqlstate, "26000") != 0)) {
                      lean_obj_res derr = mk_pg_result_error("PostgreSQL prepared statement eviction failed", dres);
                      PQclear(dres);
                      clear_stmt_slot(s);
                      pthread_mutex_unlock(&c->mu);
                      free_binary_params(param_oids, param_values, param_lengths, param_formats, owned_text, nparams);
                      return derr;
                    }
                  }
                  PQclear(dres);
                }
                c->saw_warning = 0;
              }
              PGresult *pres = PQprepare(c->conn, s->name, sql, (int)nparams, param_oids);
              if (!pres) {
                clear_stmt_slot(s);
                pthread_mutex_unlock(&c->mu);
                free_binary_params(param_oids, param_values, param_lengths, param_formats, owned_text, nparams);
                return mk_user_error("PostgreSQL prepare returned null result");
              }
              if (PQresultStatus(pres) != PGRES_COMMAND_OK) {
                lean_obj_res perr = mk_pg_result_error("PostgreSQL prepare failed", pres);
                PQclear(pres);
                clear_stmt_slot(s);
                pthread_mutex_unlock(&c->mu);
                free_binary_params(param_oids, param_values, param_lengths, param_formats, owned_text, nparams);
                return perr;
              }
              PQclear(pres);
              s->last_used = ++c->stmt_lru_tick;
              res = PQexecPrepared(c->conn, s->name, (int)nparams,
                                   param_values, param_lengths, param_formats, 0);
              if (res) {
                ExecStatusType rst = PQresultStatus(res);
                if (rst != PGRES_COMMAND_OK && rst != PGRES_TUPLES_OK) {
                  const char *rsqlstate = PQresultErrorField(res, PG_DIAG_SQLSTATE);
                  if (rsqlstate && (strcmp(rsqlstate, "26000") == 0 || strcmp(rsqlstate, "0A000") == 0)) {
                    clear_stmt_slot(s);
                  }
                }
              }
            }
          }
        }
      }
    } else {
      PGTransactionStatusType tx = PQtransactionStatus(c->conn);
      if (tx == PQTRANS_IDLE || tx == PQTRANS_INTRANS) {
        int target_idx = (empty_idx >= 0) ? empty_idx : lru_idx;
        hydra_pg_stmt_slot *s = &c->stmt_cache[target_idx];
        char *sql_copy = (char *)malloc(sql_len + 1);
        Oid *oids_copy = (nparams > 0) ? (Oid *)malloc(nparams * sizeof(Oid)) : NULL;
        if (!sql_copy || (nparams > 0 && !oids_copy)) {
          free(sql_copy);
          free(oids_copy);
          res = PQexecParams(c->conn, sql, (int)nparams, param_oids,
                             param_values, param_lengths, param_formats, 0);
        } else {
          memcpy(sql_copy, sql, sql_len);
          sql_copy[sql_len] = '\0';
          if (nparams > 0) memcpy(oids_copy, param_oids, nparams * sizeof(Oid));

          int evict_aborted_err = 0;
          lean_obj_res evict_err = NULL;
          if (s->occupied) {
            char dealloc_sql[64];
            snprintf(dealloc_sql, sizeof(dealloc_sql), "DEALLOCATE %s", s->name);
            PGresult *dres = PQexec(c->conn, dealloc_sql);
            if (!dres) {
              clear_stmt_slot(s);
            } else {
              ExecStatusType dst = PQresultStatus(dres);
              if (dst != PGRES_COMMAND_OK) {
                const char *dsqlstate = PQresultErrorField(dres, PG_DIAG_SQLSTATE);
                PGTransactionStatusType post_tx = PQtransactionStatus(c->conn);
                if (post_tx == PQTRANS_INERROR) {
                  evict_aborted_err = 1;
                  evict_err = mk_pg_result_error("PostgreSQL prepared statement eviction failed", dres);
                }
                if (!dsqlstate || strcmp(dsqlstate, "26000") == 0 || post_tx == PQTRANS_IDLE) {
                  clear_stmt_slot(s);
                }
              } else {
                clear_stmt_slot(s);
              }
              PQclear(dres);
            }
            if (!evict_aborted_err) {
              c->saw_warning = 0;
            }
          }

          if (evict_aborted_err) {
            free(sql_copy);
            free(oids_copy);
            pthread_mutex_unlock(&c->mu);
            free_binary_params(param_oids, param_values, param_lengths, param_formats, owned_text, nparams);
            return evict_err;
          }

          if (s->occupied) {
            free(sql_copy);
            free(oids_copy);
            res = PQexecParams(c->conn, sql, (int)nparams, param_oids,
                               param_values, param_lengths, param_formats, 0);
          } else {
            PGresult *pres = PQprepare(c->conn, s->name, sql, (int)nparams, param_oids);
            if (!pres) {
              free(sql_copy);
              free(oids_copy);
              pthread_mutex_unlock(&c->mu);
              free_binary_params(param_oids, param_values, param_lengths, param_formats, owned_text, nparams);
              return mk_user_error("PostgreSQL prepare returned null result");
            }
            ExecStatusType pst = PQresultStatus(pres);
            if (pst != PGRES_COMMAND_OK) {
              lean_obj_res perr = mk_pg_result_error("PostgreSQL prepare failed", pres);
              PQclear(pres);
              free(sql_copy);
              free(oids_copy);
              pthread_mutex_unlock(&c->mu);
              free_binary_params(param_oids, param_values, param_lengths, param_formats, owned_text, nparams);
              return perr;
            }
            PQclear(pres);
            s->occupied = 1;
            s->sql = sql_copy;
            s->sql_len = sql_len;
            s->nparams = (int)nparams;
            s->oids = oids_copy;
            s->last_used = ++c->stmt_lru_tick;
            res = PQexecPrepared(c->conn, s->name, (int)nparams,
                                 param_values, param_lengths, param_formats, 0);
          }
        }
      } else {
        res = PQexecParams(c->conn, sql, (int)nparams, param_oids,
                           param_values, param_lengths, param_formats, 0);
      }
    }
  }

  int warning = c->saw_warning;
  pthread_mutex_unlock(&c->mu);
  free_binary_params(param_oids, param_values, param_lengths, param_formats, owned_text, nparams);

  if (!res) {
    return mk_user_error("PostgreSQL query returned null result");
  }
  ExecStatusType status = PQresultStatus(res);
  if (status != PGRES_COMMAND_OK && status != PGRES_TUPLES_OK) {
    lean_obj_res err = mk_pg_result_error("PostgreSQL query failed", res);
    PQclear(res);
    return err;
  }
  if (warning) {
    PQclear(res);
    return mk_user_error("PostgreSQL reported an uncertain operation warning");
  }
  lean_obj_res out;
  if (status == PGRES_TUPLES_OK) {
    if (as_array == 2) {
      out = format_pg_cell_array(res);
    } else if (as_array == 1) {
      out = format_pg_row_array(res);
    } else {
      out = format_pg_tuples(res);
    }
  } else {
    out = as_array
      ? lean_io_result_mk_ok(lean_alloc_array(0, 0))
      : lean_io_result_mk_ok(lean_mk_string(""));
  }
  PQclear(res);
  return out;
}

static int is_pg_ident_start(unsigned char ch) {
  return (ch >= 'A' && ch <= 'Z') || (ch >= 'a' && ch <= 'z') || ch == '_' || ch >= 0x80;
}

static int is_pg_ident_cont(unsigned char ch) {
  return is_pg_ident_start(ch) || (ch >= '0' && ch <= '9') || ch == '$';
}

static int is_pg_dollar_tag_cont(unsigned char ch) {
  return is_pg_ident_start(ch) || (ch >= '0' && ch <= '9');
}

static int is_pg_space(unsigned char ch) {
  return ch == ' ' || ch == '\t' || ch == '\r' || ch == '\n' || ch == '\f' || ch == '\v';
}

static void free_sql_stmts(char **stmts, size_t count) {
  if (!stmts) return;
  for (size_t i = 0; i < count; ++i) free(stmts[i]);
  free(stmts);
}

static int push_sql_stmt(char ***stmts, size_t *count, size_t *cap,
                         const char *start, const char *end) {
  while (start < end && is_pg_space((unsigned char)*start)) ++start;
  while (end > start && is_pg_space((unsigned char)end[-1])) --end;
  size_t len = (size_t)(end - start);
  if (len == 0) return 1;
  if (*count == *cap) {
    size_t ncap = (*cap == 0) ? 4 : (*cap * 2);
    char **grown = (char **)realloc(*stmts, ncap * sizeof(char *));
    if (!grown) return 0;
    *stmts = grown;
    *cap = ncap;
  }
  char *copy = (char *)malloc(len + 1);
  if (!copy) return 0;
  memcpy(copy, start, len);
  copy[len] = '\0';
  (*stmts)[(*count)++] = copy;
  return 1;
}

static int split_top_level_sql(const char *sql, char ***out_stmts, size_t *out_count) {
  *out_stmts = NULL;
  *out_count = 0;
  char **stmts = NULL;
  size_t count = 0;
  size_t cap = 0;
  const char *p = sql;
  const char *seg_start = p;
  int has_token = 0;

  while (*p != '\0') {
    unsigned char ch = (unsigned char)*p;
    if (is_pg_space(ch)) {
      ++p;
      continue;
    }
    if (ch == '-' && p[1] == '-') {
      p += 2;
      while (*p != '\0' && *p != '\n') ++p;
      continue;
    }
    if (ch == '/' && p[1] == '*') {
      p += 2;
      int depth = 1;
      while (*p != '\0' && depth > 0) {
        if (p[0] == '/' && p[1] == '*') {
          ++depth;
          p += 2;
        } else if (p[0] == '*' && p[1] == '/') {
          --depth;
          p += 2;
        } else {
          ++p;
        }
      }
      continue;
    }
    if (ch == ';') {
      if (has_token) {
        if (!push_sql_stmt(&stmts, &count, &cap, seg_start, p)) {
          free_sql_stmts(stmts, count);
          return 0;
        }
      }
      ++p;
      seg_start = p;
      has_token = 0;
      continue;
    }
    has_token = 1;
    if (ch == '\'') {
      ++p;
      while (*p != '\0') {
        if (*p == '\'') {
          if (p[1] == '\'') {
            p += 2;
          } else {
            ++p;
            break;
          }
        } else {
          ++p;
        }
      }
      continue;
    }
    if (ch == '"') {
      ++p;
      while (*p != '\0') {
        if (*p == '"') {
          if (p[1] == '"') {
            p += 2;
          } else {
            ++p;
            break;
          }
        } else {
          ++p;
        }
      }
      continue;
    }
    if (is_pg_ident_start(ch)) {
      const char *id_start = p;
      ++p;
      while (is_pg_ident_cont((unsigned char)*p)) ++p;
      if ((size_t)(p - id_start) == 1 && (*id_start == 'E' || *id_start == 'e') && *p == '\'') {
        ++p;
        while (*p != '\0') {
          if (*p == '\\' && p[1] != '\0') {
            p += 2;
          } else if (*p == '\'') {
            if (p[1] == '\'') {
              p += 2;
            } else {
              ++p;
              break;
            }
          } else {
            ++p;
          }
        }
      }
      continue;
    }
    if (ch == '$') {
      const char *tag_start = p;
      const char *q = p + 1;
      if (*q == '$') {
        /* empty tag: $$ — q already points at the closing '$' of the delimiter */
      } else if (is_pg_ident_start((unsigned char)*q)) {
        ++q;
        while (is_pg_dollar_tag_cont((unsigned char)*q)) ++q;
      } else {
        ++p;
        continue;
      }
      if (*q == '$') {
        size_t tag_len = (size_t)((q + 1) - tag_start);
        p = q + 1;
        while (*p != '\0') {
          if (*p == '$' && strncmp(p, tag_start, tag_len) == 0) {
            p += tag_len;
            break;
          }
          ++p;
        }
        continue;
      }
      ++p;
      continue;
    }
    ++p;
  }

  if (has_token) {
    if (!push_sql_stmt(&stmts, &count, &cap, seg_start, p)) {
      free_sql_stmts(stmts, count);
      return 0;
    }
  }
  *out_stmts = stmts;
  *out_count = count;
  return 1;
}

static lean_obj_res run_pg_impl(b_lean_obj_arg conn_obj, b_lean_obj_arg sql_obj,
                                b_lean_obj_arg params_obj, int collect_rows) {
  /* Only hydra_pg_commit passes NULL. Never infer transaction control from SQL text. */
  const int commit = sql_obj == NULL;
  if (!commit && cstr_has_embedded_nul(sql_obj)) {
    return mk_user_error("PostgreSQL query contains embedded NUL byte");
  }
  const char *sql = commit ? "COMMIT;" : lean_string_cstr(sql_obj);

  size_t nparams = 0;
  const char **param_values = NULL;
  if (params_obj != NULL) {
    nparams = lean_array_size(params_obj);
    if (nparams > (size_t)INT_MAX) {
      return mk_user_error("too many PostgreSQL parameters");
    }
    if (nparams > 0) {
      param_values = (const char **)calloc(nparams, sizeof(const char *));
      if (!param_values) return mk_user_error("out of memory allocating PostgreSQL parameters");
      for (size_t i = 0; i < nparams; ++i) {
        b_lean_obj_arg opt = lean_array_get_core(params_obj, i);
        if (lean_is_scalar(opt)) {
          param_values[i] = NULL;
        } else {
          b_lean_obj_arg s = lean_ctor_get(opt, 0);
          if (cstr_has_embedded_nul(s)) {
            free((void *)param_values);
            return mk_user_error("PostgreSQL parameter contains embedded NUL byte");
          }
          param_values[i] = lean_string_cstr(s);
        }
      }
    }
  }

  hydra_pg_conn *c = (hydra_pg_conn *)lean_get_external_data(conn_obj);
  pthread_mutex_lock(&c->mu);
  if (c->closed || !c->conn) {
    pthread_mutex_unlock(&c->mu);
    free((void *)param_values);
    return mk_user_error("PostgreSQL connection is closed");
  }
  c->saw_warning = 0;

  if (params_obj != NULL) {
    PGresult *res = PQexecParams(c->conn, sql, (int)nparams, NULL, param_values, NULL, NULL, 0);
    int warning = c->saw_warning;
    pthread_mutex_unlock(&c->mu);
    free((void *)param_values);

    if (!res) {
      return mk_user_error("PostgreSQL query returned null result");
    }
    ExecStatusType status = PQresultStatus(res);
    if (status != PGRES_COMMAND_OK && status != PGRES_TUPLES_OK) {
      lean_obj_res err = mk_pg_result_error("PostgreSQL query failed", res);
      PQclear(res);
      return err;
    }
    if (warning) {
      PQclear(res);
      return mk_user_error("PostgreSQL reported an uncertain operation warning");
    }
    if (!collect_rows) {
      PQclear(res);
      return lean_io_result_mk_ok(lean_box(0));
    }
    lean_obj_res out = (status == PGRES_TUPLES_OK)
      ? format_pg_tuples(res)
      : lean_io_result_mk_ok(lean_mk_string(""));
    PQclear(res);
    return out;
  }

  char **stmts = NULL;
  size_t stmt_count = 0;
  int use_split = 0;
  PGTransactionStatusType tx = PQtransactionStatus(c->conn);
  if (commit && tx != PQTRANS_INTRANS && tx != PQTRANS_INERROR) {
    pthread_mutex_unlock(&c->mu);
    return mk_user_error("PostgreSQL commit requires an active transaction");
  }
  if (!commit && tx == PQTRANS_INTRANS) {
    if (!split_top_level_sql(sql, &stmts, &stmt_count)) {
      pthread_mutex_unlock(&c->mu);
      return mk_user_error("out of memory splitting PostgreSQL statements");
    }
    if (stmt_count > 1) {
      use_split = 1;
    } else {
      free_sql_stmts(stmts, stmt_count);
      stmts = NULL;
      stmt_count = 0;
    }
  }

  str_buf out = { NULL, 0, 0 };
  int any_row = 0;
  int seen_result = 0;
  lean_obj_res err_obj = NULL;
  PGresult *res = NULL;

  size_t total_stmts = use_split ? stmt_count : 1;
  for (size_t i = 0; i < total_stmts; ++i) {
    const char *cur_sql = use_split ? stmts[i] : sql;
    if (!PQsendQuery(c->conn, cur_sql)) {
      err_obj = mk_user_error("PostgreSQL query send failed");
      break;
    }
    /* Always drain PQgetResult to NULL before unlocking or returning an error
     * so PGconn never remains in busy state for subsequent statements. */
    while ((res = PQgetResult(c->conn)) != NULL) {
      seen_result = 1;
      if (err_obj != NULL) {
        PQclear(res);
        continue;
      }
      ExecStatusType status = PQresultStatus(res);
      if (status != PGRES_COMMAND_OK && status != PGRES_TUPLES_OK) {
        err_obj = mk_pg_result_error("PostgreSQL query failed", res);
        PQclear(res);
        continue;
      }
      if (commit && (status != PGRES_COMMAND_OK || strcmp(PQcmdStatus(res), "COMMIT") != 0)) {
        err_obj = mk_user_error("PostgreSQL did not confirm COMMIT");
      }
      if (collect_rows && status == PGRES_TUPLES_OK) {
        if (!append_pg_tuples(res, &out, &any_row)) {
          err_obj = mk_user_error("out of memory formatting PostgreSQL rows");
        }
      }
      PQclear(res);
    }
    if (err_obj != NULL) break;
  }

  int warning = c->saw_warning;
  pthread_mutex_unlock(&c->mu);
  free_sql_stmts(stmts, stmt_count);

  if (err_obj != NULL) {
    free(out.data);
    return err_obj;
  }
  if (!seen_result) {
    free(out.data);
    return mk_user_error("PostgreSQL query returned null result");
  }
  if (warning) {
    free(out.data);
    return mk_user_error("PostgreSQL reported an uncertain operation warning");
  }
  if (!collect_rows) {
    free(out.data);
    return lean_io_result_mk_ok(lean_box(0));
  }
  lean_obj_res s = buf_to_trimmed_lean_string(&out);
  free(out.data);
  return lean_io_result_mk_ok(s);
}

lean_obj_res hydra_pg_commit(b_lean_obj_arg conn_obj) {
  return run_pg_impl(conn_obj, NULL, NULL, 0);
}

lean_obj_res hydra_pg_exec(b_lean_obj_arg conn_obj, b_lean_obj_arg sql_obj) {
  return run_pg_impl(conn_obj, sql_obj, NULL, 0);
}

lean_obj_res hydra_pg_query_lines(b_lean_obj_arg conn_obj, b_lean_obj_arg sql_obj) {
  return run_pg_impl(conn_obj, sql_obj, NULL, 1);
}

lean_obj_res hydra_pg_exec_params(b_lean_obj_arg conn_obj, b_lean_obj_arg sql_obj,
                                  b_lean_obj_arg params_obj) {
  return run_pg_impl(conn_obj, sql_obj, params_obj, 0);
}

lean_obj_res hydra_pg_query_lines_params(b_lean_obj_arg conn_obj, b_lean_obj_arg sql_obj,
                                         b_lean_obj_arg params_obj) {
  return run_pg_impl(conn_obj, sql_obj, params_obj, 1);
}

lean_obj_res hydra_pg_query_lines_binary(b_lean_obj_arg conn_obj, b_lean_obj_arg sql_obj,
                                         b_lean_obj_arg oids_obj, b_lean_obj_arg formats_obj,
                                         b_lean_obj_arg values_obj) {
  return run_pg_binary_impl(conn_obj, sql_obj, oids_obj, formats_obj, values_obj, 0, 0);
}

lean_obj_res hydra_pg_query_lines_prepared(b_lean_obj_arg conn_obj, b_lean_obj_arg sql_obj,
                                           b_lean_obj_arg oids_obj, b_lean_obj_arg formats_obj,
                                           b_lean_obj_arg values_obj) {
  return run_pg_binary_impl(conn_obj, sql_obj, oids_obj, formats_obj, values_obj, 1, 0);
}

lean_obj_res hydra_pg_query_rows_prepared(b_lean_obj_arg conn_obj, b_lean_obj_arg sql_obj,
                                          b_lean_obj_arg oids_obj, b_lean_obj_arg formats_obj,
                                          b_lean_obj_arg values_obj) {
  return run_pg_binary_impl(conn_obj, sql_obj, oids_obj, formats_obj, values_obj, 1, 1);
}

lean_obj_res hydra_pg_query_cells_prepared(b_lean_obj_arg conn_obj, b_lean_obj_arg sql_obj,
                                           b_lean_obj_arg oids_obj, b_lean_obj_arg formats_obj,
                                           b_lean_obj_arg values_obj) {
  return run_pg_binary_impl(conn_obj, sql_obj, oids_obj, formats_obj, values_obj, 1, 2);
}

static int poll_pg_socket(int sock, short events, uint64_t deadline_ns) {
  for (;;) {
    uint64_t now = mono_ns();
    if (now >= deadline_ns) return 0; /* timeout */
    uint64_t rem_ms = (deadline_ns - now + 999999ULL) / 1000000ULL;
    if (rem_ms > (uint64_t)INT_MAX) rem_ms = (uint64_t)INT_MAX;
    struct pollfd pfd;
    pfd.fd = sock;
    pfd.events = events;
    pfd.revents = 0;
    int rc = poll(&pfd, 1, (int)rem_ms);
    if (rc < 0) {
      if (errno == EINTR) continue;
      return -1;
    }
    if (rc == 0) return 0;
    if (pfd.revents & (POLLERR | POLLNVAL)) return -1;
    return (int)pfd.revents;
  }
}

static void close_pg_conn_locked(hydra_pg_conn *c) {
  if (!c->closed && c->conn) {
    PQfinish(c->conn);
    c->conn = NULL;
    c->closed = 1;
  }
  clear_stmt_cache(c);
}

lean_obj_res hydra_pg_query_lines_timeout(b_lean_obj_arg conn_obj, b_lean_obj_arg sql_obj,
                                          uint32_t timeout_ms) {
  if (cstr_has_embedded_nul(sql_obj)) {
    return mk_user_error("PostgreSQL query contains embedded NUL byte");
  }
  uint64_t deadline_ns = mono_ns() + (uint64_t)timeout_ms * 1000000ULL;
  const char *sql = lean_string_cstr(sql_obj);

  hydra_pg_conn *c = (hydra_pg_conn *)lean_get_external_data(conn_obj);
  pthread_mutex_lock(&c->mu);
  if (c->closed || !c->conn) {
    pthread_mutex_unlock(&c->mu);
    return mk_user_error("PostgreSQL connection is closed");
  }
  c->saw_warning = 0;

  if (PQsetnonblocking(c->conn, 1) != 0) {
    close_pg_conn_locked(c);
    pthread_mutex_unlock(&c->mu);
    return mk_user_error("PostgreSQL query send failed");
  }
  if (!PQsendQuery(c->conn, sql)) {
    close_pg_conn_locked(c);
    pthread_mutex_unlock(&c->mu);
    return mk_user_error("PostgreSQL query send failed");
  }

  int sock = PQsocket(c->conn);
  if (sock < 0) {
    close_pg_conn_locked(c);
    pthread_mutex_unlock(&c->mu);
    return mk_user_error("PostgreSQL socket unavailable");
  }

  int timed_out = 0;
  int io_err = 0;
  const char *io_err_msg = "PostgreSQL read failed";

  /* Duplex flush loop so large requests never deadlock on full socket buffers. */
  for (;;) {
    int frc = PQflush(c->conn);
    if (frc == 0) break;
    if (frc < 0) {
      io_err = 1;
      io_err_msg = "PostgreSQL query send failed";
      break;
    }
    if (mono_ns() >= deadline_ns) {
      timed_out = 1;
      break;
    }
    int rev = poll_pg_socket(sock, POLLIN | POLLOUT, deadline_ns);
    if (rev == 0) {
      timed_out = 1;
      break;
    }
    if (rev < 0) {
      io_err = 1;
      io_err_msg = "PostgreSQL socket poll failed";
      break;
    }
    if (rev & (POLLIN | POLLHUP)) {
      if (!PQconsumeInput(c->conn)) {
        io_err = 1;
        io_err_msg = "PostgreSQL read failed";
        break;
      }
    }
  }

  str_buf out = { NULL, 0, 0 };
  int any_row = 0;
  int seen_result = 0;
  lean_obj_res err_obj = NULL;

  /* Non-blocking receive loop draining all PGresults until NULL. */
  while (!timed_out && !io_err) {
    while (PQisBusy(c->conn)) {
      if (mono_ns() >= deadline_ns) {
        timed_out = 1;
        break;
      }
      int rev = poll_pg_socket(sock, POLLIN, deadline_ns);
      if (rev == 0) {
        timed_out = 1;
        break;
      }
      if (rev < 0) {
        io_err = 1;
        io_err_msg = "PostgreSQL socket poll failed";
        break;
      }
      if (!PQconsumeInput(c->conn)) {
        io_err = 1;
        io_err_msg = "PostgreSQL read failed";
        break;
      }
    }
    if (timed_out || io_err) break;
    PGresult *res = PQgetResult(c->conn);
    if (!res) break;
    seen_result = 1;
    if (err_obj != NULL) {
      PQclear(res);
      continue;
    }
    ExecStatusType status = PQresultStatus(res);
    if (status != PGRES_COMMAND_OK && status != PGRES_TUPLES_OK) {
      err_obj = mk_pg_result_error("PostgreSQL query failed", res);
      PQclear(res);
      continue;
    }
    if (status == PGRES_TUPLES_OK) {
      if (!append_pg_tuples(res, &out, &any_row)) {
        err_obj = mk_user_error("out of memory formatting PostgreSQL rows");
      }
    }
    PQclear(res);
  }

  int warning = c->saw_warning;
  int need_close = (timed_out || io_err || err_obj != NULL || warning || !seen_result ||
                    PQtransactionStatus(c->conn) != PQTRANS_IDLE);
  if (need_close) {
    close_pg_conn_locked(c);
  } else {
    if (PQsetnonblocking(c->conn, 0) != 0) {
      close_pg_conn_locked(c);
    }
  }
  pthread_mutex_unlock(&c->mu);

  if (timed_out) {
    free(out.data);
    return mk_user_error("PostgreSQL read deadline expired");
  }
  if (io_err) {
    free(out.data);
    return mk_user_error(io_err_msg);
  }
  if (err_obj != NULL) {
    free(out.data);
    return err_obj;
  }
  if (!seen_result) {
    free(out.data);
    return mk_user_error("PostgreSQL query returned null result");
  }
  if (warning) {
    free(out.data);
    return mk_user_error("PostgreSQL reported an uncertain operation warning");
  }
  if (mono_ns() >= deadline_ns) {
    free(out.data);
    return mk_user_error("PostgreSQL read deadline expired");
  }
  lean_obj_res s = buf_to_trimmed_lean_string(&out);
  free(out.data);
  return lean_io_result_mk_ok(s);
}

lean_obj_res hydra_pg_in_transaction(b_lean_obj_arg conn_obj) {
  hydra_pg_conn *c = (hydra_pg_conn *)lean_get_external_data(conn_obj);
  pthread_mutex_lock(&c->mu);
  if (c->closed || !c->conn) {
    pthread_mutex_unlock(&c->mu);
    return mk_user_error("PostgreSQL connection is closed");
  }
  PGTransactionStatusType tx = PQtransactionStatus(c->conn);
  pthread_mutex_unlock(&c->mu);
  int active = (tx == PQTRANS_INTRANS || tx == PQTRANS_INERROR);
  return lean_io_result_mk_ok(lean_box((uint8_t)(active ? 1 : 0)));
}

static int same_service_file_locked(const hydra_pg_conn *c) {
  if (!c || !c->service_file || !c->have_stat) return 0;
  struct stat cur;
  if (stat(c->service_file, &cur) != 0) return 0;
  return cur.st_dev == c->dev &&
         cur.st_ino == c->ino &&
         HYDRA_STAT_MTIME_SEC(cur) == c->mtime_sec &&
         HYDRA_STAT_MTIME_NSEC(cur) == c->mtime_nsec &&
         (int64_t)cur.st_size == c->size &&
         cur.st_mode == c->mode;
}

lean_obj_res hydra_pg_is_ok(b_lean_obj_arg conn_obj) {
  hydra_pg_conn *c = (hydra_pg_conn *)lean_get_external_data(conn_obj);
  pthread_mutex_lock(&c->mu);
  int ok = (!c->closed && c->conn != NULL &&
            PQstatus(c->conn) == CONNECTION_OK &&
            same_service_file_locked(c));
  pthread_mutex_unlock(&c->mu);
  return lean_io_result_mk_ok(lean_box((uint8_t)(ok ? 1 : 0)));
}
