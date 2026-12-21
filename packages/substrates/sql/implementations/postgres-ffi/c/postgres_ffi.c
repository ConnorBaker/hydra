#define _POSIX_C_SOURCE 200809L
#include <lean/lean.h>
#include <libpq-fe.h>
#include <limits.h>
#include <pthread.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef struct {
  pthread_mutex_t mu;
  PGconn *conn;
  int closed;
  int saw_warning;
} hydra_pg_conn;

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
  c->closed = 1;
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

lean_obj_res hydra_pg_open(b_lean_obj_arg service_file_obj, b_lean_obj_arg service_obj,
                           uint32_t connect_timeout_sec, lean_obj_arg w) {
  (void)w;
  if (cstr_has_embedded_nul(service_file_obj) || cstr_has_embedded_nul(service_obj)) {
    return mk_user_error("PostgreSQL service configuration contains embedded NUL byte");
  }
  const char *service_file = lean_string_cstr(service_file_obj);
  const char *service = lean_string_cstr(service_obj);

  char timeout_buf[32];
  snprintf(timeout_buf, sizeof(timeout_buf), "%u", (unsigned)connect_timeout_sec);

  FILE *f = fopen(service_file, "r");
  if (!f) {
    return mk_user_error("failed to open PostgreSQL service configuration file");
  }

  size_t count = 0;
  size_t cap = 16;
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
      if (is_ascii_ws(line[j])) {
        parse_err = "invalid whitespace in PostgreSQL service key";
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

    if (strcmp(k_dup, "service") == 0) {
      free(k_dup);
      wipe_and_free(v_dup, v_len);
      continue;
    }
    if (strcmp(k_dup, "connect_timeout") == 0) {
      has_timeout = 1;
      free(k_dup);
      wipe_and_free(v_dup, v_len);
      continue;
    }

    if (count + 2 >= cap) {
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

  PGconn *conn = NULL;
  if (!parse_err) {
    (void)has_timeout;
    keys[count] = strdup("connect_timeout");
    vals[count] = strdup(timeout_buf);
    if (!keys[count] || !vals[count]) {
      free(keys[count]);
      free(vals[count]);
      parse_err = "out of memory appending PostgreSQL connect_timeout";
    } else {
      count++;
      keys[count] = NULL;
      vals[count] = NULL;
      conn = PQconnectdbParams((const char * const *)keys, (const char * const *)vals, 0);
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
  if (PQstatus(conn) != CONNECTION_OK) {
    /* Zero credential logging: do not include service file contents or connection details. */
    PQfinish(conn);
    return mk_user_error("PostgreSQL connection failed for configured libpq service");
  }

  hydra_pg_conn *c = (hydra_pg_conn *)calloc(1, sizeof(hydra_pg_conn));
  if (!c) {
    PQfinish(conn);
    return mk_user_error("out of memory allocating PostgreSQL connection");
  }
  pthread_mutex_init(&c->mu, NULL);
  c->conn = conn;
  c->closed = 0;
  c->saw_warning = 0;
  PQsetNoticeReceiver(conn, pg_notice_receiver, c);
  return lean_io_result_mk_ok(lean_alloc_external(pg_conn_class(), c));
}

lean_obj_res hydra_pg_close(b_lean_obj_arg conn_obj, lean_obj_arg w) {
  (void)w;
  hydra_pg_conn *c = (hydra_pg_conn *)lean_get_external_data(conn_obj);
  pthread_mutex_lock(&c->mu);
  if (!c->closed && c->conn) {
    PQfinish(c->conn);
    c->conn = NULL;
    c->closed = 1;
  }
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

static lean_obj_res run_pg_impl(b_lean_obj_arg conn_obj, b_lean_obj_arg sql_obj,
                                b_lean_obj_arg params_obj, int collect_rows) {
  if (cstr_has_embedded_nul(sql_obj)) {
    return mk_user_error("PostgreSQL query contains embedded NUL byte");
  }
  const char *sql = lean_string_cstr(sql_obj);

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

  if (!PQsendQuery(c->conn, sql)) {
    const char *msg = PQerrorMessage(c->conn);
    char err_buf[512];
    if (msg && *msg) {
      snprintf(err_buf, sizeof(err_buf), "PostgreSQL query send failed: %s", msg);
    } else {
      snprintf(err_buf, sizeof(err_buf), "PostgreSQL query send failed");
    }
    pthread_mutex_unlock(&c->mu);
    return mk_user_error(err_buf);
  }

  str_buf out = { NULL, 0, 0 };
  int any_row = 0;
  int seen_result = 0;
  lean_obj_res err_obj = NULL;
  PGresult *res = NULL;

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
    if (collect_rows && status == PGRES_TUPLES_OK) {
      if (!append_pg_tuples(res, &out, &any_row)) {
        err_obj = mk_user_error("out of memory formatting PostgreSQL rows");
      }
    }
    PQclear(res);
  }

  int warning = c->saw_warning;
  pthread_mutex_unlock(&c->mu);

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

lean_obj_res hydra_pg_exec(b_lean_obj_arg conn_obj, b_lean_obj_arg sql_obj, lean_obj_arg w) {
  (void)w;
  return run_pg_impl(conn_obj, sql_obj, NULL, 0);
}

lean_obj_res hydra_pg_query_lines(b_lean_obj_arg conn_obj, b_lean_obj_arg sql_obj, lean_obj_arg w) {
  (void)w;
  return run_pg_impl(conn_obj, sql_obj, NULL, 1);
}

lean_obj_res hydra_pg_exec_params(b_lean_obj_arg conn_obj, b_lean_obj_arg sql_obj,
                                  b_lean_obj_arg params_obj, lean_obj_arg w) {
  (void)w;
  return run_pg_impl(conn_obj, sql_obj, params_obj, 0);
}

lean_obj_res hydra_pg_query_lines_params(b_lean_obj_arg conn_obj, b_lean_obj_arg sql_obj,
                                         b_lean_obj_arg params_obj, lean_obj_arg w) {
  (void)w;
  return run_pg_impl(conn_obj, sql_obj, params_obj, 1);
}

lean_obj_res hydra_pg_in_transaction(b_lean_obj_arg conn_obj, lean_obj_arg w) {
  (void)w;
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

lean_obj_res hydra_pg_is_ok(b_lean_obj_arg conn_obj, lean_obj_arg w) {
  (void)w;
  hydra_pg_conn *c = (hydra_pg_conn *)lean_get_external_data(conn_obj);
  pthread_mutex_lock(&c->mu);
  int ok = (!c->closed && c->conn != NULL && PQstatus(c->conn) == CONNECTION_OK);
  pthread_mutex_unlock(&c->mu);
  return lean_io_result_mk_ok(lean_box((uint8_t)(ok ? 1 : 0)));
}
