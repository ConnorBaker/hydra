#define _POSIX_C_SOURCE 200809L
#include <lean/lean.h>
#include <limits.h>
#include <pthread.h>
#include <sqlite3.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/stat.h>

#ifdef __APPLE__
#define HYDRA_STAT_MTIME_SEC(st) ((int64_t)(st).st_mtimespec.tv_sec)
#define HYDRA_STAT_MTIME_NSEC(st) ((int64_t)(st).st_mtimespec.tv_nsec)
#else
#define HYDRA_STAT_MTIME_SEC(st) ((int64_t)(st).st_mtim.tv_sec)
#define HYDRA_STAT_MTIME_NSEC(st) ((int64_t)(st).st_mtim.tv_nsec)
#endif

typedef struct {
  pthread_mutex_t mu;
  sqlite3 *db;
  int closed;
  int has_open_stat;
  dev_t open_dev;
  ino_t open_ino;
  int64_t open_mtime_sec;
  int64_t open_mtime_nsec;
  int64_t open_size;
} hydra_sqlite_conn;

static pthread_once_t g_sqlite_class_once = PTHREAD_ONCE_INIT;
static lean_external_class *g_sqlite_conn_class = NULL;

static void sqlite_conn_finalize(void *p) {
  hydra_sqlite_conn *c = (hydra_sqlite_conn *)p;
  if (!c) return;
  if (c->db) {
    sqlite3_close_v2(c->db);
    c->db = NULL;
  }
  c->closed = 1;
  pthread_mutex_destroy(&c->mu);
  free(c);
}

static void noop_foreach(void *p, b_lean_obj_arg a) {
  (void)p;
  (void)a;
}

static void init_sqlite_class(void) {
  g_sqlite_conn_class = lean_register_external_class(sqlite_conn_finalize, noop_foreach);
}

static lean_external_class *sqlite_conn_class(void) {
  pthread_once(&g_sqlite_class_once, init_sqlite_class);
  return g_sqlite_conn_class;
}

static lean_obj_res mk_user_error(const char *msg) {
  return lean_io_result_mk_error(lean_mk_io_user_error(lean_mk_string(msg ? msg : "SQLite error")));
}

static lean_obj_res mk_sqlite_error(const char *prefix, sqlite3 *db) {
  const char *detail = db ? sqlite3_errmsg(db) : "no database handle";
  size_t plen = strlen(prefix);
  size_t dlen = detail ? strlen(detail) : 0;
  char *buf = (char *)malloc(plen + 2 + dlen + 1);
  if (!buf) return mk_user_error(prefix);
  memcpy(buf, prefix, plen);
  buf[plen] = ':';
  buf[plen + 1] = ' ';
  if (dlen > 0) memcpy(buf + plen + 2, detail, dlen);
  buf[plen + 2 + dlen] = '\0';
  lean_obj_res err = mk_user_error(buf);
  free(buf);
  return err;
}

static int cstr_has_embedded_nul(b_lean_obj_arg s) {
  const char *cstr = lean_string_cstr(s);
  size_t sz = lean_string_size(s);
  return sz == 0 || strlen(cstr) != sz - 1;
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

static int bind_params(sqlite3 *db, sqlite3_stmt *stmt, b_lean_obj_arg params_obj, char **err_out) {
  size_t n = lean_array_size(params_obj);
  int expected = sqlite3_bind_parameter_count(stmt);
  if ((size_t)expected != n) {
    *err_out = strdup("SQLite parameter count mismatch");
    return 0;
  }
  for (size_t i = 0; i < n; ++i) {
    b_lean_obj_arg p = lean_array_get_core(params_obj, i);
    int idx = (int)(i + 1);
    int rc = SQLITE_OK;
    if (lean_is_scalar(p)) {
      /* Param.null */
      rc = sqlite3_bind_null(stmt, idx);
    } else {
      unsigned tag = lean_obj_tag(p);
      if (tag == 1) {
        /* Param.int (value : Int64) */
        int64_t v = (int64_t)lean_ctor_get_uint64(p, 0);
        rc = sqlite3_bind_int64(stmt, idx, (sqlite3_int64)v);
      } else if (tag == 2) {
        /* Param.text (value : String) */
        b_lean_obj_arg s = lean_ctor_get(p, 0);
        if (cstr_has_embedded_nul(s)) {
          *err_out = strdup("SQLite text parameter contains embedded NUL byte");
          return 0;
        }
        const char *cstr = lean_string_cstr(s);
        size_t slen = lean_string_size(s) - 1;
        rc = sqlite3_bind_text64(stmt, idx, cstr, (sqlite3_uint64)slen, SQLITE_TRANSIENT, SQLITE_UTF8);
      } else if (tag == 3) {
        /* Param.blob (value : ByteArray) */
        b_lean_obj_arg ba = lean_ctor_get(p, 0);
        size_t blen = lean_sarray_size(ba);
        const uint8_t *bytes = lean_sarray_cptr(ba);
        rc = sqlite3_bind_blob64(stmt, idx, bytes, (sqlite3_uint64)blen, SQLITE_TRANSIENT);
      } else {
        *err_out = strdup("unknown SQLite parameter variant");
        return 0;
      }
    }
    if (rc != SQLITE_OK) {
      const char *msg = sqlite3_errmsg(db);
      *err_out = strdup(msg ? msg : "SQLite bind failed");
      return 0;
    }
  }
  return 1;
}

static int run_sql_impl(sqlite3 *db, const char *sql, b_lean_obj_arg params_obj,
                        int collect_rows, str_buf *out, char **err_out) {
  const char *tail = sql;
  int stmt_count = 0;
  int any_row = 0;

  while (tail && *tail) {
    sqlite3_stmt *stmt = NULL;
    const char *next_tail = NULL;
    int rc = sqlite3_prepare_v2(db, tail, -1, &stmt, &next_tail);
    if (rc != SQLITE_OK) {
      const char *msg = sqlite3_errmsg(db);
      *err_out = strdup(msg ? msg : "sqlite3_prepare_v2 failed");
      return 0;
    }
    if (!stmt) {
      tail = next_tail;
      continue;
    }
    stmt_count++;
    if (params_obj != NULL && stmt_count > 1) {
      sqlite3_finalize(stmt);
      *err_out = strdup("parameterized SQLite execution accepts a single SQL statement");
      return 0;
    }
    if (params_obj != NULL) {
      if (lean_array_size(params_obj) > 0 || sqlite3_bind_parameter_count(stmt) > 0) {
        if (!bind_params(db, stmt, params_obj, err_out)) {
          sqlite3_finalize(stmt);
          return 0;
        }
      }
    }
    int ncols = sqlite3_column_count(stmt);
    while ((rc = sqlite3_step(stmt)) == SQLITE_ROW) {
      if (!collect_rows) continue;
      if (any_row) {
        if (!buf_append(out, "\n", 1)) {
          sqlite3_finalize(stmt);
          *err_out = strdup("out of memory");
          return 0;
        }
      }
      any_row = 1;
      for (int c = 0; c < ncols; ++c) {
        if (c > 0) {
          if (!buf_append(out, "|", 1)) {
            sqlite3_finalize(stmt);
            *err_out = strdup("out of memory");
            return 0;
          }
        }
        int ctype = sqlite3_column_type(stmt, c);
        if (ctype == SQLITE_NULL) {
          continue;
        } else if (ctype == SQLITE_BLOB) {
          const uint8_t *blob = (const uint8_t *)sqlite3_column_blob(stmt, c);
          int blen = sqlite3_column_bytes(stmt, c);
          if (!blob && sqlite3_errcode(db) == SQLITE_NOMEM) {
            sqlite3_finalize(stmt);
            *err_out = strdup("out of memory");
            return 0;
          }
          static const char hex[] = "0123456789abcdef";
          for (int k = 0; k < blen; ++k) {
            char pair[2] = { hex[(blob[k] >> 4) & 0xF], hex[blob[k] & 0xF] };
            if (!buf_append(out, pair, 2)) {
              sqlite3_finalize(stmt);
              *err_out = strdup("out of memory");
              return 0;
            }
          }
        } else {
          const unsigned char *txt = sqlite3_column_text(stmt, c);
          int tlen = sqlite3_column_bytes(stmt, c);
          if (!txt && sqlite3_errcode(db) == SQLITE_NOMEM) {
            sqlite3_finalize(stmt);
            *err_out = strdup("out of memory");
            return 0;
          }
          if (txt && tlen > 0) {
            if (!buf_append(out, (const char *)txt, (size_t)tlen)) {
              sqlite3_finalize(stmt);
              *err_out = strdup("out of memory");
              return 0;
            }
          }
        }
      }
    }
    sqlite3_finalize(stmt);
    if (rc != SQLITE_DONE) {
      const char *msg = sqlite3_errmsg(db);
      *err_out = strdup(msg ? msg : "sqlite3_step failed");
      return 0;
    }
    tail = next_tail;
  }

  if (params_obj != NULL && stmt_count == 0) {
    *err_out = strdup("no SQL statement provided for parameterized execution");
    return 0;
  }
  return 1;
}

/* Self-contained Keccak-f[1600] SHA-3 implementation (FIPS 202, 0x06 suffix)
 * matching SQLite CLI's built-in sha3(X, SIZE) extension for 224/256/384/512 bits. */
static uint64_t rotl64(uint64_t x, unsigned n) {
  return (n == 0) ? x : ((x << n) | (x >> (64 - n)));
}

static void keccak_f1600(uint64_t st[25]) {
  static const uint64_t rc[24] = {
    0x0000000000000001ULL, 0x0000000000008082ULL, 0x800000000000808aULL, 0x8000000080008000ULL,
    0x000000000000808bULL, 0x0000000080000001ULL, 0x8000000080008081ULL, 0x8000000000008009ULL,
    0x000000000000008aULL, 0x0000000000000088ULL, 0x0000000080008009ULL, 0x000000008000000aULL,
    0x000000008000808bULL, 0x800000000000008bULL, 0x8000000000008089ULL, 0x8000000000008003ULL,
    0x8000000000008002ULL, 0x8000000000000080ULL, 0x000000000000800aULL, 0x800000008000000aULL,
    0x8000000080008081ULL, 0x8000000000008080ULL, 0x0000000080000001ULL, 0x8000000080008008ULL
  };
  static const unsigned rotc[24] = {
    1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 2, 14, 27, 41, 56, 8, 25, 43, 62, 18, 39, 61, 20, 44
  };
  static const unsigned piln[24] = {
    10, 7, 11, 17, 18, 3, 5, 16, 8, 21, 24, 4, 15, 23, 19, 13, 12, 2, 20, 14, 22, 9, 6, 1
  };
  for (int round = 0; round < 24; ++round) {
    uint64_t bc[5], t;
    for (int i = 0; i < 5; ++i)
      bc[i] = st[i] ^ st[i + 5] ^ st[i + 10] ^ st[i + 15] ^ st[i + 20];
    for (int i = 0; i < 5; ++i) {
      t = bc[(i + 4) % 5] ^ rotl64(bc[(i + 1) % 5], 1);
      for (int j = 0; j < 25; j += 5) st[j + i] ^= t;
    }
    t = st[1];
    for (int i = 0; i < 24; ++i) {
      unsigned j = piln[i];
      bc[0] = st[j];
      st[j] = rotl64(t, rotc[i]);
      t = bc[0];
    }
    for (int j = 0; j < 25; j += 5) {
      for (int i = 0; i < 5; ++i) bc[i] = st[j + i];
      for (int i = 0; i < 5; ++i) st[j + i] ^= (~bc[(i + 1) % 5]) & bc[(i + 2) % 5];
    }
    st[0] ^= rc[round];
  }
}

static void sha3_compute(const uint8_t *data, size_t len, unsigned bits, uint8_t *out) {
  unsigned out_len = bits / 8;
  unsigned rate = 200 - 2 * out_len;
  uint64_t st[25];
  uint8_t block[200];
  memset(st, 0, sizeof(st));
  size_t pos = 0;
  while (len - pos >= rate) {
    for (unsigned i = 0; i < rate / 8; ++i) {
      uint64_t lane = 0;
      for (unsigned b = 0; b < 8; ++b) lane |= ((uint64_t)data[pos + i * 8 + b]) << (b * 8);
      st[i] ^= lane;
    }
    keccak_f1600(st);
    pos += rate;
  }
  memset(block, 0, rate);
  size_t rem = len - pos;
  if (rem > 0) memcpy(block, data + pos, rem);
  block[rem] ^= 0x06;
  block[rate - 1] ^= 0x80;
  for (unsigned i = 0; i < rate / 8; ++i) {
    uint64_t lane = 0;
    for (unsigned b = 0; b < 8; ++b) lane |= ((uint64_t)block[i * 8 + b]) << (b * 8);
    st[i] ^= lane;
  }
  keccak_f1600(st);
  for (unsigned i = 0; i < out_len; ++i) {
    out[i] = (uint8_t)((st[i / 8] >> ((i % 8) * 8)) & 0xFFU);
  }
}

static void hydra_sha3_func(sqlite3_context *ctx, int argc, sqlite3_value **argv) {
  unsigned bits = 256;
  if (argc == 2) {
    if (sqlite3_value_type(argv[1]) == SQLITE_NULL) {
      sqlite3_result_null(ctx);
      return;
    }
    int64_t req = sqlite3_value_int64(argv[1]);
    if (req != 224 && req != 256 && req != 384 && req != 512) {
      sqlite3_result_error(ctx, "invalid sha3 size", -1);
      return;
    }
    bits = (unsigned)req;
  }
  if (sqlite3_value_type(argv[0]) == SQLITE_NULL) {
    sqlite3_result_null(ctx);
    return;
  }
  int nbytes = sqlite3_value_bytes(argv[0]);
  const uint8_t *data = (const uint8_t *)sqlite3_value_blob(argv[0]);
  if (!data && nbytes > 0) {
    sqlite3_result_error_nomem(ctx);
    return;
  }
  uint8_t digest[64];
  sha3_compute(data ? data : (const uint8_t *)"", (size_t)nbytes, bits, digest);
  sqlite3_result_blob(ctx, digest, (int)(bits / 8), SQLITE_TRANSIENT);
}

static void clear_temp_objects(sqlite3 *db) {
  if (!db || !sqlite3_get_autocommit(db)) return;
  for (;;) {
    sqlite3_stmt *q = NULL;
    if (sqlite3_prepare_v2(
          db,
          "SELECT type, name FROM temp.sqlite_schema "
          "WHERE type IN ('table', 'view') AND name NOT LIKE 'sqlite_%';",
          -1, &q, NULL) != SQLITE_OK) {
      if (q) sqlite3_finalize(q);
      return;
    }
    int rc = sqlite3_step(q);
    if (rc != SQLITE_ROW) {
      sqlite3_finalize(q);
      return;
    }
    const char *type = (const char *)sqlite3_column_text(q, 0);
    const char *name = (const char *)sqlite3_column_text(q, 1);
    str_buf drop = { NULL, 0, 0 };
    int is_view = (type && strcmp(type, "view") == 0);
    const char *prefix = is_view ? "DROP VIEW IF EXISTS temp.\"" : "DROP TABLE IF EXISTS temp.\"";
    int ok = name != NULL && buf_append(&drop, prefix, strlen(prefix));
    if (ok) {
      for (const char *p = name; *p; ++p) {
        if (*p == '"') {
          ok = buf_append(&drop, "\"\"", 2);
        } else {
          ok = buf_append(&drop, p, 1);
        }
        if (!ok) break;
      }
    }
    if (ok) ok = buf_append(&drop, "\";", 2);
    sqlite3_finalize(q);
    if (!ok) {
      free(drop.data);
      return;
    }
    char *errmsg = NULL;
    int drc = sqlite3_exec(db, drop.data, NULL, NULL, &errmsg);
    sqlite3_free(errmsg);
    free(drop.data);
    if (drc != SQLITE_OK) return;
  }
}

static int run_simple_query(sqlite3 *db, const char *sql, str_buf *out, char **err_out) {
  return run_sql_impl(db, sql, NULL, 1, out, err_out);
}

static void refresh_sqlite_stat_locked(hydra_sqlite_conn *c) {
  if (!c || !c->db) return;
  const char *db_path = sqlite3_db_filename(c->db, "main");
  if (db_path && db_path[0] != '\0') {
    struct stat st;
    if (stat(db_path, &st) == 0) {
      c->has_open_stat = 1;
      c->open_dev = st.st_dev;
      c->open_ino = st.st_ino;
      c->open_mtime_sec = HYDRA_STAT_MTIME_SEC(st);
      c->open_mtime_nsec = HYDRA_STAT_MTIME_NSEC(st);
      c->open_size = (int64_t)st.st_size;
    }
  }
}

lean_obj_res hydra_sqlite_open(b_lean_obj_arg path_obj, uint8_t create, uint8_t read_only,
                               uint32_t busy_ms, uint8_t foreign_keys,
                               uint8_t require_delete_mode, lean_obj_arg w) {
  (void)w;
  if (cstr_has_embedded_nul(path_obj)) {
    return mk_user_error("SQLite database path contains embedded NUL byte");
  }
  const char *path = lean_string_cstr(path_obj);
  int flags = SQLITE_OPEN_FULLMUTEX;
  if (read_only) {
    flags |= SQLITE_OPEN_READONLY;
  } else if (create) {
    flags |= SQLITE_OPEN_READWRITE | SQLITE_OPEN_CREATE;
  } else {
    flags |= SQLITE_OPEN_READWRITE;
  }

  sqlite3 *db = NULL;
  int rc = sqlite3_open_v2(path, &db, flags, NULL);
  if (rc != SQLITE_OK) {
    lean_obj_res err = mk_sqlite_error("SQLite open failed", db);
    if (db) sqlite3_close_v2(db);
    return err;
  }

  sqlite3_extended_result_codes(db, 1);
  if (sqlite3_create_function_v2(db, "sha3", 1, SQLITE_UTF8 | SQLITE_DETERMINISTIC, NULL,
                                 hydra_sha3_func, NULL, NULL, NULL) != SQLITE_OK ||
      sqlite3_create_function_v2(db, "sha3", 2, SQLITE_UTF8 | SQLITE_DETERMINISTIC, NULL,
                                 hydra_sha3_func, NULL, NULL, NULL) != SQLITE_OK) {
    lean_obj_res err = mk_sqlite_error("SQLite sha3 registration failed", db);
    sqlite3_close_v2(db);
    return err;
  }
  if (busy_ms > 0) {
    int clamped = busy_ms > (uint32_t)INT_MAX ? INT_MAX : (int)busy_ms;
    sqlite3_busy_timeout(db, clamped);
  }

  str_buf out = { NULL, 0, 0 };
  char *err_msg = NULL;

  if (!read_only) {
    if (!run_simple_query(db, "PRAGMA synchronous = EXTRA;", &out, &err_msg)) {
      lean_obj_res err = mk_user_error(err_msg);
      free(err_msg);
      free(out.data);
      sqlite3_close_v2(db);
      return err;
    }
  }
  if (foreign_keys) {
    out.len = 0;
    if (!run_simple_query(db, "PRAGMA foreign_keys = ON;", &out, &err_msg)) {
      lean_obj_res err = mk_user_error(err_msg);
      free(err_msg);
      free(out.data);
      sqlite3_close_v2(db);
      return err;
    }
  }
  if (require_delete_mode) {
    out.len = 0;
    const char *jm_sql = (create && !read_only) ? "PRAGMA journal_mode = DELETE;" : "PRAGMA journal_mode;";
    if (!run_simple_query(db, jm_sql, &out, &err_msg)) {
      lean_obj_res err = mk_user_error(err_msg);
      free(err_msg);
      free(out.data);
      sqlite3_close_v2(db);
      return err;
    }
    size_t start = 0;
    size_t end = out.len;
    while (start < end && is_ascii_ws(out.data[start])) start++;
    while (end > start && is_ascii_ws(out.data[end - 1])) end--;
    int is_delete = (out.data != NULL && end - start == 6 && memcmp(out.data + start, "delete", 6) == 0);
    if (!is_delete) {
      free(out.data);
      sqlite3_close_v2(db);
      return mk_user_error("SQLite database requires DELETE journal mode");
    }
  }
  free(out.data);
  sqlite3_db_release_memory(db);

  hydra_sqlite_conn *c = (hydra_sqlite_conn *)calloc(1, sizeof(hydra_sqlite_conn));
  if (!c) {
    sqlite3_close_v2(db);
    return mk_user_error("out of memory allocating SQLite connection");
  }
  if (pthread_mutex_init(&c->mu, NULL) != 0) {
    free(c);
    sqlite3_close_v2(db);
    return mk_user_error("failed to initialize SQLite connection mutex");
  }
  c->db = db;
  c->closed = 0;
  c->has_open_stat = 0;
  refresh_sqlite_stat_locked(c);
  return lean_io_result_mk_ok(lean_alloc_external(sqlite_conn_class(), c));
}

lean_obj_res hydra_sqlite_close(b_lean_obj_arg conn_obj, lean_obj_arg w) {
  (void)w;
  hydra_sqlite_conn *c = (hydra_sqlite_conn *)lean_get_external_data(conn_obj);
  pthread_mutex_lock(&c->mu);
  if (!c->closed && c->db) {
    sqlite3_close_v2(c->db);
    c->db = NULL;
    c->closed = 1;
  }
  pthread_mutex_unlock(&c->mu);
  return lean_io_result_mk_ok(lean_box(0));
}

static lean_obj_res run_conn_sql(b_lean_obj_arg conn_obj, b_lean_obj_arg sql_obj,
                                 b_lean_obj_arg params_obj, int collect_rows) {
  if (cstr_has_embedded_nul(sql_obj)) {
    return mk_user_error("SQLite query contains embedded NUL byte");
  }
  hydra_sqlite_conn *c = (hydra_sqlite_conn *)lean_get_external_data(conn_obj);
  pthread_mutex_lock(&c->mu);
  if (c->closed || !c->db) {
    pthread_mutex_unlock(&c->mu);
    return mk_user_error("SQLite connection is closed");
  }
  str_buf out = { NULL, 0, 0 };
  char *err_msg = NULL;
  int ok = run_sql_impl(c->db, lean_string_cstr(sql_obj), params_obj, collect_rows, &out, &err_msg);
  if (sqlite3_get_autocommit(c->db)) {
    clear_temp_objects(c->db);
    sqlite3_db_release_memory(c->db);
    refresh_sqlite_stat_locked(c);
  }
  pthread_mutex_unlock(&c->mu);
  if (!ok) {
    lean_obj_res err = mk_user_error(err_msg);
    free(err_msg);
    free(out.data);
    return err;
  }
  if (!collect_rows) {
    free(out.data);
    return lean_io_result_mk_ok(lean_box(0));
  }
  lean_obj_res s = buf_to_trimmed_lean_string(&out);
  free(out.data);
  return lean_io_result_mk_ok(s);
}

lean_obj_res hydra_sqlite_exec(b_lean_obj_arg conn_obj, b_lean_obj_arg sql_obj, lean_obj_arg w) {
  (void)w;
  return run_conn_sql(conn_obj, sql_obj, NULL, 0);
}

lean_obj_res hydra_sqlite_query_lines(b_lean_obj_arg conn_obj, b_lean_obj_arg sql_obj, lean_obj_arg w) {
  (void)w;
  return run_conn_sql(conn_obj, sql_obj, NULL, 1);
}

lean_obj_res hydra_sqlite_exec_params(b_lean_obj_arg conn_obj, b_lean_obj_arg sql_obj,
                                      b_lean_obj_arg params_obj, lean_obj_arg w) {
  (void)w;
  return run_conn_sql(conn_obj, sql_obj, params_obj, 0);
}

lean_obj_res hydra_sqlite_query_lines_params(b_lean_obj_arg conn_obj, b_lean_obj_arg sql_obj,
                                             b_lean_obj_arg params_obj, lean_obj_arg w) {
  (void)w;
  return run_conn_sql(conn_obj, sql_obj, params_obj, 1);
}

lean_obj_res hydra_sqlite_in_transaction(b_lean_obj_arg conn_obj, lean_obj_arg w) {
  (void)w;
  hydra_sqlite_conn *c = (hydra_sqlite_conn *)lean_get_external_data(conn_obj);
  pthread_mutex_lock(&c->mu);
  if (c->closed || !c->db) {
    pthread_mutex_unlock(&c->mu);
    return mk_user_error("SQLite connection is closed");
  }
  int active = !sqlite3_get_autocommit(c->db);
  pthread_mutex_unlock(&c->mu);
  return lean_io_result_mk_ok(lean_box((uint8_t)(active ? 1 : 0)));
}

lean_obj_res hydra_sqlite_is_open(b_lean_obj_arg conn_obj, lean_obj_arg w) {
  (void)w;
  hydra_sqlite_conn *c = (hydra_sqlite_conn *)lean_get_external_data(conn_obj);
  pthread_mutex_lock(&c->mu);
  int open = (!c->closed && c->db != NULL);
  pthread_mutex_unlock(&c->mu);
  return lean_io_result_mk_ok(lean_box((uint8_t)(open ? 1 : 0)));
}

lean_obj_res hydra_sqlite_reset_temp(b_lean_obj_arg conn_obj, lean_obj_arg w) {
  (void)w;
  hydra_sqlite_conn *c = (hydra_sqlite_conn *)lean_get_external_data(conn_obj);
  pthread_mutex_lock(&c->mu);
  if (!c->closed && c->db != NULL && sqlite3_get_autocommit(c->db)) {
    clear_temp_objects(c->db);
    sqlite3_db_release_memory(c->db);
    refresh_sqlite_stat_locked(c);
  }
  pthread_mutex_unlock(&c->mu);
  return lean_io_result_mk_ok(lean_box(0));
}

lean_obj_res hydra_sqlite_same_file(b_lean_obj_arg conn_obj, b_lean_obj_arg path_obj, lean_obj_arg w) {
  (void)w;
  if (cstr_has_embedded_nul(path_obj)) {
    return lean_io_result_mk_ok(lean_box(0));
  }
  hydra_sqlite_conn *c = (hydra_sqlite_conn *)lean_get_external_data(conn_obj);
  pthread_mutex_lock(&c->mu);
  int same = 0;
  if (!c->closed && c->db != NULL) {
    const char *db_path = sqlite3_db_filename(c->db, "main");
    const char *req_path = lean_string_cstr(path_obj);
    if (strcmp(req_path, ":memory:") == 0 || strncmp(req_path, "file::memory:", 13) == 0) {
      same = (db_path != NULL && db_path[0] == '\0');
    } else {
      int moved = 0;
      int frc = sqlite3_file_control(c->db, "main", SQLITE_FCNTL_HAS_MOVED, &moved);
      if (frc == SQLITE_OK && moved != 0) {
        same = 0;
      } else if (c->has_open_stat && db_path && db_path[0] != '\0') {
        struct stat s_req;
        if (stat(req_path, &s_req) == 0) {
          same = (c->open_dev == s_req.st_dev &&
                  c->open_ino == s_req.st_ino &&
                  c->open_mtime_sec == HYDRA_STAT_MTIME_SEC(s_req) &&
                  c->open_mtime_nsec == HYDRA_STAT_MTIME_NSEC(s_req) &&
                  c->open_size == (int64_t)s_req.st_size);
        }
      }
    }
  }
  pthread_mutex_unlock(&c->mu);
  return lean_io_result_mk_ok(lean_box((uint8_t)(same ? 1 : 0)));
}
