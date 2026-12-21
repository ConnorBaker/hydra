#define _POSIX_C_SOURCE 200809L
#include <lean/lean.h>
#include <limits.h>
#include <pthread.h>
#include <sqlite3.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef struct {
  pthread_mutex_t mu;
  sqlite3 *db;
  int closed;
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

static int run_simple_query(sqlite3 *db, const char *sql, str_buf *out, char **err_out) {
  return run_sql_impl(db, sql, NULL, 1, out, err_out);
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
