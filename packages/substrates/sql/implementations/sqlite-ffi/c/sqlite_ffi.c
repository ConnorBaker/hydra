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

#define HYDRA_STMT_CACHE_CAP 64

typedef struct {
  char *sql;
  size_t sql_len;
  uint64_t sql_hash;
  sqlite3_stmt *stmt;
  uint64_t last_used;
} cached_stmt;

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
  cached_stmt stmt_cache[HYDRA_STMT_CACHE_CAP];
  size_t stmt_cache_count;
  uint64_t stmt_cache_clock;
} hydra_sqlite_conn;

static pthread_once_t g_sqlite_class_once = PTHREAD_ONCE_INIT;
static lean_external_class *g_sqlite_conn_class = NULL;

static void stmt_cache_clear(hydra_sqlite_conn *c) {
  if (!c) return;
  for (size_t i = 0; i < HYDRA_STMT_CACHE_CAP; ++i) {
    if (c->stmt_cache[i].stmt) {
      sqlite3_finalize(c->stmt_cache[i].stmt);
      c->stmt_cache[i].stmt = NULL;
    }
    free(c->stmt_cache[i].sql);
    c->stmt_cache[i].sql = NULL;
    c->stmt_cache[i].sql_len = 0;
    c->stmt_cache[i].sql_hash = 0;
    c->stmt_cache[i].last_used = 0;
  }
  c->stmt_cache_count = 0;
}

static void sqlite_conn_finalize(void *p) {
  hydra_sqlite_conn *c = (hydra_sqlite_conn *)p;
  if (!c) return;
  stmt_cache_clear(c);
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

static char *strdup_sqlite_err(sqlite3 *db, const char *fallback) {
  const char *detail = db ? sqlite3_errmsg(db) : NULL;
  const char *msg = (detail && detail[0] != '\0') ? detail : (fallback ? fallback : "SQLite error");
  if (!db) return strdup(msg);
  int code = sqlite3_extended_errcode(db);
  size_t mlen = strlen(msg);
  char tag[48];
  int tlen = snprintf(tag, sizeof(tag), " [SQLITE_ERRCODE %d]", code);
  if (tlen <= 0) return strdup(msg);
  char *buf = (char *)malloc(mlen + (size_t)tlen + 1);
  if (!buf) return strdup(msg);
  memcpy(buf, msg, mlen);
  memcpy(buf + mlen, tag, (size_t)tlen);
  buf[mlen + (size_t)tlen] = '\0';
  return buf;
}

static lean_obj_res mk_sqlite_error(const char *prefix, sqlite3 *db) {
  char *detail = db ? strdup_sqlite_err(db, "SQLite error") : strdup("no database handle");
  if (!detail) return mk_user_error(prefix);
  size_t plen = strlen(prefix);
  size_t dlen = strlen(detail);
  char *buf = (char *)malloc(plen + 2 + dlen + 1);
  if (!buf) {
    free(detail);
    return mk_user_error(prefix);
  }
  memcpy(buf, prefix, plen);
  buf[plen] = ':';
  buf[plen + 1] = ' ';
  memcpy(buf + plen + 2, detail, dlen);
  buf[plen + 2 + dlen] = '\0';
  lean_obj_res err = mk_user_error(buf);
  free(detail);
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

static char ascii_lower(char ch) {
  return (ch >= 'A' && ch <= 'Z') ? (char)(ch + ('a' - 'A')) : ch;
}

static int is_ascii_ident_char(char ch) {
  return (ch >= 'a' && ch <= 'z') || (ch >= 'A' && ch <= 'Z') ||
         (ch >= '0' && ch <= '9') || ch == '_';
}

static int contains_ident_token_ci(const char *hay, size_t hay_len, const char *needle, size_t needle_len) {
  if (needle_len == 0) return 1;
  if (hay_len < needle_len) return 0;
  size_t limit = hay_len - needle_len;
  for (size_t i = 0; i <= limit; ++i) {
    if (i > 0 && is_ascii_ident_char(hay[i - 1])) continue;
    if (i + needle_len < hay_len && is_ascii_ident_char(hay[i + needle_len])) continue;
    size_t j = 0;
    while (j < needle_len && ascii_lower(hay[i + j]) == needle[j]) j++;
    if (j == needle_len) return 1;
  }
  return 0;
}

static int is_keyword_eq(const char *tok, size_t tok_len, const char *kw) {
  size_t kw_len = strlen(kw);
  if (tok_len != kw_len) return 0;
  for (size_t i = 0; i < kw_len; ++i) {
    if (ascii_lower(tok[i]) != kw[i]) return 0;
  }
  return 1;
}

static const char *skip_ws_and_comments(const char *p) {
  while (p && *p) {
    if (is_ascii_ws(*p)) {
      p++;
    } else if (p[0] == '-' && p[1] == '-') {
      p += 2;
      while (*p && *p != '\n') p++;
    } else if (p[0] == '/' && p[1] == '*') {
      p += 2;
      while (*p && !(p[0] == '*' && p[1] == '/')) p++;
      if (!*p) return NULL;
      p += 2;
    } else {
      break;
    }
  }
  return p;
}

static int tail_is_empty_or_comments(const char *tail) {
  if (!tail) return 1;
  const char *p = skip_ws_and_comments(tail);
  return (p != NULL && *p == '\0');
}

static uint64_t hash_sql(const char *sql, size_t len) {
  uint64_t h = 14695981039346656037ULL;
  for (size_t i = 0; i < len; ++i) {
    h ^= (uint64_t)(unsigned char)sql[i];
    h *= 1099511628211ULL;
  }
  return h;
}

static int is_sql_cacheable(const char *sql, size_t len) {
  if (!sql || len == 0 || len > (size_t)INT_MAX) return 0;
  if (contains_ident_token_ci(sql, len, "temp", 4) ||
      contains_ident_token_ci(sql, len, "temporary", 9)) return 0;
  const char *p = skip_ws_and_comments(sql);
  if (!p || !*p) return 0;
  const char *start = p;
  while (*p && is_ascii_ident_char(*p)) p++;
  size_t tok_len = (size_t)(p - start);
  if (tok_len == 0) return 0;
  if (is_keyword_eq(start, tok_len, "pragma") ||
      is_keyword_eq(start, tok_len, "create") ||
      is_keyword_eq(start, tok_len, "drop") ||
      is_keyword_eq(start, tok_len, "alter") ||
      is_keyword_eq(start, tok_len, "attach") ||
      is_keyword_eq(start, tok_len, "detach") ||
      is_keyword_eq(start, tok_len, "vacuum") ||
      is_keyword_eq(start, tok_len, "reindex") ||
      is_keyword_eq(start, tok_len, "analyze") ||
      is_keyword_eq(start, tok_len, "explain")) {
    return 0;
  }
  return 1;
}

static sqlite3_stmt *stmt_cache_lookup(hydra_sqlite_conn *c, const char *sql,
                                       size_t len, uint64_t hash) {
  for (size_t i = 0; i < HYDRA_STMT_CACHE_CAP; ++i) {
    cached_stmt *e = &c->stmt_cache[i];
    if (e->stmt && e->sql_hash == hash && e->sql_len == len &&
        memcmp(e->sql, sql, len) == 0) {
      e->last_used = ++c->stmt_cache_clock;
      return e->stmt;
    }
  }
  return NULL;
}

static int stmt_cache_put(hydra_sqlite_conn *c, const char *sql, size_t len,
                          uint64_t hash, sqlite3_stmt *stmt) {
  char *copy = (char *)malloc(len + 1);
  if (!copy) return 0;
  memcpy(copy, sql, len);
  copy[len] = '\0';

  size_t slot = HYDRA_STMT_CACHE_CAP;
  for (size_t i = 0; i < HYDRA_STMT_CACHE_CAP; ++i) {
    if (!c->stmt_cache[i].stmt) {
      slot = i;
      break;
    }
  }
  if (slot == HYDRA_STMT_CACHE_CAP) {
    slot = 0;
    uint64_t oldest = c->stmt_cache[0].last_used;
    for (size_t i = 1; i < HYDRA_STMT_CACHE_CAP; ++i) {
      if (c->stmt_cache[i].last_used < oldest) {
        oldest = c->stmt_cache[i].last_used;
        slot = i;
      }
    }
  }

  cached_stmt *e = &c->stmt_cache[slot];
  if (e->stmt) {
    sqlite3_finalize(e->stmt);
    e->stmt = NULL;
    free(e->sql);
    e->sql = NULL;
  } else {
    c->stmt_cache_count++;
  }
  e->sql = copy;
  e->sql_len = len;
  e->sql_hash = hash;
  e->stmt = stmt;
  e->last_used = ++c->stmt_cache_clock;
  return 1;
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
      *err_out = strdup_sqlite_err(db, "SQLite bind failed");
      return 0;
    }
  }
  return 1;
}

static int step_stmt(sqlite3 *db, sqlite3_stmt *stmt, int collect_rows,
                     int *any_row, str_buf *out, char **err_out) {
  int ncols = sqlite3_column_count(stmt);
  int rc;
  while ((rc = sqlite3_step(stmt)) == SQLITE_ROW) {
    if (!collect_rows) continue;
    if (*any_row) {
      if (!buf_append(out, "\n", 1)) {
        *err_out = strdup("out of memory");
        return 0;
      }
    }
    *any_row = 1;
    for (int c = 0; c < ncols; ++c) {
      if (c > 0) {
        if (!buf_append(out, "|", 1)) {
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
          *err_out = strdup("out of memory");
          return 0;
        }
        static const char hex[] = "0123456789abcdef";
        for (int k = 0; k < blen; ++k) {
          char pair[2] = { hex[(blob[k] >> 4) & 0xF], hex[blob[k] & 0xF] };
          if (!buf_append(out, pair, 2)) {
            *err_out = strdup("out of memory");
            return 0;
          }
        }
      } else {
        const unsigned char *txt = sqlite3_column_text(stmt, c);
        int tlen = sqlite3_column_bytes(stmt, c);
        if (!txt && sqlite3_errcode(db) == SQLITE_NOMEM) {
          *err_out = strdup("out of memory");
          return 0;
        }
        if (txt && tlen > 0) {
          if (!buf_append(out, (const char *)txt, (size_t)tlen)) {
            *err_out = strdup("out of memory");
            return 0;
          }
        }
      }
    }
  }
  if (rc != SQLITE_DONE) {
    *err_out = strdup_sqlite_err(db, "sqlite3_step failed");
    return 0;
  }
  return 1;
}

static int step_stmt_cells(sqlite3 *db, sqlite3_stmt *stmt, lean_obj_res *rows_out, char **err_out) {
  static const char hex[] = "0123456789abcdef";
  int ncols = sqlite3_column_count(stmt);
  lean_obj_res rows = *rows_out;
  int rc;
  while ((rc = sqlite3_step(stmt)) == SQLITE_ROW) {
    lean_obj_res row = lean_alloc_array(0, (size_t)ncols);
    for (int c = 0; c < ncols; ++c) {
      int ctype = sqlite3_column_type(stmt, c);
      lean_obj_res cell;
      if (ctype == SQLITE_NULL) {
        cell = lean_box(0);
      } else if (ctype == SQLITE_BLOB) {
        const uint8_t *blob = (const uint8_t *)sqlite3_column_blob(stmt, c);
        int blen = sqlite3_column_bytes(stmt, c);
        if (!blob && blen > 0) {
          lean_dec_ref(row);
          lean_dec_ref(rows);
          *rows_out = lean_alloc_array(0, 0);
          *err_out = strdup("out of memory");
          return 0;
        }
        char *hbuf = (blen > 0) ? (char *)malloc((size_t)blen * 2) : NULL;
        if (blen > 0 && !hbuf) {
          lean_dec_ref(row);
          lean_dec_ref(rows);
          *rows_out = lean_alloc_array(0, 0);
          *err_out = strdup("out of memory");
          return 0;
        }
        for (int k = 0; k < blen; ++k) {
          hbuf[k * 2] = hex[(blob[k] >> 4) & 0xF];
          hbuf[k * 2 + 1] = hex[blob[k] & 0xF];
        }
        lean_obj_res s = (blen > 0) ? lean_mk_string_from_bytes(hbuf, (size_t)blen * 2) : lean_mk_string("");
        free(hbuf);
        lean_obj_res opt = lean_alloc_ctor(1, 1, 0);
        lean_ctor_set(opt, 0, s);
        cell = opt;
      } else {
        const unsigned char *txt = sqlite3_column_text(stmt, c);
        int tlen = sqlite3_column_bytes(stmt, c);
        if (!txt && sqlite3_errcode(db) == SQLITE_NOMEM) {
          lean_dec_ref(row);
          lean_dec_ref(rows);
          *rows_out = lean_alloc_array(0, 0);
          *err_out = strdup("out of memory");
          return 0;
        }
        lean_obj_res s = (txt && tlen > 0)
          ? lean_mk_string_from_bytes((const char *)txt, (size_t)tlen)
          : lean_mk_string("");
        lean_obj_res opt = lean_alloc_ctor(1, 1, 0);
        lean_ctor_set(opt, 0, s);
        cell = opt;
      }
      row = lean_array_push(row, cell);
    }
    rows = lean_array_push(rows, row);
  }
  *rows_out = rows;
  if (rc != SQLITE_DONE) {
    *err_out = strdup_sqlite_err(db, "sqlite3_step failed");
    return 0;
  }
  return 1;
}

static int verify_no_extra_stmt(sqlite3 *db, const char *tail, char **err_out) {
  const char *rem = tail;
  while (rem && *rem) {
    sqlite3_stmt *extra = NULL;
    const char *next_rem = NULL;
    int rc = sqlite3_prepare_v2(db, rem, -1, &extra, &next_rem);
    if (rc != SQLITE_OK) {
      *err_out = strdup_sqlite_err(db, "sqlite3_prepare_v2 failed");
      return 0;
    }
    if (extra) {
      sqlite3_finalize(extra);
      *err_out = strdup("parameterized SQLite execution accepts a single SQL statement");
      return 0;
    }
    rem = next_rem;
  }
  return 1;
}

static int acquire_single_stmt(hydra_sqlite_conn *c, const char *sql, size_t sql_len,
                               sqlite3_stmt **stmt_out, int *cached_out, char **err_out) {
  *stmt_out = NULL;
  *cached_out = 0;

  if (is_sql_cacheable(sql, sql_len)) {
    uint64_t hash = hash_sql(sql, sql_len);
    sqlite3_stmt *hit = stmt_cache_lookup(c, sql, sql_len, hash);
    if (hit) {
      *stmt_out = hit;
      *cached_out = 1;
      return 1;
    }
    sqlite3_stmt *stmt = NULL;
    const char *tail = NULL;
    int rc = sqlite3_prepare_v3(c->db, sql, (int)sql_len, SQLITE_PREPARE_PERSISTENT, &stmt, &tail);
    if (rc != SQLITE_OK) {
      *err_out = strdup_sqlite_err(c->db, "sqlite3_prepare_v3 failed");
      return 0;
    }
    if (!stmt) {
      *err_out = strdup("no SQL statement provided for parameterized execution");
      return 0;
    }
    if (tail_is_empty_or_comments(tail)) {
      *stmt_out = stmt;
      *cached_out = stmt_cache_put(c, sql, sql_len, hash, stmt);
      return 1;
    }
    if (!verify_no_extra_stmt(c->db, tail, err_out)) {
      sqlite3_finalize(stmt);
      return 0;
    }
    *stmt_out = stmt;
    *cached_out = 0;
    return 1;
  }

  const char *tail = sql;
  sqlite3_stmt *found = NULL;
  while (tail && *tail) {
    sqlite3_stmt *stmt = NULL;
    const char *next_tail = NULL;
    int rc = sqlite3_prepare_v2(c->db, tail, -1, &stmt, &next_tail);
    if (rc != SQLITE_OK) {
      *err_out = strdup_sqlite_err(c->db, "sqlite3_prepare_v2 failed");
      if (found) sqlite3_finalize(found);
      return 0;
    }
    if (stmt) {
      if (found) {
        sqlite3_finalize(stmt);
        sqlite3_finalize(found);
        *err_out = strdup("parameterized SQLite execution accepts a single SQL statement");
        return 0;
      }
      found = stmt;
    }
    tail = next_tail;
  }
  if (!found) {
    *err_out = strdup("no SQL statement provided for parameterized execution");
    return 0;
  }
  *stmt_out = found;
  *cached_out = 0;
  return 1;
}

static int run_sql_impl(sqlite3 *db, const char *sql, int collect_rows,
                        str_buf *out, char **err_out) {
  const char *tail = sql;
  int any_row = 0;

  while (tail && *tail) {
    sqlite3_stmt *stmt = NULL;
    const char *next_tail = NULL;
    int rc = sqlite3_prepare_v2(db, tail, -1, &stmt, &next_tail);
    if (rc != SQLITE_OK) {
      *err_out = strdup_sqlite_err(db, "sqlite3_prepare_v2 failed");
      return 0;
    }
    if (!stmt) {
      tail = next_tail;
      continue;
    }
    int ok = step_stmt(db, stmt, collect_rows, &any_row, out, err_out);
    sqlite3_finalize(stmt);
    if (!ok) return 0;
    tail = next_tail;
  }
  return 1;
}

static int run_params_sql_cached(hydra_sqlite_conn *c, const char *sql, size_t sql_len,
                                 b_lean_obj_arg params_obj, int collect_rows,
                                 str_buf *out, char **err_out) {
  sqlite3_stmt *stmt = NULL;
  int cached = 0;
  if (!acquire_single_stmt(c, sql, sql_len, &stmt, &cached, err_out)) {
    return 0;
  }
  int ok = 1;
  int any_row = 0;
  if (lean_array_size(params_obj) > 0 || sqlite3_bind_parameter_count(stmt) > 0) {
    ok = bind_params(c->db, stmt, params_obj, err_out);
  }
  if (ok) {
    ok = step_stmt(c->db, stmt, collect_rows, &any_row, out, err_out);
  }
  if (cached) {
    sqlite3_reset(stmt);
    sqlite3_clear_bindings(stmt);
  } else {
    sqlite3_finalize(stmt);
  }
  return ok;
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
  return run_sql_impl(db, sql, 1, out, err_out);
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
  stmt_cache_clear(c);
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
  const char *sql = lean_string_cstr(sql_obj);
  size_t sql_len = lean_string_size(sql_obj) - 1;
  int ok = params_obj != NULL
    ? run_params_sql_cached(c, sql, sql_len, params_obj, collect_rows, &out, &err_msg)
    : run_sql_impl(c->db, sql, collect_rows, &out, &err_msg);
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

lean_obj_res hydra_sqlite_query_cells_params(b_lean_obj_arg conn_obj, b_lean_obj_arg sql_obj,
                                             b_lean_obj_arg params_obj, lean_obj_arg w) {
  (void)w;
  if (cstr_has_embedded_nul(sql_obj)) {
    return mk_user_error("SQLite query contains embedded NUL byte");
  }
  hydra_sqlite_conn *c = (hydra_sqlite_conn *)lean_get_external_data(conn_obj);
  pthread_mutex_lock(&c->mu);
  if (c->closed || !c->db) {
    pthread_mutex_unlock(&c->mu);
    return mk_user_error("SQLite connection is closed");
  }
  const char *sql = lean_string_cstr(sql_obj);
  size_t sql_len = lean_string_size(sql_obj) - 1;
  sqlite3_stmt *stmt = NULL;
  int cached = 0;
  char *err_msg = NULL;
  lean_obj_res rows = lean_alloc_array(0, 0);
  int ok = acquire_single_stmt(c, sql, sql_len, &stmt, &cached, &err_msg);
  if (ok) {
    if (lean_array_size(params_obj) > 0 || sqlite3_bind_parameter_count(stmt) > 0) {
      ok = bind_params(c->db, stmt, params_obj, &err_msg);
    }
    if (ok) {
      ok = step_stmt_cells(c->db, stmt, &rows, &err_msg);
    }
    if (cached) {
      sqlite3_reset(stmt);
      sqlite3_clear_bindings(stmt);
    } else {
      sqlite3_finalize(stmt);
    }
  }
  if (sqlite3_get_autocommit(c->db)) {
    clear_temp_objects(c->db);
    sqlite3_db_release_memory(c->db);
    refresh_sqlite_stat_locked(c);
  }
  pthread_mutex_unlock(&c->mu);
  if (!ok) {
    lean_dec_ref(rows);
    lean_obj_res err = mk_user_error(err_msg);
    free(err_msg);
    return err;
  }
  return lean_io_result_mk_ok(rows);
}

lean_obj_res hydra_sqlite_exec_batch_params(b_lean_obj_arg conn_obj,
                                            b_lean_obj_arg begin_sql_obj,
                                            b_lean_obj_arg stmt_sql_obj,
                                            b_lean_obj_arg rows_obj,
                                            b_lean_obj_arg commit_sql_obj,
                                            lean_obj_arg w) {
  (void)w;
  if (cstr_has_embedded_nul(begin_sql_obj) ||
      cstr_has_embedded_nul(stmt_sql_obj) ||
      cstr_has_embedded_nul(commit_sql_obj)) {
    return mk_user_error("SQLite query contains embedded NUL byte");
  }
  hydra_sqlite_conn *c = (hydra_sqlite_conn *)lean_get_external_data(conn_obj);
  pthread_mutex_lock(&c->mu);
  if (c->closed || !c->db) {
    pthread_mutex_unlock(&c->mu);
    return mk_user_error("SQLite connection is closed");
  }

  const char *begin_sql = lean_string_cstr(begin_sql_obj);
  const char *stmt_sql = lean_string_cstr(stmt_sql_obj);
  size_t stmt_sql_len = lean_string_size(stmt_sql_obj) - 1;
  const char *commit_sql = lean_string_cstr(commit_sql_obj);
  size_t nrows = lean_array_size(rows_obj);

  str_buf out = { NULL, 0, 0 };
  char *err_msg = NULL;
  int ok = 1;
  int any_row = 0;
  sqlite3_stmt *stmt = NULL;
  int cached = 0;

  if (begin_sql[0] != '\0') {
    ok = run_sql_impl(c->db, begin_sql, 0, &out, &err_msg);
  }
  if (ok) {
    ok = acquire_single_stmt(c, stmt_sql, stmt_sql_len, &stmt, &cached, &err_msg);
  }
  if (ok) {
    for (size_t i = 0; i < nrows; ++i) {
      b_lean_obj_arg params_obj = lean_array_get_core(rows_obj, i);
      if (lean_array_size(params_obj) > 0 || sqlite3_bind_parameter_count(stmt) > 0) {
        ok = bind_params(c->db, stmt, params_obj, &err_msg);
      }
      if (ok) {
        ok = step_stmt(c->db, stmt, 1, &any_row, &out, &err_msg);
      }
      sqlite3_reset(stmt);
      sqlite3_clear_bindings(stmt);
      if (!ok) break;
    }
    if (!cached) {
      sqlite3_finalize(stmt);
      stmt = NULL;
    }
  }
  if (ok && commit_sql[0] != '\0') {
    ok = run_sql_impl(c->db, commit_sql, 0, &out, &err_msg);
  }
  if (!ok && !sqlite3_get_autocommit(c->db)) {
    char *rb_err = NULL;
    sqlite3_exec(c->db, "ROLLBACK;", NULL, NULL, &rb_err);
    sqlite3_free(rb_err);
  }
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
  lean_obj_res s = buf_to_trimmed_lean_string(&out);
  free(out.data);
  return lean_io_result_mk_ok(s);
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
