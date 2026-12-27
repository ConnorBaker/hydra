import pathlib, re, collections, hashlib

out_dir = pathlib.Path("/home/connorbaker/.gemini/antigravity-cli/brain/926763d3-3f9e-4726-ba76-2f7e4966d1d2/scratch/carbon_deep_audit")

def pkg_of(s: str) -> str:
    parts = s.split("/")
    if parts[0] == "services":
        return f"services/{parts[1]}" if len(parts) > 1 else "services"
    if parts[0] == "packages":
        return "/".join(parts[:3]) if len(parts) >= 3 else s
    return parts[0]

def subpkg_of(s: str) -> str:
    parts = s.split("/")
    if parts[0] == "services":
        return f"services/{parts[1]}"
    if "implementations" in parts:
        i = parts.index("implementations")
        return "/".join(parts[:i+2])
    return "/".join(parts[:4])

def strip_comments(txt: str) -> str:
    def repl(m): return "\n" * m.group(0).count("\n")
    txt = re.sub(r'/-.*?-/', repl, txt, flags=re.S)
    return "\n".join(line.split("--", 1)[0] for line in txt.splitlines())

def norm_type(t: str) -> str:
    t = re.sub(r'\s+', ' ', t.strip())
    t = re.sub(r'\b(?:[A-Z][A-Za-z0-9_]*\.)+([A-Za-z_][A-Za-z0-9_]*)', r'\1', t)
    return t

files = []
for root in ("packages", "services"):
    for p in sorted(pathlib.Path(root).rglob("*.lean")):
        if "/.lake/" not in p.as_posix():
            files.append(p)

struct_clusters = collections.defaultdict(list)
ind_clusters = collections.defaultdict(list)
sig_clusters = collections.defaultdict(list)

decl_struct_re = re.compile(r'^(?:@\[[^\]]*\]\s*)*(?:public\s+|private\s+|protected\s+)?(structure|inductive)\s+([A-Za-z_][A-Za-z0-9_.\'«»]*)[^\n]*\bwhere\b', re.M)
decl_def_re = re.compile(r'^(?:@\[[^\]]*\]\s*)*(?:public\s+|private\s+|protected\s+)?(?:noncomputable\s+)?(def|abbrev)\s+([A-Za-z_][A-Za-z0-9_.\'«»]*)\s*((?:\([^)]*\)\s*|\{[^}]*\}\s*)*):\s*([^\n:=]+)', re.M)

for p in files:
    s = p.as_posix()
    pkg = pkg_of(s)
    sub = subpkg_of(s)
    raw = strip_comments(p.read_text(encoding="utf-8", errors="ignore"))
    lines = raw.splitlines()
    for m in decl_struct_re.finditer(raw):
        kind, name = m.group(1), m.group(2)
        ln = raw[:m.start()].count("\n") + 1
        body = []
        for bl in lines[ln:ln+40]:
            if bl.strip() == "":
                if body: break
                continue
            if not bl.startswith((" ", "\t")): break
            bs = bl.strip()
            if bs.startswith("deriving "): break
            body.append(bs)
        if not body: continue
        if kind == "structure":
            ftypes = []
            for bl in body:
                if ":" in bl and not bl.startswith("|"):
                    rhs = bl.split(":", 1)[1].split(":=", 1)[0]
                    ftypes.append(norm_type(rhs))
            if len(ftypes) >= 2:
                key = f"({len(ftypes)} fields) " + " × ".join(sorted(ftypes))
                struct_clusters[key].append((pkg, sub, s, ln, name, ftypes))
        else:
            ctors = []
            for bl in body:
                if bl.startswith("|"):
                    cbody = bl[1:].strip()
                    if ":" in cbody:
                        rhs = cbody.split(":", 1)[1].strip()
                        ctors.append(norm_type(rhs))
                    else:
                        toks = cbody.split()
                        ctors.append(f"arity:{len(toks)-1}")
            if len(ctors) >= 2:
                key = f"({len(ctors)} ctors) " + " | ".join(sorted(ctors))
                ind_clusters[key].append((pkg, sub, s, ln, name, ctors))
    for m in decl_def_re.finditer(raw):
        kind, name, binders, ret = m.group(1), m.group(2), m.group(3), m.group(4)
        ln = raw[:m.start()].count("\n") + 1
        btypes = []
        for bm in re.finditer(r'\(([^):]+):([^)]+)\)', binders):
            names = [x for x in bm.group(1).strip().split() if x]
            bt = norm_type(bm.group(2))
            for _ in names:
                btypes.append(bt)
        if len(btypes) >= 2:
            rt = norm_type(ret)
            key = " → ".join(btypes) + " → " + rt
            sig_clusters[key].append((pkg, sub, s, ln, f"{kind} {name}"))

lines_out = ["# Cross-Slice Normalized Type Clusters (Structures & Inductives appearing in >= 2 distinct top-level packages)", ""]
lines_out.append("## Structure Clusters (field-type multiset match across >= 2 subsystems)")
sc_multi = [(k, v) for k, v in struct_clusters.items() if len({x[0] for x in v}) >= 2]
sc_multi.sort(key=lambda kv: (-len({x[0] for x in kv[1]}), -len(kv[1]), kv[0]))
lines_out.append(f"Total cross-subsystem structure clusters: {len(sc_multi)}")
lines_out.append("")
for k, v in sc_multi[:180]:
    pkgs = sorted({x[0] for x in v})
    lines_out.append(f"### [{len(v)} structs, {len(pkgs)} subsystems] {k}")
    for _, _, s, ln, nm, _ in v[:20]:
        lines_out.append(f"  - {s}:{ln}  `structure {nm}`")
    if len(v) > 20: lines_out.append(f"  - ... (+{len(v)-20} more)")
    lines_out.append("")

lines_out.append("## Inductive Clusters (constructor-shape multiset match across >= 2 subsystems)")
ic_multi = [(k, v) for k, v in ind_clusters.items() if len({x[0] for x in v}) >= 2]
ic_multi.sort(key=lambda kv: (-len({x[0] for x in kv[1]}), -len(kv[1]), kv[0]))
lines_out.append(f"Total cross-subsystem inductive clusters: {len(ic_multi)}")
lines_out.append("")
for k, v in ic_multi[:120]:
    pkgs = sorted({x[0] for x in v})
    lines_out.append(f"### [{len(v)} inductives, {len(pkgs)} subsystems] {k}")
    for _, _, s, ln, nm, _ in v[:20]:
        lines_out.append(f"  - {s}:{ln}  `inductive {nm}`")
    if len(v) > 20: lines_out.append(f"  - ... (+{len(v)-20} more)")
    lines_out.append("")
(out_dir / "cross_slice_type_clusters.txt").write_text("\n".join(lines_out) + "\n")

sig_out = ["# Cross-Slice Normalized Function Signature Clusters (>= 2 args, appearing in >= 2 distinct subsystems)", ""]
sig_multi = [(k, v) for k, v in sig_clusters.items() if len({x[0] for x in v}) >= 2]
sig_multi.sort(key=lambda kv: (-len({x[0] for x in kv[1]}), -len(kv[1]), kv[0]))
sig_out.append(f"Total cross-subsystem signature clusters: {len(sig_multi)}")
sig_out.append("")
for k, v in sig_multi[:200]:
    pkgs = sorted({x[0] for x in v})
    sig_out.append(f"### [{len(v)} defs, {len(pkgs)} subsystems] {k}")
    for _, _, s, ln, nm in v[:16]:
        sig_out.append(f"  - {s}:{ln}  `{nm}`")
    if len(v) > 16: sig_out.append(f"  - ... (+{len(v)-16} more)")
    sig_out.append("")
(out_dir / "cross_slice_signature_clusters.txt").write_text("\n".join(sig_out) + "\n")

W = 6
exact_win = collections.defaultdict(list)
mask_win = collections.defaultdict(list)

def mask_line(l: str) -> str:
    l = re.sub(r'"(?:\\.|[^"\\])*"', 'STR', l)
    l = re.sub(r'\b\d+\b', 'NUM', l)
    return l

for p in files:
    s = p.as_posix()
    sub = subpkg_of(s)
    raw = strip_comments(p.read_text(encoding="utf-8", errors="ignore"))
    code_lines = []
    for i, ln in enumerate(raw.splitlines(), 1):
        st = ln.strip()
        if not st or st.startswith(("import ", "public import ", "open ", "namespace ", "end ", "module", "section", "@[expose]")):
            continue
        code_lines.append((i, st))
    seen_e = set()
    for idx in range(len(code_lines) - W + 1):
        chunk = code_lines[idx:idx+W]
        joined = "\n".join(x[1] for x in chunk)
        if len(joined) < 120: continue
        h = hashlib.blake2b(joined.encode(), digest_size=10).hexdigest()
        if h not in seen_e:
            seen_e.add(h)
            exact_win[h].append((sub, s, chunk[0][0], chunk[0][1][:100]))
        mjoined = "\n".join(mask_line(x[1]) for x in chunk)
        mh = hashlib.blake2b(mjoined.encode(), digest_size=10).hexdigest()
        mask_win[mh].append((sub, s, chunk[0][0], chunk[0][1][:100]))

e_clones = []
for h, occ in exact_win.items():
    subs = {x[0] for x in occ}
    if len(subs) >= 2:
        e_clones.append((len(occ), len(subs), occ))
e_clones.sort(key=lambda x: (-(x[0]-1), -x[1]))

m_clones = []
for h, occ in mask_win.items():
    uniq = list({(x[1], x[2]): x for x in occ}.values())
    subs = {x[0] for x in uniq}
    if len(subs) >= 3 or (len(subs) == 2 and len(uniq) >= 3):
        m_clones.append((len(uniq), len(subs), uniq))
m_clones.sort(key=lambda x: (-(x[0]-1), -x[1]))

def is_law(s: str) -> bool:
    return ("laws/" in s or "-laws/" in s or "Laws/" in s or "/proof/" in s)

clone_out = [
    "# Cross-Package 6-Line Normalized Code & Proof Clones",
    f"# Exact normalized 6-line windows in >= 2 subpackages: {len(e_clones)}",
    f"# String/number-masked 6-line windows in >= 3 subpackages (or >= 3 occ in 2 subpkgs): {len(m_clones)}",
    "",
    "## Top Exact Implementation/Service Clones (non-law)",
]
cnt = 0
for n_occ, n_sub, occ in e_clones:
    if any(not is_law(x[1]) for x in occ):
        clone_out.append(f"- [{n_occ}x across {n_sub} subpkgs] first line: `{occ[0][3]}`")
        for _, s, ln, _ in occ[:10]:
            clone_out.append(f"    {s}:{ln}")
        if len(occ) > 10: clone_out.append(f"    ... (+{len(occ)-10} more)")
        cnt += 1
        if cnt >= 100: break

clone_out += ["", "## Top Exact Law/Proof Clones (all in laws or cross impl/law)"]
cnt = 0
for n_occ, n_sub, occ in e_clones:
    if all(is_law(x[1]) for x in occ):
        clone_out.append(f"- [{n_occ}x across {n_sub} subpkgs] first line: `{occ[0][3]}`")
        for _, s, ln, _ in occ[:10]:
            clone_out.append(f"    {s}:{ln}")
        if len(occ) > 10: clone_out.append(f"    ... (+{len(occ)-10} more)")
        cnt += 1
        if cnt >= 80: break

clone_out += ["", "## Top String/Number-Masked Cross-Subpackage Templates"]
for n_occ, n_sub, occ in m_clones[:100]:
    clone_out.append(f"- [{n_occ}x across {n_sub} subpkgs] sample: `{occ[0][3]}`")
    for _, s, ln, _ in occ[:10]:
        clone_out.append(f"    {s}:{ln}")
    if len(occ) > 10: clone_out.append(f"    ... (+{len(occ)-10} more)")
(out_dir / "cross_slice_code_clones.txt").write_text("\n".join(clone_out) + "\n")

idioms = [
    ("ToJson/FromJson_inst", re.compile(r'\binstance\b[^\n]*(?:ToJson|FromJson)\b')),
    ("SchemaObj", re.compile(r'\bSchemaObj\b')),
    ("SQL_DDL", re.compile(r'\bCREATE\s+(?:TABLE|OR\s+REPLACE\s+FUNCTION|SCHEMA|INDEX)\b', re.I)),
    ("pg_advisory_lock", re.compile(r'\bpg_advisory_xact_lock\b')),
    ("Proto_Wire", re.compile(r'\b(?:Proto\.Wire|ProtoSchema|MessageIso)\b')),
    ("parseArgs_loop", re.compile(r'\bdef\s+(?:parseArgs|parseFlags|parseCli)\b')),
    ("unless_throw", re.compile(r'\bunless\b[^\n]*\bthrow\b')),
    ("if_throw", re.compile(r'\bif\b[^\n]*\bthrow\b')),
    ("vcgen", re.compile(r'\bvcgen\b')),
    ("IO_mkRef", re.compile(r'\bIO\.mkRef\b')),
    ("Std_Mutex", re.compile(r'\bStd\.Mutex\b')),
    ("String_contains_err", re.compile(r'\.contains\s+"')),
]
mat = collections.defaultdict(lambda: collections.Counter())
loc_by_pkg = collections.Counter()
for p in files:
    s = p.as_posix()
    pkg = "services" if s.startswith("services/") else pkg_of(s)
    txt = p.read_text(encoding="utf-8", errors="ignore")
    loc_by_pkg[pkg] += len(txt.splitlines())
    for k, rx in idioms:
        mat[pkg][k] += len(rx.findall(txt))

cols = [k for k, _ in idioms]
hdr = f"{'Subsystem':32s} {'LOC':>6s} " + " ".join(f"{c[:9]:>9s}" for c in cols)
m_lines = ["# Whole-Repo Idiom & Anti-Pattern Matrix (packages/ + services/)", "", hdr, "-" * len(hdr)]
totals = collections.Counter()
for pkg, loc in sorted(loc_by_pkg.items(), key=lambda x: -x[1]):
    row = f"{pkg:32s} {loc:6d} " + " ".join(f"{mat[pkg][c]:9d}" for c in cols)
    m_lines.append(row)
    totals["LOC"] += loc
    for c in cols: totals[c] += mat[pkg][c]
m_lines.append("-" * len(hdr))
m_lines.append(f"{'TOTAL':32s} {totals['LOC']:6d} " + " ".join(f"{totals[c]:9d}" for c in cols))
(out_dir / "cross_slice_idiom_matrix.txt").write_text("\n".join(m_lines) + "\n")

summary = [
    "# Whole-Repo Cross-Slice Structural & Signature Census Summary",
    "",
    f"- Scanned: `{len(files)}` `.lean` files (`{totals['LOC']:,}` LOC) across `packages/` and `services/`.",
    f"- Cross-subsystem `structure` clusters (≥2 top-level subsystems, identical field-type multiset): **`{len(sc_multi)}`** → [cross_slice_type_clusters.txt](cross_slice_type_clusters.txt)",
    f"- Cross-subsystem `inductive` clusters (≥2 top-level subsystems, identical ctor-shape multiset): **`{len(ic_multi)}`** → [cross_slice_type_clusters.txt](cross_slice_type_clusters.txt)",
    f"- Cross-subsystem multi-arg `def`/`abbrev` signature clusters: **`{len(sig_multi)}`** → [cross_slice_signature_clusters.txt](cross_slice_signature_clusters.txt)",
    f"- Exact normalized 6-line clones across ≥2 subpackages: **`{len(e_clones)}`** → [cross_slice_code_clones.txt](cross_slice_code_clones.txt)",
    f"- String/number-masked 6-line templates (≥3 subpkgs or ≥3× in 2): **`{len(m_clones)}`** → [cross_slice_code_clones.txt](cross_slice_code_clones.txt)",
    "",
    "## Headline Whole-Repo Idiom Counts",
]
for c in cols:
    summary.append(f"- `{c}`: **{totals[c]:,}**")
summary += ["", "Full matrix: [cross_slice_idiom_matrix.txt](cross_slice_idiom_matrix.txt)"]
(out_dir / "cross_slice_census_summary.md").write_text("\n".join(summary) + "\n")
print("\n".join(summary))
