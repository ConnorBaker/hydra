# Whole-Repo Cross-Slice Structural & Signature Census Summary

- Scanned: `1051` `.lean` files (`216,530` LOC) across `packages/` and `services/`.
- Cross-subsystem `structure` clusters (≥2 top-level subsystems, identical field-type multiset): **`22`** → [cross_slice_type_clusters.txt](cross_slice_type_clusters.txt)
- Cross-subsystem `inductive` clusters (≥2 top-level subsystems, identical ctor-shape multiset): **`7`** → [cross_slice_type_clusters.txt](cross_slice_type_clusters.txt)
- Cross-subsystem multi-arg `def`/`abbrev` signature clusters: **`38`** → [cross_slice_signature_clusters.txt](cross_slice_signature_clusters.txt)
- Exact normalized 6-line clones across ≥2 subpackages: **`86`** → [cross_slice_code_clones.txt](cross_slice_code_clones.txt)
- String/number-masked 6-line templates (≥3 subpkgs or ≥3× in 2): **`4`** → [cross_slice_code_clones.txt](cross_slice_code_clones.txt)

## Headline Whole-Repo Idiom Counts
- `ToJson/FromJson_inst`: **193**
- `SchemaObj`: **141**
- `SQL_DDL`: **196**
- `pg_advisory_lock`: **25**
- `Proto_Wire`: **426**
- `parseArgs_loop`: **18**
- `unless_throw`: **608**
- `if_throw`: **234**
- `vcgen`: **1,024**
- `IO_mkRef`: **80**
- `Std_Mutex`: **113**
- `String_contains_err`: **128**

Full matrix: [cross_slice_idiom_matrix.txt](cross_slice_idiom_matrix.txt)
