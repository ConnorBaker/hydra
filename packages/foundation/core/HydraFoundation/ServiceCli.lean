module

public import Cli

/-! Declarative `lean4-cli` (`Cli.Cmd`) building blocks and reusable
`ParseableType` instances for Hydra service entry points.

Note: `lean4-cli` rejects duplicate `--flag` occurrences (`duplicateFlag`).
For multi-value flags, use `Array α` (comma-separated) or positional varargs.
The legacy `HydraFoundation.Cli` module remains intact until Wave 2 migrates
existing services. -/

@[expose] public section

namespace Hydra.ServiceCli

open Cli

/-- Canonical decimal parser helper rejecting empty strings and leading zeros. -/
def parseCanonicalNat? (s : String) : Option Nat := do
  guard (!s.isEmpty && (s == "0" || !s.startsWith "0"))
  s.toNat?

/-- TCP port refined to `1..65535`. -/
structure NonZeroPort where
  /-- Raw 16-bit port number. -/
  val : UInt16
  /-- Proof that the port is strictly positive. -/
  pos : 0 < val
  deriving DecidableEq, Repr

instance : Inhabited NonZeroPort := ⟨⟨1, by decide⟩⟩

instance : ToString NonZeroPort where
  toString p := toString p.val

instance : ParseableType NonZeroPort where
  name := "Port(1..65535)"
  parse? s := do
    let n ← parseCanonicalNat? s
    if 0 < n && n < UInt16.size then
      let p : UInt16 := UInt16.ofNat n
      if hp : 0 < p then some ⟨p, hp⟩ else none
    else none

/-- Strictly positive natural number (`1, 2, ...`). -/
structure PositiveNat where
  /-- Raw natural number. -/
  val : Nat
  /-- Proof of positivity. -/
  pos : 0 < val
  deriving DecidableEq, Repr

instance : Inhabited PositiveNat := ⟨⟨1, by decide⟩⟩

instance : ToString PositiveNat where
  toString n := toString n.val

instance : ParseableType PositiveNat where
  name := "PosNat"
  parse? s := do
    let n ← parseCanonicalNat? s
    if h : 0 < n then some ⟨n, h⟩ else none

/-- Absolute, traversal-free (`..`-free), control-character-free filesystem path parsed from CLI input. -/
structure SafeAbsPath where
  /-- Underlying `System.FilePath`. -/
  path : System.FilePath
  /-- Proof that the path is absolute, has no `..` component, and contains no ASCII control character. -/
  safe :
    path.isAbsolute = true ∧
    !(path.components.contains "..") = true ∧
    !(path.toString.any fun c => c.toNat < 0x20 || c.toNat == 0x7f) = true
  deriving DecidableEq, Repr

instance : ToString SafeAbsPath where
  toString p := p.path.toString

instance : ParseableType SafeAbsPath where
  name := "AbsPath"
  parse? s :=
    let fp : System.FilePath := ⟨s⟩
    if h :
        fp.isAbsolute = true ∧
        !(fp.components.contains "..") = true ∧
        !(fp.toString.any fun c => c.toNat < 0x20 || c.toNat == 0x7f) = true then
      some ⟨fp, h⟩
    else none

instance : ParseableType UInt16 where
  name := "UInt16"
  parse? s := do
    let n ← parseCanonicalNat? s
    guard (n < UInt16.size)
    return UInt16.ofNat n

instance : ParseableType UInt32 where
  name := "UInt32"
  parse? s := do
    let n ← parseCanonicalNat? s
    guard (n < UInt32.size)
    return UInt32.ofNat n

instance : ParseableType UInt64 where
  name := "UInt64"
  parse? s := do
    let n ← parseCanonicalNat? s
    guard (n < UInt64.size)
    return UInt64.ofNat n

instance : ParseableType System.FilePath where
  name := "Path"
  parse? s :=
    if s.isEmpty || s.contains '\x00' then none else some ⟨s⟩

/-- Construct a standard Hydra service `serve` command with `--port`, `--read-only`,
and a positional `config` argument. -/
def mkServeCmd (runServe : Parsed → IO UInt32) (defaultPort : String := "8080") : Cmd := `[Cli|
  serve VIA runServe;
  "Start the Hydra service listener."

  FLAGS:
    p, port : NonZeroPort; "TCP port in 1..65535."
    "read-only"; "Run in read-only mode."

  ARGS:
    config : System.FilePath; "Path to strict JSON config."

  EXTENSIONS:
    defaultValues! #[("port", defaultPort)]
]

/-- Build a root CLI command wrapping `subcommands` with version metadata. -/
def mkRootCmd (name version description : String) (subcommands : Array Cmd) : Cmd :=
  let base := `[Cli|
    "hydra-service" NOOP; ["0.1.0"]
    "Declarative Hydra service CLI."
  ]
  .init { base.meta with name, version? := some version, description }
    base.run subcommands base.extension?

-- Compile-time checks for `ParseableType` instances (zero stdout noise, zero axioms).
#guard (ParseableType.parse? (τ := NonZeroPort) "0").isNone
#guard (ParseableType.parse? (τ := NonZeroPort) "08080").isNone
#guard (ParseableType.parse? (τ := NonZeroPort) "65536").isNone
#guard (ParseableType.parse? (τ := NonZeroPort) "8080").map NonZeroPort.val == some 8080
#guard ParseableType.parse? (τ := UInt16) "65535" == some 65535
#guard (ParseableType.parse? (τ := UInt16) "65536").isNone
#guard (ParseableType.parse? (τ := SafeAbsPath) "relative/path").isNone
#guard (ParseableType.parse? (τ := SafeAbsPath) "/etc/../etc/shadow").isNone
#guard (ParseableType.parse? (τ := SafeAbsPath) "/etc/hydra/cfg.json\n").isNone
#guard (ParseableType.parse? (τ := SafeAbsPath) "/etc/hydra/cfg.json").map (·.path.toString) ==
    some "/etc/hydra/cfg.json"

end Hydra.ServiceCli
