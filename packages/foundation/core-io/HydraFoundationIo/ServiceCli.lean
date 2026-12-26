module

public import Cli
public import HydraFoundation.Config.Derive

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

/-- Return `true` if any `/`- or `\`-delimited path component equals `..`. -/
def hasParentComponent (s : String) : Bool :=
  let rec go (cur : List Char) : List Char → Bool
    | [] => cur == ['.', '.']
    | '/' :: rest | '\\' :: rest => cur == ['.', '.'] || go [] rest
    | c :: rest => go (c :: cur) rest
  go [] s.toList

/-- Absolute, traversal-free (`..`-free), control-character-free filesystem path parsed from CLI input. -/
structure SafeAbsPath where
  /-- Underlying `System.FilePath`. -/
  path : System.FilePath
  /-- Proof that the path is absolute (starts with `/`), has no `..` component, and contains no ASCII control character. -/
  safe :
    (path.toString.toList.head? == some '/') = true ∧
    !hasParentComponent path.toString = true ∧
    !(path.toString.toList.any fun c => c.toNat < 0x20 || c.toNat == 0x7f) = true
  deriving DecidableEq, Repr

instance : Inhabited SafeAbsPath :=
  ⟨⟨⟨"/"⟩, by decide⟩⟩

instance : ToString SafeAbsPath where
  toString p := p.path.toString

instance : ParseableType SafeAbsPath where
  name := "AbsPath"
  parse? s :=
    let fp : System.FilePath := ⟨s⟩
    if h :
        (fp.toString.toList.head? == some '/') = true ∧
        !hasParentComponent fp.toString = true ∧
        !(fp.toString.toList.any fun c => c.toNat < 0x20 || c.toNat == 0x7f) = true then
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

/-- Validated `HOST:PORT` endpoint splitting on the last `:`. -/
structure EndpointAddr where
  /-- Non-empty host name or unbracketed IPv6 literal without whitespace or control characters. -/
  host : String
  /-- Validated strictly positive TCP port (`1..65535`). -/
  port : NonZeroPort
  /-- Proof that host is non-empty and free of whitespace or ASCII control characters. -/
  hostValid :
    !host.isEmpty = true ∧
    !(host.toList.any fun c => c.isWhitespace || c.toNat < 0x20 || c.toNat == 0x7f) = true
  deriving DecidableEq, Repr

instance : Inhabited EndpointAddr :=
  ⟨⟨"127.0.0.1", ⟨1, by decide⟩, by decide⟩⟩

instance : ToString EndpointAddr where
  toString e :=
    if e.host.contains ':' then s!"[{e.host}]:{e.port}" else s!"{e.host}:{e.port}"

instance : ParseableType EndpointAddr where
  name := "Host:Port"
  parse? s :=
    match Hydra.Config.parseHostPort s with
    | .ok (host, port) =>
      if h : 0 < port ∧
          !host.isEmpty = true ∧
          !(host.toList.any fun (c : Char) => c.isWhitespace || c.toNat < 0x20 || c.toNat == 0x7f) = true then
        some ⟨host, ⟨port, h.1⟩, ⟨h.2.1, h.2.2⟩⟩
      else none
    | .error _ => none

/-- Scan `args` respecting `--` end-of-flags and skipping `--flag <val>` pairs
for flags in `valueFlags`, count positional arguments, and extract the first
`toolCount` positional arguments ONLY when `posCount == toolCount + expectedPosArgs`.
Extracted tool paths are removed from `rest` while all flags and remaining
positional arguments stay intact in order. -/
def extractLeadingTools (toolCount expectedPosArgs : Nat) (valueFlags : Array String := #[])
    (args : List String) : Array String × List String :=
  if toolCount == 0 then
    (#[], args)
  else
    let rec annotate (afterDashDash : Bool) : List String → List (Bool × String)
      | [] => []
      | tok :: rest =>
        if afterDashDash then
          (true, tok) :: annotate true rest
        else if tok == "--" then
          (false, tok) :: annotate true rest
        else if valueFlags.contains tok then
          match rest with
          | val :: more => (false, tok) :: (false, val) :: annotate false more
          | [] => [(false, tok)]
        else if tok.startsWith "-" then
          (false, tok) :: annotate false rest
        else
          (true, tok) :: annotate false rest
    let tagged := annotate false args
    let posCount := tagged.foldl (init := 0) fun acc (isPos, _) =>
      if isPos then acc + 1 else acc
    let hasInfoFlag := tagged.any fun (isPos, tok) =>
      !isPos && (tok == "--help" || tok == "-h" || tok == "--version")
    if posCount != toolCount + expectedPosArgs && !(posCount == toolCount && hasInfoFlag) then
      (#[], args)
    else
      let rec split (remaining : Nat) (tools : Array String) (rest : List String) :
          List (Bool × String) → Array String × List String
        | [] => (tools, rest.reverse)
        | (isPos, tok) :: more =>
          if isPos && remaining > 0 then
            split (remaining - 1) (tools.push tok) rest more
          else
            split remaining tools (tok :: rest) more
      split toolCount (Array.mkEmpty toolCount) [] tagged

/-- Validate and run a `Cli.Cmd`, always running `cleanup` (e.g., pool teardown) afterwards. -/
def runWithCleanup (cleanup : IO Unit) (cmd : Cmd) (args : List String) : IO UInt32 := do
  try
    cmd.validate args
  finally
    cleanup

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
#guard toString ({ host := "::1", port := ⟨8080, by decide⟩, hostValid := by decide } : EndpointAddr) == "[::1]:8080"
#guard toString ({ host := "127.0.0.1", port := ⟨8080, by decide⟩, hostValid := by decide } : EndpointAddr) == "127.0.0.1:8080"

end Hydra.ServiceCli
