module

/-! Lexical checks for store paths reported by Nix. -/

namespace Hydra.Store.Nix

/-- Lowercase Nix base32 alphabet used in 32-character store path hashes. -/
@[expose] public def isBase32Char (c : Char) : Bool :=
  "0123456789abcdfghijklmnpqrsvwxyz".contains c

/-- Characters permitted in Nix store path basenames. -/
@[expose] public def isNameChar (c : Char) : Bool :=
  c.isAlphanum || "+-._?=".contains c

/-- Check the `<32-base32>-<nonempty>` prefix of a Nix store basename. -/
@[expose] public def validHashPrefix (name : String) : Bool :=
  name.length > 33 && name.toList[32]? == some '-' &&
    (name.toList.take 32).all isBase32Char

/-- Check a Nix store basename's hash prefix and allowed characters. -/
@[expose] public def validBasename (name : String) : Bool :=
  validHashPrefix name && name.toList.all isNameChar

/-- Check that `path` is an immediate child of `dir` with a valid Nix store basename. -/
@[expose] public def validPath (dir : System.FilePath) (path : String) : Bool :=
  ((System.FilePath.mk path).fileName).any fun name =>
    validBasename name && (dir / name).toString == path

/-- Recognize an immediate store child with a Nix hash and name. This
does not establish existence, provenance or the contents of the path. -/
public def pathName? (dir : System.FilePath) (path : String) : Option String := do
  let name ← (System.FilePath.mk path).fileName
  guard (dir.isAbsolute && (dir / name).toString == path && name.utf8ByteSize ≤ 255 &&
    validBasename name)
  return name

end Hydra.Store.Nix
