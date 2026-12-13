module

/-! Lexical checks for store paths reported by Nix. -/

namespace Hydra.Store.Nix

/-- Recognize an immediate store child with a Nix hash and name. This
does not establish existence, provenance or the contents of the path. -/
public def pathName? (dir : System.FilePath) (path : String) : Option String := do
  let name ← (System.FilePath.mk path).fileName
  guard (dir.isAbsolute && (dir / name).toString == path && name.utf8ByteSize ≤ 255)
  let hash := (name.take 32).toString
  guard (hash.length == 32 && hash.toList.all ("0123456789abcdfghijklmnpqrsvwxyz".contains ·))
  guard ((name.drop 32).startsWith "-" && name.length > 33 &&
    name.toList.all (fun c => c.isAlphanum || "+-._?=".contains c))
  return name

end Hydra.Store.Nix
