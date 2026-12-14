module

namespace Hydra.Usage.CgroupV2

/-- Read one named, unsigned field of a cgroup v2 statistics file. -/
public def counter (key : String) (contents : String) : Except String Nat := do
  let fields := (contents.splitOn "\n").map (·.splitToList Char.isWhitespace)
    |>.map (·.filter (!·.isEmpty))
  let matching := fields.filter fun fields => fields.head? == some key
  let [[_, value]] := matching | throw s!"expected one numeric {key} entry"
  let some value := value.toNat? | throw s!"invalid numeric {key} entry"
  pure value

/-- Preserve read and decode failures separately from numeric observations. -/
public def readCounter (file : System.FilePath) (parse : String → Except String Nat) :
    IO (Except String Nat) := do
  try return parse (← IO.FS.readFile file)
  catch error => return .error s!"{file}: {error}"

end Hydra.Usage.CgroupV2
