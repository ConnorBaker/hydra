module

public import HydraNixReportApi.Partition

namespace Hydra.Evaluator.IetsInventoryProfile

/-- The producer reads exactly the partition checked at admission. -/
public abbrev Mode := Partition

/-- Select the collector for a configured profile before launch. -/
public def ofDescriptor (descriptor : Option Lean.Json) : Except String (Option Mode) :=
  partitionOfDescriptor descriptor

/-- Select the same collector from the retained profile bytes. -/
public def ofBinding (binding : String) : Except String (Option Mode) :=
  partitionOfBinding binding

end Hydra.Evaluator.IetsInventoryProfile
