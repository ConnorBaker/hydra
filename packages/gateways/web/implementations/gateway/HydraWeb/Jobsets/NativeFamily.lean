module

public import HydraWeb.Jobsets.NativeAdmission
public import HydraWebLocal.Jobsets.Inventory
import HydraFoundation.Distinct

/-! Current availability for multiple outputs of one native job. -/

public section

namespace Hydra.Web.Jobsets.NativeFamily

open Hydra.Controller Hydra.Jobset
open Hydra.Controller.RealizationHandoff (SelectedIntent)

/-- Retain the original registration and its winning observation through the family read. -/
structure Row where
  /-- The exact report registration. -/
  intent : SelectedIntent
  /-- The dispatch key selected from that inventory. -/
  key : Completion.Key
  /-- The scalar response before the joint check. -/
  build : Build
  /-- The checked winning reference when retention was confirmed. -/
  member : Option NativePublication.Member

private def aligned (first row : Row) : Bool := Id.run do
  let some member := row.member | return false
  let result := member.result.receipt.result
  return row.intent.origin.attempt == first.intent.origin.attempt &&
    row.intent.ordinal == first.intent.ordinal && row.intent.evidence == first.intent.evidence &&
    row.intent.origin.name == row.build.selection.name &&
    row.intent.origin.selection == row.build.selection.output &&
    row.key == member.result.handle.key &&
    row.build.derivationPath == first.build.derivationPath &&
    row.build.derivationPath == result.derivationPath &&
    row.build.selection.output == result.outputName &&
    row.build.status == .succeeded && row.build.outputPath == some result.path &&
    row.build.publication.any (fun info => info.retained && info.destination == member.destination.name)

/-- Absence or a failed receiving operation withholds the whole family.
Use registration order only to pair each handle with its own artifact. -/
def observe (destination : NativePublication.Destination) (requested : Array Selection)
    (rows : Array Row) : IO Bool := do
  let some first := rows[0]? | return false
  unless exactSelections requested (rows.map (·.build)) &&
      requested.allDistinctBy (·.output) &&
      rows.allDistinctBy (fun row => (row.key.request, row.key.generation)) &&
      rows.all (aligned first) do return false
  let live ← (destination.observeFamily (rows.filterMap (·.member))).toBaseIO
  return live.toOption.join.isSome

private def groups (name : α → List String) (xs : Array α) :
    Std.HashMap (List String) (Array α) :=
  xs.foldl (fun m x => m.insert (name x) (m.getD (name x) #[] |>.push x)) {}

/-- Group by the segmented names from the durable request. A missing
registration cannot turn a multiple-output request into a singleton. -/
def unavailable (destination : Option NativePublication.Destination)
    (requested : Array Selection) (rows : Array Row) : IO (Std.HashSet (List String)) := do
  let some destination := destination | return {}
  let inventory := groups (·.build.selection.name) rows
  (groups (·.name) requested).toList.foldlM (fun withheld (name, selections) => do
    if selections.size ≤ 1 then return withheld
    if ← observe destination selections (inventory.getD name #[]) then return withheld
    return withheld.insert name) {}

/-- Preserve the worker outcome and any earlier explanation of an
unavailable path. A failed joint read can only remove publication. -/
def display (withheld : Std.HashSet (List String)) (build : Build) : Build :=
  match build.publication with
  | some info =>
    if info.retained && withheld.contains build.selection.name then
      { build with outputPath := none, publication := some { info with
          retained := false, message := some "selected outputs unavailable together" } }
    else build
  | none => build

end Hydra.Web.Jobsets.NativeFamily
