import Batteries.Tactic.OpenPrivate
import HydraFoundation.Distinct
import HydraRegistrySQLite.JobsetRunRegistry
import HydraRegistryLaws.Execution.ReleaseValidator
import HydraRegistryLaws.StandingEvaluation.Release
import HydraEvaluation.IetsJournal.Reader
import HydraEvaluationSQLite.Journal
import HydraTestSupport.Assertions

open Hydra.Release.Validator
open Hydra.TestSupport (check)

namespace ReleaseCheck

def x : Path := ["a.b"]
def y : Path := ["a", "b"]
def first : Attempt := ("producer", 12, 0)
def retry : Attempt := ("producer", 12, 1)
def later : Attempt := ("producer", 13, 0)
def src : Source := ("pin", "inputs", "origin")
def nextSrc : Source := ("pin2", "inputs2", "origin")

def expected : Manifest :=
  ⟨[(x, "dev"), (y, "out")], [(first, src, 4), (retry, src, 4), (later, nextSrc, 5)],
    "registry", ("receiver", 7)⟩

def lib : Job := ⟨4, "one.drv", "dev", "library"⟩
def app : Job := ⟨8, "two.drv", "out", "application"⟩
def scan (a : Attempt) : Scan :=
  ⟨a, if a = later then nextSrc else src, [(y, .ok app), (x, .ok lib)], [x, y], true⟩

def registration (a : Attempt) (s : Source) (n : Path) (j : Job) (k : UInt64) :
    Origin × Binding := (⟨a, n, j.output⟩, j.ordinal, (s, j), ⟨k, 0⟩)

def rows : List (Origin × Binding) :=
  [registration first src x lib 1, registration first src y app 2,
   registration retry src x lib 3, registration retry src y app 4,
   registration later nextSrc x lib 5, registration later nextSrc y app 6]

def receipt (j : Job) (k : UInt64) : Receipt := ⟨⟨k, 0⟩, j, j.artifact⟩

def leftBatch : Batch := ⟨"registry", [receipt lib 1, receipt lib 3, receipt lib 5]⟩
def rightBatch : Batch := ⟨"registry", [receipt app 2, receipt app 4]⟩
def observed : Observations :=
  ⟨scan, some ∘ scan, ⟨"registry", 7, rows⟩,
    [leftBatch, rightBatch],
    ⟨("receiver", 7), [("library", ["runtime"]), ("application", []), ("runtime", [])]⟩⟩

def withRight (b : Batch) (o : Observations := observed) : Observations :=
  { o with batches := [leftBatch, b] }

#guard (validate expected observed).map (fun (a, rs) => (a, rs.map fun (n, r) => (n, r.key.request))) ==
  [(first, [(x, 1), (y, 2)]), (retry, [(x, 3), (y, 4)])]
#guard current expected (withRight ⟨"registry", receipt app 6 :: rightBatch.successes⟩)
  == [later]

def single : Manifest := { expected with candidates := [(first, src, 4)] }

#guard current single observed == [first]
#guard (current single (withRight { rightBatch with scope := "other" })).isEmpty
#guard (current single { observed with registry.scope := "other" }).isEmpty
#guard (current single (withRight ⟨"registry", [receipt app 4]⟩)).isEmpty
#guard (current single (withRight ⟨"registry", [{ receipt app 2 with key := ⟨2, 1⟩ }]⟩)).isEmpty
#guard (current single (withRight ⟨"registry", [{ receipt app 2 with artifact := "runtime" }]⟩)).isEmpty
#guard (current single { observed with registry.next := 6 }).isEmpty
#guard (current single { observed with registry.rows := registration retry src y app 2 :: rows.take 2 }).isEmpty
#guard (current single { observed with history := fun _ => none }).isEmpty
#guard (current { single with candidates := [(first, nextSrc, 4)] } observed).isEmpty
#guard (current { single with selection := [(x, "out"), (y, "out")] } observed).isEmpty
#guard (current { single with selection := [(x, "dev"), (x, "dev")] } observed).isEmpty
#guard (current single { observed with destination.cut := ("receiver", 6) }).isEmpty
#guard (current single { observed with destination.objects := observed.destination.objects.take 2 }).isEmpty

-- Zero, one, and three receipt batches.
def noBatches : Observations := { observed with batches := [] }
def oneBatch : Observations :=
  { observed with batches := [⟨"registry", leftBatch.successes ++ rightBatch.successes⟩] }
def threeBatches : Observations :=
  { observed with batches := [
      ⟨"registry", [receipt lib 1, receipt app 2]⟩,
      ⟨"registry", [receipt lib 3, receipt lib 5]⟩,
      ⟨"registry", [receipt app 4]⟩] }

#guard (validate expected noBatches).isEmpty
#guard (current single noBatches).isEmpty
#guard (validate expected oneBatch).map (fun (a, rs) => (a, rs.map fun (n, r) => (n, r.key.request))) ==
  [(first, [(x, 1), (y, 2)]), (retry, [(x, 3), (y, 4)])]
#guard (validate expected threeBatches).map (fun (a, rs) => (a, rs.map fun (n, r) => (n, r.key.request))) ==
  [(first, [(x, 1), (y, 2)]), (retry, [(x, 3), (y, 4)])]
#guard current single threeBatches == [first]
#guard (current single { threeBatches with
  batches := threeBatches.batches.take 2 ++ [⟨"other", [receipt app 4]⟩] }).isEmpty

def rescan (s : Scan) : Observations := { observed with scan := fun _ => s, history := fun _ => some s }

#guard (current single (rescan (scan retry))).isEmpty
#guard (current single (rescan { scan first with coverage := [x] })).isEmpty
#guard (current single (rescan { scan first with succeeded := false })).isEmpty
#guard (current single (rescan { scan first with reports := [(x, .ok lib), (y, .error ())] })).isEmpty
#guard (current single (withRight ⟨"registry", []⟩ (rescan { scan first with reports := [(x, .ok lib)] }))).isEmpty

-- Even internally consistent bindings cannot reuse a report ordinal.
def duplicate : Job := { app with ordinal := lib.ordinal }
#guard (current single { rescan { scan first with reports := [(x, .ok lib), (y, .ok duplicate)] } with
  registry.rows := [registration first src x lib 1, registration first src y duplicate 2]
  batches := [leftBatch, ⟨"registry", [receipt duplicate 2]⟩] }).isEmpty

-- Each singleton publishes at its own cut. Neither cut supports both jobs.
def before : Observations := { observed with
  destination.objects := [("library", ["runtime"]), ("runtime", [])] }
def after : Observations := { observed with destination := ⟨("receiver", 8), [("application", [])]⟩ }
def newer : Manifest := { single with destination := ("receiver", 8) }

def isolate (o : Observations) (n : Path) (j : Job) : Observations :=
  { rescan { scan first with reports := [(n, .ok j)] } with destination := o.destination }

#guard current { single with selection := [(x, "dev")] } (isolate before x lib) == [first]
#guard current { newer with selection := [(y, "out")] } (isolate after y app) == [first]
#guard (current single before).isEmpty
#guard (current newer after).isEmpty

-- Each later receipt qualifies alone. The joint rule permits only the two
-- earlier pairs, so filtering the output of the unconstrained ranking fails.
def fullRight : Batch := ⟨"registry", receipt app 6 :: rightBatch.successes⟩
def full : Observations :=
  { observed with batches := [leftBatch, fullRight] }

def approved : Joint.Check := fun _ receipts =>
  match receipts with
  | [(n, a), (m, b)] => n == x && m == y &&
      [(1, 2), (3, 4)].contains (a.key.request, b.key.request)
  | _ => false

#guard ((validate expected full).filter fun (a, rs) => approved a rs).isEmpty
#guard (Joint.validate expected full approved).map (fun (a, rs) => (a, rs.map (·.2.key.request))) ==
  [(first, [1, 2]), (retry, [3, 4])]
#guard (Joint.validate expected full (fun _ _ => true)).map Prod.fst == [later]
#guard (Joint.validate expected {full with batches := [fullRight, leftBatch]} approved).map Prod.fst
  == [first, retry]
#guard (Joint.validate expected {full with batches := [
  ⟨"registry", fullRight.successes ++ leftBatch.successes⟩]} approved).map Prod.fst == [first, retry]
#guard (Joint.validate expected {full with batches := [leftBatch, {fullRight with scope := "other"}]} approved).isEmpty
#guard (Joint.validate expected {full with batches := []} approved).isEmpty
#guard (Joint.validate {expected with selection := expected.selection.reverse} full approved).isEmpty
#guard (Joint.validate single before approved).isEmpty
#guard (Joint.validate newer after approved).isEmpty

open Hydra.Controller.StandingEvaluation

def outstanding (check : Joint.Check) :=
  (Release.snapshot expected full check ["inputs", "inputs2", "unseen"]).outstanding
    (fun key => everyRevision (fun _ => true) key)

#guard outstanding approved == ["inputs2", "unseen"]
#guard outstanding (fun _ _ => true) == ["unseen"]
#guard outstanding (fun _ _ => false) == ["inputs", "inputs2", "unseen"]

-- Coherent omissions cannot be detected without a separate authority.
def omitted : Observations :=
  { observed with destination.objects := [("library", []), ("application", [])] }
#guard closed omitted
#guard (Joint.validate single omitted approved).map Prod.fst == [first]

open Hydra.AddressedClosure

theorem missing_dependency :
    ¬ usable (fun name => if name = "library" then {"runtime"} else ∅)
      (fun address => if address ∈ ["library", "application"] then some address else none)
      {"library", "application"} {"library"} := by
  refine not_usable_of_unresolved_root_reference (root := "library") (address := "runtime")
    (by simp) ?_ rfl
  simp

def moved := { app with ordinal := 9 }
def renumbered : Observations :=
  { rescan { scan first with reports := [(x, .ok lib), (y, .ok moved)] } with
    registry.rows := [registration first src x lib 1, registration first src y moved 2]
    batches := [leftBatch, ⟨"registry", [receipt moved 2]⟩] }

#guard (Joint.validate single renumbered approved).map Prod.fst == [first]
#guard (Joint.validate single {renumbered with history := observed.history} approved).isEmpty

-- An independent projection keeps original journal positions even
-- though the scan returns app first. The last position has no direct job.
def cut : String × Nat := ("journal", 42)
def projection (a : Attempt) : Release.Seal :=
  ⟨cut, a, if a = later then nextSrc else src, 10,
    [none, none, none, none, some (x, "one.drv", "dev", "library"),
     none, none, none, some (y, "two.drv", "out", "application"), none]⟩

def original : Release.Read := fun a => if a ∈ [first, retry, later] then some (projection a) else none
-- Restrict the discovery scan before validating a one-output publication.
-- Keep its original offset and complete independent journal unchanged.
def oneOutput : Manifest := {expected with selection := [(x, "dev")]}
def restricted (a : Attempt) : Scan := {(scan a) with reports := [(x, .ok lib)]}
def oneView : Observations :=
  { full with
    scan := restricted
    history := some ∘ restricted
    destination.objects := [("library", ["runtime"]), ("runtime", [])]}
def origin := [("runtime", 17, ([] : List String)), ("library", 51, ["runtime"])]
def copy : Release.Copy Nat :=
  ⟨⟨("registry", ⟨1, 0⟩), first, (src, 4), (x, lib), ("receiver", 7)⟩, origin, origin.reverse⟩
def ranked (c : Release.Copy Nat) :=
  (Joint.validate oneOutput oneView
    (Release.confirmed oneView (Release.copied oneOutput oneView c) cut original)).map Prod.fst

#guard current oneOutput oneView == [later]
#guard ranked copy == [first]
#guard (ranked {copy with binding.attempt := retry}).isEmpty
#guard (ranked {copy with binding.registration := ("registry", ⟨5, 0⟩)}).isEmpty
#guard (ranked {copy with binding.candidate := (src, 5)}).isEmpty
#guard (ranked {copy with binding.destination := ("receiver", 8)}).isEmpty
#guard (ranked {copy with origin := [("runtime", 18, []), ("library", 51, ["runtime"])]}).isEmpty
#guard ranked {copy with binding := ⟨("registry", ⟨5, 0⟩), later, (nextSrc, 5), (x, lib),
  ("receiver", 7)⟩} == [later]

-- A provider hiding a reference on both sides defeats mere table comparison.
#guard Hydra.Controller.StandingEvaluation.matchesCopy 1 1 "library"
  [("library", 51, [])] [("library", 51, [])]

def rowsAtFirst := [(x, receipt lib 1), (y, receipt app 2)]
def atFirst (s : Release.Seal) := Release.citations observed cut (fun _ => some s) first rowsAtFirst

#guard atFirst (projection first) == some true
#guard (Release.citations observed cut (fun _ => none) first rowsAtFirst).isNone
#guard (atFirst (projection retry)).isNone
#guard (atFirst { projection first with source := ("pin", "inputs", "crossed") }).isNone
#guard (atFirst { projection first with cut := ("journal", 43) }).isNone
#guard (atFirst { projection first with cut := ("other", 42) }).isNone
#guard (atFirst { projection first with reports := (projection first).reports.take 9 }).isNone

-- An absent direct job in a complete projection can refute a citation.
-- A correct count alone cannot establish the content of a single row.
def replaceApp (entry : Option (Path × String × String × String)) :=
  { projection first with reports := (projection first).reports.set 8 entry }
#guard atFirst (replaceApp none) == some false
#guard atFirst (replaceApp (some (x, "two.drv", "out", "application"))) == some false
#guard atFirst (replaceApp (some (y, "crossed.drv", "out", "application"))) == some false
#guard atFirst (replaceApp (some (y, "two.drv", "dev", "application"))) == some false
#guard atFirst (replaceApp (some (y, "two.drv", "out", "crossed"))) == some false
#guard Release.citations renumbered cut original first
  [(x, receipt lib 1), (y, receipt moved 2)] == some false
#guard (Joint.validate single renumbered (Release.confirmed renumbered approved cut original)).isEmpty
#guard (Joint.validate expected full (Release.confirmed full approved cut original)).map Prod.fst ==
  [first, retry]

-- If the independent authority itself is rewritten, all checks can agree.
def rewritten : Release.Seal :=
  let stripped := replaceApp none
  let entry := some (y, "two.drv", "out", "application")
  { stripped with reports := stripped.reports.set 9 entry }
#guard (Joint.validate single renumbered
  (Release.confirmed renumbered approved cut (fun _ => some rewritten))).map Prod.fst == [first]

-- A first match on key alone can hide the right receipt later in a
-- different batch. No invalid earlier match may replace that receipt.
private def badReceipt : Receipt := {receipt lib 1 with artifact := "other"}
private def earlier := {full with batches := ⟨"registry", [badReceipt]⟩ :: full.batches}
#guard choose expected earlier first x == some (receipt lib 1)
#guard (choose expected {earlier with batches := earlier.batches.take 1} first x).isNone
#guard (choose expected {earlier with batches := []} first x).isNone

-- A missing seal for the preferred candidate keeps the exact later
-- request open and permits both earlier ties. Restoring that seal leaves
-- the earlier revision discharged even though it loses the ranking.
def pendingLater := Release.confirmed full (fun _ _ => true) cut
  (fun a => if a = later then none else original a)
def restored := Release.confirmed full (fun _ _ => true) cut original
#guard (Joint.validate expected full pendingLater).map Prod.fst == [first, retry]
#guard outstanding pendingLater == ["inputs2", "unseen"]
#guard (Joint.validate expected full restored).map Prod.fst == [later]
#guard outstanding restored == ["unseen"]

-- The independent policy admits all three candidates and both job paths.
-- Delivery order can change. The policy still sees its own manifest order.
def revision : String × Nat := ("policy", 17)
def assembly : Release.Assembly :=
  ⟨expected, cut, [⟨revision, leftBatch⟩, ⟨revision, fullRight⟩], full.destination⟩

def replay (input : Release.Assembly) (o : Observations := full)
    (check : Joint.Check := approved) (read : Release.Read := original) :=
  (Release.Assembly.validate expected o check cut read revision input).map
    (List.map fun (entry : Attempt × List (Path × Receipt)) =>
      (entry.1, entry.2.map fun (n, r) => (n, r.key.request)))

def reversed : Release.Assembly := { assembly with
  manifest.selection := expected.selection.reverse
  manifest.candidates := expected.candidates.reverse
  batches := [⟨revision, fullRight⟩, ⟨revision, leftBatch⟩]
  receiver.objects := full.destination.objects.reverse }

#guard replay reversed == some [(first, [(x, 1), (y, 2)]), (retry, [(x, 3), (y, 4)])]
#guard replay { reversed with batches := [
  ⟨revision, ⟨"registry", leftBatch.successes ++ fullRight.successes⟩⟩] } == replay assembly
#guard replay { assembly with batches := [
  ⟨revision, ⟨"registry", [receipt lib 1, receipt app 2]⟩⟩,
  ⟨revision, ⟨"registry", [receipt lib 3, receipt lib 5]⟩⟩,
  ⟨revision, ⟨"registry", [receipt app 4, receipt app 6]⟩⟩] } == replay assembly
#guard replay { assembly with batches := [] } noBatches == some []
#guard (replay { assembly with batches := [] }).isNone
#guard replay assembly full (fun _ _ => false) == some []
#guard replay assembly full (fun _ _ => true) == some [(later, [(x, 5), (y, 6)])]

-- Even a losing candidate must have an answer if it passed the ordinary
-- joint check. Skipped candidates need no citation. An adverse answer is
-- a known negative, not an unavailable assembly.
private def missingFirst : Release.Read := fun a => if a == first then none else original a
#guard (replay reversed full (fun _ _ => true) missingFirst).isNone
#guard replay reversed full (fun a _ => a != first) missingFirst == some [(later, [(x, 5), (y, 6)])]
#guard replay reversed full (fun _ _ => false) (fun _ => none) == some []
#guard replay {reversed with batches := reversed.batches ++ reversed.batches} == replay assembly

-- Pin segmented names and registrations. Despite the reversed manifest, batches
-- and scan, both rank-4 ties survive in policy order. These are finite observations,
-- not evidence that an external provider supplied the complete history or graph.
private def rowsAtRetry := [(["a.b"], receipt lib 3), (["a", "b"], receipt app 4)]
private def ties := [(first, rowsAtFirst), (retry, rowsAtRetry)]

-- Exercise both sides of the receipt-index cutoff. A misleading first
-- copy has the right key but wrong artifact. Additional scans lack any
-- matching registration; an expanded roster must not change the ties.
#guard [5, 6].all fun extra =>
  let more := (List.range extra).map fun i => (("peer", i, 0), src, 7)
  let m := {expected with candidates := expected.candidates ++ more}
  let packets : Release.Assembly := {reversed with
    manifest.candidates := m.candidates.reverse
    batches := ⟨revision, ⟨"registry", [badReceipt]⟩⟩ :: reversed.batches}
  let run := Release.Assembly.validate m earlier approved cut original revision
  let duplicate := {packets with manifest.candidates := (first, src, 4) :: packets.manifest.candidates}
  run packets == some ties && (run {packets with batches := reversed.batches}).isNone &&
    (run duplicate).isNone

section
open private context Registry.check_iff checkedContext Joint.candidates_eq
  from HydraRegistryLaws.Execution.ReleaseValidator
open private Release.Assembly.validate_eq Release.Assembly.sameInputs Release.Assembly.coherentAt
  from HydraRegistryLaws.StandingEvaluation.Release

-- Reduce through the list specifications, not the compiler's hash functions.
private theorem valid : context expected full := by
  simp only [context, Bool.and_eq_true, Registry.check_iff, List.allDistinctBy_eq_true_iff_nodup]
  decide

private theorem assembled :
    Release.Assembly.validate expected full approved cut original revision reversed = some ties := by
  rw [Release.Assembly.validate_eq, ite_eq_left, Joint.candidates_eq, valid]
  · rfl
  · unfold Release.Assembly.sameInputs Release.Assembly.coherentAt checkedContext
    simp only [Thunk.get, valid]
    refine ⟨by decide, by decide, by decide, rfl, rfl, rfl, rfl, rfl, by decide, ?_, by decide⟩
    intro c
    exact ⟨fun h => (by decide : reversed.receipts ⊆ full.batches.flatMap Batch.successes) h,
      fun h => (by decide : full.batches.flatMap Batch.successes ⊆ reversed.receipts) h⟩

-- Read references in receiver order, and resolve only addresses in the supplied view.
private def references (name : String) : Set String :=
  {address | address ∈ (reversed.receiver.objects.lookup name).getD []}
private def installed := reversed.receiver.objects.map Prod.fst
private def resolveAt (objects : List String) (address : String) : Option String :=
  if address ∈ objects then some address else none

private def Delivered (a : Attempt) (rs : List (Path × Receipt)) : Prop :=
  (∃ family, (Joint.constrained expected full (Release.confirmed full approved cut original)).current
    a (result (scan a)) family ∧ Joint.rows expected full family = rs) ∧
  (∀ c ∈ reversed.batches, c.revision = ("policy", 17)) ∧ reversed.receiver.cut = ("receiver", 7) ∧
  Release.Cited full ("journal", 42) original a rs ∧ (∀ row ∈ rs, row.2 ∈ reversed.receipts) ∧
  usable references (resolveAt installed) {name | name ∈ installed} {"library", "application"}

-- Same receipt count and artifacts. Repeat first's application instead of retry's.
private def repeated : Release.Assembly := { reversed with batches := [
  ⟨revision, ⟨"registry", [receipt app 6, receipt app 2, receipt app 2]⟩⟩, ⟨revision, leftBatch⟩] }
#guard (replay repeated).isNone

private theorem tiedDeliveries :
    Delivered first rowsAtFirst ∧ Delivered retry rowsAtRetry ∧
    Release.Assembly.validate expected full approved cut original revision repeated = none := by
  have checked : ∀ x ∈ full.destination.objects.map Prod.fst,
      x ∈ installed ∧ reversed.receiver.objects.lookup x = full.destination.objects.lookup x ∧
      (full.destination.objects.lookup x).getD [] ⊆ installed := by decide
  -- Every successful reconstruction must deliver every tied winner.
  have transfer {input : Release.Assembly} {entries a rs}
      (ok : Release.Assembly.validate expected full approved cut original revision input = some entries)
      (selected : (a, rs) ∈ ties) :=
    let winner := (Release.Assembly.winners assembled a rs).mp selected
    Release.Assembly.received ok ((Release.Assembly.winners ok a rs).mpr winner)
      references (resolveAt installed) {name | name ∈ installed}
      (fun x h => (checked x h).1)
      (fun x h => congrArg (fun ds => {a | a ∈ ds.getD []}) (checked x h).2.1) (by
        intro _ ha
        obtain ⟨s, h, edge⟩ := Set.mem_iUnion₂.mp ha
        exact ite_eq_left ((checked s h).2.2 edge))
  have deliver {a rs} (selected : (a, rs) ∈ ties) : Delivered a rs := by
    have ranked : (a, rs) ∈ Joint.validate expected full (Release.confirmed full approved cut original) :=
      (Release.Assembly.observed assembled).2 ▸ selected
    obtain ⟨r, family, yes, order⟩ := (Joint.mem_validate expected full _).mp ranked
    obtain rfl : result (scan a) = r := congrArg Prod.snd (Hydra.Release.Policy.exact_scan yes.1).1
    obtain ⟨versions, dest, cited, issued, together⟩ := transfer assembled selected
    have roots : {a | ∃ row ∈ rs, row.2.artifact = a} = {"library", "application"} := by
      have outputs : ∀ entry ∈ ties,
          entry.2.map (·.2.artifact) = ["library", "application"] := by decide
      ext addr
      rw [Set.mem_ofPred_eq, ← List.mem_map (f := fun row : Path × Receipt => row.2.artifact),
        outputs _ selected]
      exact List.mem_cons.trans (or_congr Iff.rfl List.mem_singleton)
    exact ⟨⟨family, yes, order⟩, versions, dest, cited, issued, roots ▸ together⟩
  have second : (retry, rowsAtRetry) ∈ ties := .tail _ (.head _)
  refine ⟨deliver (.head _), deliver second, Option.eq_none_iff_forall_not_mem.mpr ?_⟩
  intro entries ok
  obtain ⟨_, _, _, issued, _⟩ := transfer ok second
  exact (by decide : receipt app 4 ∉ repeated.receipts) (issued (y, receipt app 4) (.tail _ (.head _)))

-- Keep both roots resolvable and runtime accepted; lose only its address resolution.
private theorem unresolvedRuntime :
    ¬ usable references (resolveAt ["library", "application"]) {name | name ∈ installed}
      {"library", "application"} :=
  not_usable_of_unresolved_root_reference (root := "library") (address := "runtime")
    (Set.mem_insert _ _) (show "runtime" ∈ ["runtime"] from .head _) rfl

-- Without the joint restriction, even the rank-4 loser needs a journal answer.
private theorem missingLosingSeal :
    Release.Assembly.validate expected full (fun _ _ => true) cut missingFirst revision reversed = none := by
  apply Option.eq_none_iff_forall_not_mem.mpr
  intro entries ok
  have required := (Release.Assembly.observed ok).1.2 (first, rowsAtFirst) (by
    rw [Joint.candidates_eq, valid]; decide)
  exact Bool.false_ne_true required

end

-- Keep both ranks, every receipt and every address. Removing just the
-- library edge leaves a locally closed receiver but breaks agreement.
def changedEdges : Destination := { full.destination with
  objects := [("library", []), ("application", []), ("runtime", [])] }
#guard closed {full with destination := changedEdges}
#guard (replay {assembly with receiver := changedEdges} full (fun _ _ => true)).isNone

-- Changing a dependency's metadata alone survives address projection.
-- The complete copy comparison must see the same metadata at both ends.
def jointOrigin := ("application", 23, []) :: origin
def jointReceiver := jointOrigin.reverse
def changedDependency := jointReceiver.set 1 ("runtime", 18, [])
def copiedTable := Hydra.Controller.StandingEvaluation.matchesCopy
  expected.destination assembly.receiver.cut "application" jointOrigin
#guard copiedTable jointReceiver
#guard !copiedTable changedDependency
#guard !copiedTable (("runtime", 18, []) :: jointReceiver)
#guard Release.Assembly.objects changedDependency == Release.Assembly.objects jointReceiver
#guard replay {assembly with receiver.objects := Release.Assembly.objects changedDependency}
  full (fun _ _ => true) == some [(later, [(x, 5), (y, 6)])]

-- Missing one tie and missing the highest candidate can each make a
-- partial report look convincing. Neither is a complete reconstruction.
#guard (replay {assembly with batches := [⟨revision, leftBatch⟩, ⟨revision, ⟨"registry", [receipt app 2, receipt app 6]⟩⟩]}).isNone
#guard (replay {assembly with batches := [⟨revision, leftBatch⟩, ⟨revision, rightBatch⟩]} full (fun _ _ => true)).isNone
#guard (replay assembly full (fun _ _ => true)
  (fun a => if a == later then none else original a)).isNone
#guard (replay {assembly with manifest.candidates :=
  [(first, src, 4), (retry, src, 3), (later, nextSrc, 5)]}).isNone
#guard (replay {assembly with manifest.candidates :=
  [(first, src, 4), (retry, nextSrc, 4), (later, nextSrc, 5)]}).isNone
#guard (replay {assembly with manifest.candidates := expected.candidates.take 2}).isNone
#guard (replay {assembly with manifest.selection := [(x, "dev"), (["renamed"], "out")]}).isNone

-- Dropping a constituent, its receipt and a dependency edge can leave a
-- locally closed certificate. The independent inventory and table survive.
#guard (replay { assembly with
  manifest.selection := [(x, "dev")], batches := [⟨revision, leftBatch⟩]
  receiver.objects := [("library", [])]}).isNone
#guard (replay {assembly with receiver := omitted.destination}).isNone
#guard (replay {assembly with batches := [⟨("policy", 16), leftBatch⟩, ⟨revision, fullRight⟩]}).isNone
#guard (replay {assembly with journal := ("other", 42)}).isNone
#guard (replay {assembly with receiver := before.destination}).isNone
#guard (replay {assembly with receiver := after.destination}).isNone
#guard (replay {assembly with receiver.cut := ("receiver", 8)}).isNone
#guard (replay assembly {full with registry.scope := "other"}).isNone
#guard (replay assembly {full with batches := [{leftBatch with scope := "other"}, fullRight]}).isNone
#guard (replay assembly {full with registry.rows := rows ++ rows}).isNone
#guard (replay assembly {full with history := fun a => if a == later then none else some (scan a)}).isNone
#guard (replay {assembly with receiver.objects := full.destination.objects.take 2}
  {full with destination.objects := full.destination.objects.take 2}).isNone

-- Authoritative adverse evidence has a different result from a missing
-- history. Every selected diagnostic is fatal under the direct profile.
def denied (a : Attempt) : Scan :=
  { scan a with reports := [(x, .ok lib), (y, .error ())] }
#guard replay assembly {full with scan := denied, history := some ∘ denied} == some []
def uncovered (a : Attempt) : Scan := { scan a with coverage := [x] }
#guard (replay assembly {full with scan := uncovered, history := some ∘ uncovered}).isNone

open Hydra.Evaluator

private abbrev Row := Iets.Report × String
private abbrev Cursor := Remote.Cursor ByteArray Row IetsJournal.TerminalOutcome

private def direct (job : Iets.Job) (output : String) : Option (String × String) := do
  let some path ← job.outputs.toList.lookup output | none
  return (job.drvPath, path)

private def extract (preview : Release.Preview ByteArray Iets.Job) (cursor : Cursor) :=
  Release.project single preview (fun (r, _) => (r.name, r.result.toOption)) direct .completed cursor

open Hydra.Controller

private abbrev Input := ResolvedInput String String String String

private def pinned : Input := ⟨⟨src.1, src.2.1, src.2.2⟩, "release.nix"⟩

private def encode (input : Input) : ByteArray :=
  (Lean.toJson (input.source.id, input.source.effectiveInputs, input.source.provenance,
    input.specification)).compress.toUTF8

private def decode (bytes : ByteArray) : Option (Path × Option Iets.Job) := do
  let (row, _) ← (IetsJournal.decodeReport bytes).toOption
  return (row.name, row.result.toOption)

private def encodeSource (source : Source) : ByteArray :=
  encode ⟨⟨source.1, source.2.1, source.2.2⟩, pinned.specification⟩

private def populate (store : Journal.Store ByteArray ByteArray ByteArray)
    (attempt : Journal.Attempt) (reordered : Bool) : IO Unit := do
  for i in [:10] do
    let line := match i with
      | 4 => r#"{"attrPath":["a.b"],"drvPath":"one.drv","outputs":{"dev":"library"}}"#
      | n => if n == (if reordered then 9 else 8) then
          r#"{"attrPath":["a","b"],"drvPath":"two.drv","outputs":{"out":"application"}}"#
        else r#"{"attrPath":["unselected"],"error":"absent","fatal":false}"#
    let .appended ← store.append attempt i line.toUTF8 | throw (IO.userError "append")

private def submission (jobs : List (Path × Iets.Job)) : ByteArray :=
  let rows := jobs.map fun (name, job) => (name, job.drvPath, job.outputs)
  (Lean.toJson (src, single.selection, rows)).compress.toUTF8

private def restore (request : ByteArray) :
    Option (Source × List (Path × String) × List (Path × Iets.Job)) := do
  let raw ← (Lean.Json.parse (← String.fromUTF8? request)).toOption
  let (source, selection, rows) ← (Lean.fromJson? (α := Source × List (Path × String) ×
    List (Path × String × Array (String × Option String))) raw).toOption
  return (source, selection, rows.map fun (name, drv, outputs) => (name, ⟨drv, outputs⟩))

private def recorded (sqlite db : System.FilePath) : IO Unit := do
  let id ← JournalAuthority.SQLite.provision sqlite db
  let scope := "release".toUTF8
  let token := "first".toUTF8
  let request := "inputs".toUTF8
  let other := "other".toUTF8
  let accepted := [(token, request), (other, "inputs2".toUTF8)]
  let permits := fun (q : ByteArray × ByteArray) (pair : String × String) =>
    everyRevision (fun occurrence => occurrence == src.1) q.2 (pair.1, pair.2.toUTF8)
  let sample := fun read => Release.snapshot single observed
    (Release.confirmed observed approved (id.val, 42) read) accepted
  let pending := sample (fun _ => none)
  let allocation ← IO.ofExcept (JobsetRunRegistry.Allocation.reserve "release" #[⟨"release", 12, 13⟩])
  let openRuns := SQLiteJobsetRunRegistry.openWithRange sqlite (db.addExtension "runs") allocation
  let runs ← openRuns
  let .none ← registerPinned runs scope pending permits other request pinned encode
    | throw (IO.userError "crossed accepted occurrences")
  let .none ← registerPinned runs scope pending permits token request
      { pinned with source.effectiveInputs := "inputs2" } encode
    | throw (IO.userError "crossed effective input")
  let .none ← registerPinned runs scope pending permits token request
      { pinned with source.id := "pin2" } encode
    | throw (IO.userError "changed occurrence passed the cutoff")
  check (← runs.inventory scope).isEmpty "ineligible sample allocated a trigger"
  let some (.accepted issued) ← registerPinned runs scope pending permits token request pinned encode
    | throw (IO.userError "missing original registration")
  let runs ← openRuns
  let changedRequest := "inputs2".toUTF8
  let changedSample := { pending with accepted := [(token, changedRequest)] }
  let some .conflict ← registerPinned runs scope changedSample permits token changedRequest
      { pinned with source.effectiveInputs := "inputs2" } encode
    | throw (IO.userError "reused a trigger for a different standing request")
  for changed in [{ pinned with source.provenance := "changed" },
                  { pinned with specification := "changed" }] do
    let .replayed prior ← runs.ensure scope token request (encode changed)
      | throw (IO.userError "generic retry did not retain the first resolution")
    check (prior.descriptor == issued.descriptor) "generic retry changed the original attempt"
    let some .conflict ← registerPinned runs scope pending permits token request changed encode
      | throw (IO.userError "standing retry accepted a different pin")
  let some (.replayed run) ← registerPinned runs scope pending permits token request pinned encode
    | throw (IO.userError "lost exact standing retry")
  check (run.descriptor == issued.descriptor && run.binding == encode pinned &&
    run.attempt == (⟨12, 0⟩ : Journal.Attempt)) "changed original standing descriptor"
  let attempt := run.descriptor.attempt
  let binding := run.descriptor.input
  -- The independently supplied preview lists application before library.
  let preview : Release.Preview ByteArray Iets.Job := ⟨(id.val, 42), first, src, binding,
    [(y, ⟨"two.drv", #[("out", some "application")]⟩),
     (x, ⟨"one.drv", #[("dev", some "library")]⟩)]⟩
  let store := (← SQLiteJournal.openProtected sqlite db id).store
  let .created ← store.begin attempt binding | throw (IO.userError "begin")
  let fork := db.addExtension "fork"
  discard <| IO.Process.run {
    cmd := sqlite.toString, cwd := db.parent
    args := #[db.toString, "VACUUM INTO 'release.sqlite.fork';"] }
  let otherDb := db.addExtension "other"
  let otherId ← JournalAuthority.SQLite.provision sqlite otherDb
  let otherStore := (← SQLiteJournal.openProtected sqlite otherDb otherId).store
  let .created ← otherStore.begin attempt binding | throw (IO.userError "alternative begin")
  let forkStore := (← SQLiteJournal.openProtected sqlite fork id).store
  populate store attempt false
  populate otherStore attempt false
  populate forkStore attempt true
  let initial : Cursor := Remote.Cursor.initial attempt binding
  let .ok openPage ← Remote.poll (IetsJournal.reader store.reader) initial 10
    | throw (IO.userError "open page")
  check ((extract preview openPage.cursor).isNone) "count without a terminal supplied a projection"
  let handle ← SQLiteJournal.openReader sqlite db id
  let success := IetsJournal.encodeTerminal .completed
  let replay := Release.Replay.readSeal single preview decode direct success encodeSource run
  check (← replay "producer" 42 handle 3 4).isNone "open journal supplied a release"
  for journal in [store, otherStore, forkStore] do
    let .sealed ← journal.seal attempt ⟨10, success⟩ | throw (IO.userError "seal")
  let discovery := ["tarball"]
  let tar : Iets.Job := ⟨"first.drv", #[("out", some "archive")]⟩
  let full : Release.Replay.Inventory Iets.Job :=
    ⟨[x, y, discovery], (discovery, tar) :: preview.jobs, [x, discovery, y]⟩
  check (← Release.Replay.readFull full single preview decode direct success encodeSource run
    "producer" 42 handle 3 4).isNone "accepted repeated unselected diagnostics"
  -- Keep the direct declarations fixed while changing only the third
  -- job. A selected-only seal deliberately forgets this distinction.
  let completeDb := db.addExtension "complete"
  let completeId ← JournalAuthority.SQLite.provision sqlite completeDb
  let registryFile := completeDb.addExtension "runs"
  let identity := completeId.val.toUTF8
  let occurrence := src.1.toUTF8
  let registrations ← SQLiteJobsetRunRegistry.openWithRange sqlite registryFile allocation
  let .accepted acceptedRun ← registrations.ensure identity occurrence (submission full.jobs) binding
    | throw (IO.userError "missing accepted discovery")
  check (acceptedRun.attempt == attempt) "wrong discovery invocation"
  let changed := { full with jobs := (discovery, { tar with drvPath := "other.drv" }) :: preview.jobs }
  let .conflict ← registrations.ensure identity occurrence (submission changed.jobs) binding
    | throw (IO.userError "tarball substitution replaced accepted discovery")
  let registered ← SQLiteJobsetRunRegistry.recoverAssigned sqlite registryFile ⟨allocation, none⟩
  let some saved := (← registered.inventory identity).toList.lookup occurrence
    | throw (IO.userError "missing discovery after reopen")
  check (saved.request == submission full.jobs && saved.descriptor == acceptedRun.descriptor)
    "reopened another submission"
  -- A fork keeps the same journal identity and source but can expose a
  -- different unselected declaration. Protect the registry independently.
  discard <| IO.Process.run {
    cmd := sqlite.toString, cwd := db.parent
    args := #[completeDb.toString, "VACUUM INTO 'release.sqlite.complete-fork';"] }
  let alteredDb := db.addExtension "complete-fork"
  let altered := (← SQLiteJournal.openProtected sqlite alteredDb completeId).store
  let .created ← altered.begin attempt binding | throw (IO.userError "alternate begin")
  let completeStore := (← SQLiteJournal.openProtected sqlite completeDb completeId).store
  let .created ← completeStore.begin attempt binding | throw (IO.userError "complete begin")
  let lines := [
    r#"{"attrPath":["a.b"],"drvPath":"one.drv","outputs":{"dev":"library"}}"#,
    r#"{"attrPath":["tarball"],"drvPath":"first.drv","outputs":{"out":"archive"}}"#,
    r#"{"attrPath":["a","b"],"drvPath":"two.drv","outputs":{"out":"application"}}"#]
  for (line, i) in lines.zipIdx do
    let .appended ← completeStore.append attempt i line.toUTF8 | throw (IO.userError "complete append")
    let .appended ← altered.append attempt i (line.replace "first.drv" "other.drv").toUTF8
      | throw (IO.userError "alternate append")
  let .sealed ← altered.seal attempt ⟨3, success⟩ | throw (IO.userError "alternate seal")
  let .sealed ← completeStore.seal attempt ⟨3, success⟩ | throw (IO.userError "complete seal")
  let completeHandle ← SQLiteJournal.openReader sqlite completeDb completeId
  let directPreview := { preview with cut := (completeId.val, 42) }
  let replayFull := fun extra => Release.Replay.readFull extra single directPreview decode direct
    success encodeSource run "producer" 42 completeHandle 1 3
  let some allRows ← replayFull { full with jobs := full.jobs.reverse }
    | throw (IO.userError "preview order changed discovery")
  check (allRows.reports == [some (x, "one.drv", "dev", "library"), none,
    some (y, "two.drv", "out", "application")]) "discovery altered selected ordinals"
  let changedHandle ← SQLiteJournal.openReader sqlite alteredDb completeId
  let some crossed ← Release.Replay.readFull changed single directPreview decode direct
      success encodeSource saved "producer" 42 changedHandle 1 3
    | throw (IO.userError "expected matching substituted preview and reports")
  check (crossed.reports == allRows.reports) "substitution changed the selected declarations"
  let readSaved := fun extra => Release.Replay.readAccepted restore extra single directPreview
    decode direct success encodeSource saved "producer" 42
  check (← readSaved changed changedHandle 1 3).isNone "changed tarball escaped registered replay"
  let some original ← readSaved { full with jobs := full.jobs.reverse } completeHandle 1 3
    | throw (IO.userError "reordered discovery failed registered replay")
  check (original.reports == allRows.reports) "replay changed an original index"
  for changed in [
      { full with jobs := (discovery, { tar with drvPath := "other.drv" }) :: preview.jobs },
      { full with jobs := preview.jobs },
      { full with jobs := (discovery, tar) :: full.jobs },
      { full with order := [x, ["unknown"], y] },
      { full with required := [x, y] }] do
    check (← replayFull changed).isNone "accepted a different discovery with the same selected jobs"
  let reader := IetsJournal.reader handle.reader
  let mut cursor := initial
  for _ in [:4] do
    let .ok page ← Remote.poll reader cursor 3 | throw (IO.userError "read")
    cursor := page.cursor
    if cursor.next < 10 then
      check ((extract preview cursor).isNone) "partial prefix supplied a projection"
  let some typed := extract preview cursor | throw (IO.userError "missing completed projection")
  let some retained ← replay "producer" 42 handle 3 4 | throw (IO.userError "bounded replay")
  check (retained.reports == typed.reports && retained.cut == preview.cut &&
    retained.attempt == first && retained.source == src) "raw and typed replay disagree"
  check (retained.count == 10 && retained.reports == (projection first).reports)
    "projection changed original positions"
  let bad : Iets.Job := ⟨"two.drv", #[("out", some "application"), ("extra", none)]⟩
  check ((extract { preview with binding := "other".toUTF8 } cursor).isNone &&
    (extract { preview with attempt := retry } cursor).isNone &&
    (extract { preview with jobs := (y, bad) :: preview.jobs.drop 1 } cursor).isNone)
    "crossed attempt, binding or changed independent preview"
  check ((← replay "producer" 42 handle 3 3).isNone &&
    (← replay "producer" 43 handle 3 4).isNone &&
    (← replay "other" 42 handle 3 4).isNone) "accepted incomplete replay or changed route"
  check (← Release.Replay.readSeal expected { preview with attempt := retry }
    decode direct success encodeSource run "producer" 42 handle 3 4).isNone
    "matched a different retry with the same source"
  let omitDiagnostics := fun bytes => (decode bytes).filter (·.2.isSome)
  check (← Release.Replay.readSeal single preview omitDiagnostics direct success encodeSource run
    "producer" 42 handle 3 4).isNone "ignored an undecodable unselected row"
  let substituted := ("pin", "inputs", "elsewhere")
  check (← Release.Replay.readSeal { single with candidates := [(first, substituted, 4)] }
    { preview with source := substituted } decode direct success encodeSource run
    "producer" 42 handle 3 4).isNone "preview and manifest overrode the registered provenance"
  let alternate ← SQLiteJournal.openReader sqlite otherDb otherId
  let .error _ ← (SQLiteJournal.openReader sqlite otherDb id).toBaseIO
    | throw (IO.userError "rerouted database passed the original identity check")
  check (← Release.Replay.readSeal single preview decode direct success encodeSource run
    "producer" 42 alternate 3 4).isNone "accepted the same reports from another authority"
  let some identical ← Release.Replay.readSeal single { preview with cut := (otherId.val, 42) }
      decode direct success encodeSource run "producer" 42 alternate 3 4
    | throw (IO.userError "missing alternative journal")
  check (identical.reports == retained.reports && identical.cut != retained.cut)
    "expected equal contents under a different authority"
  -- A writable clone retains the identifier and reports the same inventory.
  -- Only its raw positions change. It violates the protected-history premise.
  let some shifted ← replay "producer" 42 (← SQLiteJournal.openReader sqlite fork id) 3 4
    | throw (IO.userError "expected a complete but differently ordered journal")
  let shiftedRead : Release.Read := fun a => if a = first then some shifted else none
  check (shifted.count == retained.count && shifted.cut == retained.cut &&
    Release.citations observed preview.cut shiftedRead first rowsAtFirst == some false &&
    Release.citations renumbered preview.cut shiftedRead first
      [(x, receipt lib 1), (y, receipt moved 2)] == some true)
    "the independent read lost the moved job's physical ordinal"
  let some (.replayed prior) ← registerPinned runs scope (sample shiftedRead) permits token request pinned encode
    | throw (IO.userError "reordered journal discharged the original citations")
  check (prior.descriptor == run.descriptor) "reordered journal changed the original registration"
  let read : Release.Read := fun a => if a = first then some retained else none
  let .none ← registerPinned runs scope (sample read) permits token request pinned encode
    | throw (IO.userError "reopened a discharged standing request")
  let some (.replayed stale) ← registerPinned runs scope pending permits token request pinned encode
    | throw (IO.userError "expected the earlier sample to remain advisory")
  check (stale.descriptor == run.descriptor && (← runs.inventory scope).size == 1)
    "stale sample issued a new attempt"
  check (Release.citations observed preview.cut read first rowsAtFirst == some true &&
    Release.citations renumbered preview.cut read first
      [(x, receipt lib 1), (y, receipt moved 2)] == some false)
    "expected a definite answer at both cited ordinals"
  let validateAt (o : Observations) :=
    Joint.validate single o (Release.confirmed o approved preview.cut read)
  check ((validateAt observed).map Prod.fst == [first] &&
    (Joint.validate single renumbered approved).map Prod.fst == [first] &&
    (validateAt renumbered).isEmpty)
    "coherent renumbering escaped the recorded journal"

  -- Feed the registered attempt's exact protected read into the same
  -- two-provider check. A different authority is unavailable. A complete
  -- contradictory journal gives a definite negative citation instead.
  let packet : Release.Assembly := ⟨single, preview.cut,
    [⟨revision, rightBatch⟩, ⟨revision, leftBatch⟩],
    ⟨observed.destination.cut, Release.Assembly.objects jointReceiver⟩⟩
  check (Hydra.Controller.StandingEvaluation.matchesCopy single.destination packet.receiver.cut
    "library" jointOrigin jointReceiver) "registered replay lost the shared delivery table"
  let validated := fun lookup =>
    (Release.Assembly.validate single observed approved preview.cut lookup revision packet).map
      (List.map fun (entry : Attempt × List (Path × Receipt)) =>
        (entry.1, entry.2.map fun (n, r) => (n, r.key.request, r.job.ordinal)))
  check (validated read == some [(first, [(x, 1, 4), (y, 2, 8)])] &&
    validated shiftedRead == some [] && (validated (fun _ => some identical)).isNone &&
    (validated (fun _ => none)).isNone)
    "versioned replay lost the protected journal or confused unavailable and contradicted evidence"

end ReleaseCheck

def main (args : List String) : IO Unit := do
  let [sqlite] := args | throw (IO.userError "expected SQLite")
  IO.FS.withTempDir fun dir => do
    ReleaseCheck.recorded sqlite ((← IO.FS.realPath dir) / "release.sqlite")
