module

public import Hydra.Protocol.Placement

/-! Several messages can carry one placement observation. The receiver
accepts the declared sequence only at its exact extent. This model describes
record boundaries. The transport chooses its own encoded sizes and limits. -/

namespace Hydra.Protocol.Placement.Upload

open Hydra.Scheduler (Snapshot)

/-- The part of a snapshot shared by every page in an upload. -/
public structure Header where
  /-- Correlates the assembled snapshot with the caller's observation. -/
  id : String
  /-- The complete capacity and held vector for this invocation. -/
  resources : Array Snapshot.Resource
  /-- The exact extent required before the upload can be closed. -/
  requestCount : Nat

/-- A contiguous portion of the offered request sequence. -/
public structure Page where
  /-- Position of the page's first request. -/
  offset : Nat
  /-- Complete requests in their offered order. -/
  requests : List Snapshot.Request
  deriving DecidableEq

private def collect (total offset : Nat) : List Page → Option (List Snapshot.Request)
  | [] => if offset = total then some [] else none
  | page :: tail =>
    if page.offset = offset ∧ offset + page.requests.length ≤ total then
      (collect total (offset + page.requests.length) tail).map (page.requests ++ ·)
    else none

/-- Interpret an ordered upload after its stream has ended. -/
public def assemble (header : Header) (pages : List Page) : Option Snapshot :=
  (collect header.requestCount 0 pages).map fun requests =>
    ⟨header.id, header.resources, requests.toArray⟩

private theorem collect_exact {total offset : Nat} {pages : List Page}
    {requests : List Snapshot.Request} (accepted : collect total offset pages = some requests) :
    requests = pages.flatMap Page.requests ∧ offset + requests.length = total := by
  induction pages generalizing offset requests with
  | nil =>
    simp only [collect] at accepted
    split at accepted
    · rename_i atEnd
      have empty : ([] : List Snapshot.Request) = requests := Option.some.inj accepted
      subst requests
      exact ⟨rfl, by simpa using atEnd⟩
    · contradiction
  | cons page tail ih =>
    simp only [collect] at accepted
    split at accepted
    · cases rest : collect total (offset + page.requests.length) tail with
      | none => simp [rest] at accepted
      | some suffix =>
        have joined : page.requests ++ suffix = requests := by simpa [rest] using accepted
        subst requests
        obtain ⟨ordered, counted⟩ := ih rest
        refine ⟨by simp [ordered], ?_⟩
        simpa [Nat.add_assoc] using counted
    · contradiction

/-- A completed upload keeps the header and all ordered requests. Its request
sequence has exactly the extent declared by its header. -/
public theorem assemble_exact {header : Header} {pages : List Page} {snapshot : Snapshot}
    (accepted : assemble header pages = some snapshot) :
    snapshot.id = header.id ∧ snapshot.resources = header.resources ∧
      snapshot.requests = (pages.flatMap Page.requests).toArray ∧
      snapshot.requests.size = header.requestCount := by
  unfold assemble at accepted
  cases received : collect header.requestCount 0 pages with
  | none => simp [received] at accepted
  | some rows =>
    have assembled : (⟨header.id, header.resources, rows.toArray⟩ : Snapshot) = snapshot := by
      simpa [received] using accepted
    subst snapshot
    obtain ⟨ordered, counted⟩ := collect_exact received
    exact ⟨rfl, rfl, congrArg List.toArray ordered, by simpa using counted⟩

private def positioned (offset : Nat) : List (List Snapshot.Request) → List Page
  | [] => []
  | page :: tail => ⟨offset, page⟩ :: positioned (offset + page.length) tail

/-- Assign offsets to the successive slices of a request sequence. -/
public def position (pages : List (List Snapshot.Request)) : List Page :=
  positioned 0 pages

private theorem collect_positioned (pages : List (List Snapshot.Request)) (offset : Nat) :
    collect (offset + pages.flatten.length) offset (positioned offset pages) = some pages.flatten := by
  induction pages generalizing offset with
  | nil => simp [collect, positioned]
  | cons page tail ih =>
    have tailExtent : offset + (page :: tail).flatten.length =
        (offset + page.length) + tail.flatten.length := by simp [Nat.add_assoc]
    rw [tailExtent, positioned, collect, ite_eq_left ⟨rfl, Nat.le_add_right _ _⟩, ih]
    rfl

/-- Repartitioning the request sequence preserves the original snapshot. -/
public theorem assemble_position (snapshot : Snapshot) (pages : List (List Snapshot.Request))
    (ordered : pages.flatten.toArray = snapshot.requests) :
    assemble ⟨snapshot.id, snapshot.resources, snapshot.requests.size⟩ (position pages) =
      some snapshot := by
  have extent : snapshot.requests.size = 0 + pages.flatten.length := by
    rw [← ordered]
    simp
  unfold assemble position
  rw [extent, collect_positioned]
  cases snapshot
  simp [ordered]

end Hydra.Protocol.Placement.Upload
