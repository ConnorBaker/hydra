module

public import HydraPlacementSession.Protocol.Placement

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

private theorem collect_member {total offset : Nat} {pages : List Page}
    {requests : List Snapshot.Request} {page : Page}
    (accepted : collect total offset pages = some requests) (found : page ∈ pages) :
    ∃ start rest, page.offset = offset + start ∧ page.requests ++ rest = requests.drop start := by
  induction pages generalizing offset requests with
  | nil => contradiction
  | cons head tail ih =>
    simp only [collect] at accepted
    split at accepted
    · rename_i bounds
      cases collected : collect total (offset + head.requests.length) tail with
      | none => simp [collected] at accepted
      | some rows =>
        have eq : head.requests ++ rows = requests := by simpa [collected] using accepted
        subst requests
        rcases List.mem_cons.mp found with rfl | found
        · exact ⟨0, rows, by simpa using bounds.1, by simp⟩
        · obtain ⟨n, rest, atPos, suffix⟩ := ih collected found
          exact ⟨head.requests.length + n, rest, by simpa [Nat.add_assoc] using atPos,
            by simpa using suffix⟩
    · contradiction

/-- Each page in an assembled upload supplies the ordered slice at its
own offset. This also permits an empty page in the abstract assembler. -/
public theorem assemble_page {header : Header} {pages : List Page} {snapshot : Snapshot}
    {page : Page} (assembled : assemble header pages = some snapshot) (found : page ∈ pages) :
    page.requests <+: snapshot.requests.toList.drop page.offset := by
  unfold assemble at assembled
  cases accepted : collect header.requestCount 0 pages with
  | none => simp [accepted] at assembled
  | some rows =>
    simp [accepted] at assembled
    subst snapshot
    obtain ⟨n, rest, pos, eq⟩ := collect_member accepted found
    exact ⟨rest, by simpa [pos] using eq⟩

/-- Assign offsets starting at the current request cursor. -/
@[expose] public def positioned (offset : Nat) : List (List Snapshot.Request) → List Page
  | [] => []
  | page :: tail => ⟨offset, page⟩ :: positioned (offset + page.length) tail

/-- Assign offsets to the successive slices of a request sequence. -/
@[expose] public def position (pages : List (List Snapshot.Request)) : List Page :=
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

private theorem snoc (n : Nat) (parts : List (List Snapshot.Request)) (rows : List Snapshot.Request) :
    positioned n (parts ++ [rows]) =
      positioned n parts ++ [⟨n + parts.flatten.length, rows⟩] := by
  induction parts generalizing n with
  | nil => simp [positioned]
  | cons part more ih => simp [positioned, ih, Nat.add_assoc]

/-- Appending at the current extent extends the positioned partition by one page. -/
public theorem position_push (parts : List (List Snapshot.Request)) (rows : List Snapshot.Request) :
    position (parts ++ [rows]) = position parts ++ [⟨parts.flatten.length, rows⟩] := by
  simpa only [position, Nat.zero_add] using snoc 0 parts rows

private theorem lower {n : Nat} {parts : List (List Snapshot.Request)} {p : Page}
    (mem : p ∈ positioned n parts) : n ≤ p.offset := by
  induction parts generalizing n with
  | nil => simp [positioned] at mem
  | cons first rest ih =>
    rw [positioned, List.mem_cons] at mem
    rcases mem with rfl | tail
    · exact le_rfl
    · exact (Nat.le_add_right ..).trans (ih tail)

/-- If every submitted page occurs at its own position in a stored partition
of the same extent, nonempty stored pages force the partitions to coincide. -/
public theorem positioned_unique {n : Nat} {inputs parts : List (List Snapshot.Request)}
    (positive : ∀ rows ∈ parts, 0 < rows.length)
    (size : inputs.flatten.length = parts.flatten.length)
    (present : positioned n inputs ⊆ positioned n parts) : inputs = parts := by
  induction inputs generalizing n parts with
  | nil =>
    cases parts with
    | nil => rfl
    | cons first rest =>
      have := positive first (by simp)
      simp only [List.flatten_nil, List.length_nil, List.flatten_cons, List.length_append] at size
      omega
  | cons first rest ih =>
    have head := present (show (⟨n, first⟩ : Page) ∈ positioned n (first :: rest) by
      simp [positioned])
    cases parts with
    | nil => simp [positioned] at head
    | cons part more =>
      have pos := positive part (by simp)
      rw [positioned, List.mem_cons] at head
      have eq : first = part := by
        rcases head with h | h
        · exact congrArg Page.requests h
        · have : n + part.length ≤ n := lower h
          omega
      subst part
      congr 1
      apply ih (n := n + first.length) (fun rows h => positive rows (by simp [h])) (by simpa using size)
      intro page hp
      rw [positioned, positioned] at present
      rcases List.mem_cons.mp (present (List.mem_cons_of_mem _ hp)) with eq | h
      · have := lower hp
        rw [eq] at this
        exact False.elim (by simp at this; omega)
      · exact h

end Hydra.Protocol.Placement.Upload
