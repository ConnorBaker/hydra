module

public import HydraEvaluationApi.Journal

/-!
One retained report pull. The ordinal stays fixed while the byte offset
advances. The caller selects the size limit and supplies the range reader.
-/

namespace Hydra.Evaluator.ReportRanges

open Journal (Attempt ReportChunk Terminal Page)

/-- The position shared by all range calls in one reconstruction. -/
public structure Request where
  /-- The expected journal echo, absent on an unqualified route. -/
  authority : Option String
  /-- The original invocation and attempt number. -/
  attempt : Attempt
  /-- The report position in this attempt. -/
  ordinal : Nat
  /-- Maximum payload bytes per range. -/
  limit : Nat

/-- A decoded range with its authority observation. -/
public structure Fragment where
  /-- The authority returned with this fragment, if one was requested. -/
  echo : Option String
  /-- The journal range and its snapshot. -/
  chunk : ReportChunk ByteArray ByteArray

/-- Metadata from offset zero, even if the producer seals later. -/
public structure Header where
  /-- Immutable evaluation input binding. -/
  source : ByteArray
  /-- Total report length. -/
  size : Nat
  /-- The initial terminal observation. -/
  terminal : Option (Terminal ByteArray)

/-- Partial reconstruction at a fixed position. -/
public structure Session (request : Request) where
  /-- Absent until the first range, including for an empty report. -/
  header : Option Header
  /-- The next offset is the length of this prefix. -/
  bytes : ByteArray
  /-- A seal seen anywhere in this pull, even after an initially open range. -/
  observedSeal : Option (Terminal ByteArray)

/-- A fresh pull starts without a prefix. -/
public def Session.start (r : Request) : Session r := ⟨none, .empty, none⟩

variable {r : Request}

/-- An initially sealed pull requires every range to carry a seal.
The session compares the markers themselves. -/
public def Header.agrees (h : Header) (c : ReportChunk ByteArray ByteArray) : Bool :=
  h.source == c.header.source && h.size == c.header.size &&
    (h.terminal.isNone || c.terminal.isSome)

/-- Check attribution, cursor, progress and metadata together. Equality of
these fields cannot detect different bytes at the same retained position. -/
public def Session.valid (s : Session r) (f : Fragment) : Bool :=
  let c := f.chunk
  decide (f.echo = r.authority) && decide (c.attempt = r.attempt) && c.ordinal == r.ordinal &&
    c.offset == s.bytes.size && decide (0 < r.limit) && decide (c.offset ≤ c.header.size) &&
    c.bytes.size == min r.limit (c.header.size - c.offset) &&
    c.terminal.all (fun marker => decide (r.ordinal < marker.reportCount)) &&
    s.header.all (fun h => decide (s.bytes.size < h.size) && h.agrees c) &&
    s.observedSeal.all (fun marker => c.terminal.all (· == marker))

/-- Accept exactly the next bounded range. Failure ends this pull. -/
public def Session.accept (s : Session r) (f : Fragment) : Option (Session r) :=
  if s.valid f then
    let c := f.chunk
    let first := s.header.getD ⟨c.header.source, c.header.size, c.terminal⟩
    -- Grow with received data. A peer can advertise a large total and then disappear.
    let buffer := if s.header.isNone then ByteArray.emptyWithCapacity c.bytes.size ++ s.bytes else s.bytes
    some ⟨some first, buffer ++ c.bytes, s.observedSeal <|> c.terminal⟩
  else none

/-- Produce a singleton page only at the original advertised length. -/
public def Session.finish (s : Session r) : Option (Page ByteArray ByteArray ByteArray) :=
  match s.header with
  | none => none
  | some h =>
    if s.bytes.size == h.size then
      some ⟨r.attempt, h.source, r.ordinal, #[⟨r.ordinal, s.bytes⟩], h.terminal⟩
    else none

/-- Accepted calls in one pull, newest first. An error ends the trace.
Starting over uses the empty trace at the same position. -/
public inductive Trace (r : Request) : List Fragment → Session r → Prop where
  /-- At byte zero there is no page, even for an empty report. -/
  | start : Trace r [] (Session.start r)
  /-- Record the exact successful transition used by the reader. -/
  | step {prior next : Session r} {f : Fragment} {fs : List Fragment}
      (previous : Trace r fs prior) (accepted : prior.accept f = some next) :
      Trace r (f :: fs) next

end Hydra.Evaluator.ReportRanges
