module

public import HydraPlacementApi.Snapshot.Basic

/-! Wire-level header and page types for positional placement upload. -/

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

@[expose] public def collect (total offset : Nat) : List Page → Option (List Snapshot.Request)
  | [] => if offset = total then some [] else none
  | page :: tail =>
    if page.offset = offset ∧ offset + page.requests.length ≤ total then
      (collect total (offset + page.requests.length) tail).map (page.requests ++ ·)
    else none

/-- Interpret an ordered upload after its stream has ended. -/
@[expose] public def assemble (header : Header) (pages : List Page) : Option Snapshot :=
  (collect header.requestCount 0 pages).map fun requests =>
    ⟨header.id, header.resources, requests.toArray⟩


end Hydra.Protocol.Placement.Upload
