module

public import HydraDelivery.Store.NamedReceipt.Receiver
public import HydraStoreLaws.NamedReceipt.Recovery
import all HydraDelivery.Store.NamedReceipt.Receiver
import all HydraStoreLaws.NamedReceipt.Recovery
import all HydraStore.NamedReceipt
import all HydraStore.Retention
import HydraFoundation.EST
import all Init.System.ST
import all Init.System.IO

namespace Hydra.Store.NamedReceipt.Receiver

open Lean Retention Controller.NamedDelivery

local notation "World" => ST.Internal.Void IO.RealWorld

variable {order : Order} {claim : Claim} {registry : Registry} {origin : Nix.Client}
  {s t : World} {reference : String} {report : Json}

private theorem except_ok {α : Type} {e : Except String α} {value : α}
    (ok : IO.ofExcept e s = .ok value t) : e = .ok value := by
  cases e <;> cases ok
  rfl

private def ReadMarker (order : Order) (claim : Claim) (registry : Registry)
    (saved : Option String) : Prop :=
  ∃ u v raw prior,
    IO.FS.readFile (registry.directory / (claim.key ++ ".delivery.json")) u = .ok raw v ∧
    (Json.parse raw >>= (·.getObjVal? "report")) = .ok prior ∧
    raw = record order prior ∧
    ((prior == Json.null) = true ∧ saved = none ∨
     ∃ ref, checkReport claim order.directory prior = .ok ref ∧ saved = some ref)

private theorem withOrder_action {α : Type} {act : System.FilePath → Option String → IO α} {x : α}
    (h : withOrder order claim registry false act s = .ok x t) :
    ∃ path saved u v, ReadMarker order claim registry saved ∧ act path saved u = .ok x v := by
  unfold withOrder IO.FS.withFile at h
  obtain ⟨_, _, _, h⟩ := EST.bind_ok.mp h
  obtain ⟨_, _, _, h⟩ := EST.bind_ok.mp h
  obtain ⟨_, _, h, out⟩ := EST.bind_ok.mp h
  obtain ⟨_, h⟩ := Handoff.final_inv h
  obtain ⟨info, _, _, h⟩ := EST.bind_ok.mp h
  cases info with
  | none =>
    obtain ⟨_, _, _, h⟩ := EST.bind_ok.mp h
    cases h
  | some info =>
    simp only at h
    split at h
    case isFalse => cases h
    obtain ⟨raw, _, read, h⟩ := EST.bind_ok.mp h
    obtain ⟨prior, _, parsed, h⟩ := EST.bind_ok.mp h
    split at h
    case isFalse => cases h
    rename_i valid
    split at h
    · rename_i pending
      obtain ⟨_, _, ran, done⟩ := EST.bind_ok.mp h
      cases done; cases out
      exact ⟨_, _, _, _, ⟨_, _, raw, prior, read, except_ok parsed,
        eq_of_beq valid, .inl ⟨pending, rfl⟩⟩, ran⟩
    · obtain ⟨ref, _, checked, h⟩ := EST.bind_ok.mp h
      obtain ⟨_, _, ran, done⟩ := EST.bind_ok.mp h
      cases done; cases out
      exact ⟨_, _, _, _, ⟨_, _, raw, prior, read, except_ok parsed,
        eq_of_beq valid, .inr ⟨ref, except_ok checked, rfl⟩⟩, ran⟩

-- Validating and optionally saving the report leaves the returned JSON unchanged.
private theorem saved_result {value : Json} {read : IO String} {valid : String → Bool}
    {error : IO.Error} {write : IO Unit} {fresh : Bool}
    (ok : (do
      let ref ← read
      unless valid ref do throw error
      if fresh then write
      return some value : IO (Option Json)) s = .ok (some report) t) :
    value = report := by
  obtain ⟨_, _, _, rest⟩ := EST.bind_ok.mp ok
  split at rest
  case isFalse => cases rest
  split at rest
  · obtain ⟨_, _, _, done⟩ := EST.bind_ok.mp rest
    cases done
    rfl
  · cases rest
    rfl

private theorem local_observe
    (h : localStep order claim registry (some reference) none s = .ok (some report) t) :
    ∃ u v result, observe claim registry reference u = .ok result v ∧
      encode result.retained = .ok report := by
  unfold localStep at h
  obtain ⟨_, saved, _, _, _, step⟩ := withOrder_action h
  simp only at step
  split at step
  case isFalse => cases step
  rename_i valid
  have known : (saved <|> some reference) = some reference := by
    cases saved with
    | none => rfl
    | some prior =>
      have same : prior = reference := by simpa using valid
      rw [same]
      rfl
  obtain ⟨reply, _, probed, rest⟩ := EST.bind_ok.mp step
  rw [known] at probed
  obtain (⟨_, impossible⟩ | ⟨ref, _, result, value, pinned, observed, emitted, rfl⟩) :=
    probe_returns probed
  · contradiction
  have same : reference = ref := by simpa using pinned
  subst ref
  exact ⟨_, _, result, observed, (saved_result rest) ▸ emitted⟩

variable {call : Call} {a b : World} {q echoed : Request} {transfer : Transfer}

private theorem opened_destination
    (opened : openCallWith order registry transfer a = .ok call b) :
    ∃ claim, order.check = .ok claim ∧ registry.destination = claim.destination := by
  unfold openCallWith at opened
  obtain ⟨claim, _, checked, rest⟩ := EST.bind_ok.mp opened
  split at rest
  case isFalse => cases rest
  rename_i bound
  simp only [Bool.and_eq_true, beq_iff_eq] at bound
  exact ⟨claim, except_ok checked, bound.1⟩

/-- This adapter includes the source reference in the registry destination.
Even with different transfer implementations, opening two orders against
one registry requires the same source reference. A host can serve multiple
registries. The reference alone does not identify a job occurrence. -/
public theorem openCallWith_same_source {other : Order} {alternative : Transfer} {next : Call}
    (first : openCallWith order registry transfer a = .ok call b)
    (second : openCallWith other registry alternative s = .ok next t) :
    ∃ left right, order.check = .ok left ∧ other.check = .ok right ∧
      left.reference = right.reference := by
  obtain ⟨left, checked, one⟩ := opened_destination first
  obtain ⟨right, valid, two⟩ := opened_destination second
  have equal : left.reference.toList = right.reference.toList := by
    simpa [Claim.destination] using congrArg String.toList (one.symm.trans two)
  exact ⟨left, right, checked, valid, by simpa using congrArg String.ofList equal⟩

private theorem served {outcome : Outcome}
    (opened : openCallWith order registry transfer a = .ok call b)
    (accepted : call q s = .ok ⟨echoed, outcome⟩ t) (valid : outcome ≠ .refused) :
    echoed = q ∧ (q.order == order) = true ∧ q.check.isOk = true ∧
    ∃ claim, order.check = .ok claim ∧ registry.destination = claim.destination ∧
      registry.directory.toString = order.directory ∧
      run order claim registry transfer q.action s = .ok outcome t := by
  unfold openCallWith at opened
  obtain ⟨claim, _, selected, opened⟩ := EST.bind_ok.mp opened
  split at opened
  case isFalse => cases opened
  rename_i bound
  obtain ⟨_, _, _, opened⟩ := EST.bind_ok.mp opened
  cases opened
  simp only at accepted
  split at accepted
  case isFalse => cases accepted; contradiction
  rename_i agreed
  cases checked : q.check with
  | error => rw [checked] at accepted; cases accepted; contradiction
  | ok =>
    rw [checked] at accepted
    obtain ⟨outcome, _, ran, accepted⟩ := EST.bind_ok.mp accepted
    cases accepted
    simp only [Bool.and_eq_true, beq_iff_eq] at bound
    exact ⟨rfl, agreed, rfl, claim, except_ok selected, bound.1, bound.2, ran⟩

/-- An upload request requires the saved report field to pass the JSON
null test. If the field fails this test, a successful probe checks the
saved and returned reports against the same reference and observes that
reference in the registry. Preserving the record across reply loss and
protecting the closure after capture require separate guarantees. -/
public theorem openCallWith_probe_record {outcome : Outcome}
    (opened : openCallWith order registry transfer a = .ok call b)
    (action : q.action = .probe)
    (accepted : call q s = .ok ⟨echoed, outcome⟩ t)
    (valid : outcome ≠ .refused) :
    echoed = q ∧ (q.order == order) = true ∧ q.check.isOk = true ∧
    ∃ claim, order.check = .ok claim ∧ registry.destination = claim.destination ∧
      registry.directory.toString = order.directory ∧
      ∃ i j raw prior,
        IO.FS.readFile (registry.directory / (claim.key ++ ".delivery.json")) i = .ok raw j ∧
        (Json.parse raw >>= (·.getObjVal? "report")) = .ok prior ∧
        raw = (Json.mkObj [("order", toJson order), ("report", prior)]).compress ∧
        ((prior == Json.null) = true ∨
          ∃ ref reply u v, ∃ result : Confirmed claim,
            checkReport claim order.directory prior = .ok ref ∧
            outcome = .confirmed reply ∧ checkReport claim order.directory reply = .ok ref ∧
            observe claim registry ref u = .ok result v ∧ encode result.retained = .ok reply ∧
            ∃ x y, PublicationEvidence.capture registry.nix registry.client
              ⟨registry.destination, (Handoff.answer result).tag, registry.storeDir⟩
              #[claim.root] (some result.retained.original) x = .ok result.retained.observation y) := by
  obtain ⟨echo, agreed, checked, claim, selected, dest, dir, ran⟩ := served opened accepted valid
  rw [action] at ran
  unfold run at ran
  obtain ⟨answer, _, step, ran⟩ := EST.bind_ok.mp ran
  unfold localStep at step
  obtain ⟨_, saved, _, _, ⟨i, j, raw, prior, read, parsed, canonical, marker⟩, step⟩ :=
    withOrder_action step
  refine ⟨echo, agreed, checked, claim, selected, dest, dir, i, j, raw, prior,
    read, parsed, canonical, ?_⟩
  rcases marker with ⟨pending, _⟩ | ⟨ref, pinned, rfl⟩
  · exact .inl pending
  right
  simp only at step
  obtain ⟨_, _, probed, rest⟩ := EST.bind_ok.mp step
  obtain (⟨_, impossible⟩ | ⟨ref', _, result, reply, same, observed, encoded, rfl⟩) :=
    probe_returns probed
  · contradiction
  have eq : ref = ref' := by simpa using same
  subst ref'
  obtain ⟨returned, _, validated, rest⟩ := EST.bind_ok.mp rest
  split at rest
  case isFalse => cases rest
  rename_i same
  have eq : ref = returned := by simpa using same
  subst returned
  cases rest
  cases ran
  refine ⟨ref, reply, _, _, result, pinned, rfl, except_ok validated, observed, encoded, ?_⟩
  obtain ⟨_, _, _, _, _, seen, tag⟩ := Handoff.observe_active observed
  rw [tag, ← result.roots]
  exact (Handoff.active_capture seen).2

/-- A confirmation of a supplied reference by this provisioned call went
through an actual observation in that registry. The report comes from the
new capture even when the receiver already has a saved confirmation.
Delivery can outlive this observation and the root can be released. -/
public theorem openCallWith_observe
    (opened : openCallWith order registry transfer a = .ok call b)
    (action : q.action = .observe reference)
    (accepted : call q s = .ok ⟨echoed, .confirmed report⟩ t) :
    echoed = q ∧ (q.order == order) = true ∧ q.check.isOk = true ∧
    ∃ claim, order.check = .ok claim ∧ registry.destination = claim.destination ∧
      registry.directory.toString = order.directory ∧
      ∃ u v, ∃ result : Confirmed claim, observe claim registry reference u = .ok result v ∧
        encode result.retained = .ok report ∧
        ∃ m n tag, registry.matchesReference claim.key reference.toUTF8 #[claim.root] u = .ok true m ∧
          Handoff.Tagged m tag n ∧ registry.observeReference reference.toUTF8 tag n =
            .ok (.retained result.retained) v ∧ (Handoff.answer result).tag = tag ∧
          ∃ x y, PublicationEvidence.capture registry.nix registry.client
            ⟨registry.destination, tag, registry.storeDir⟩ result.retained.observation.roots
            (some result.retained.original) x = .ok result.retained.observation y := by
  obtain ⟨echo, agreed, valid, claim, selected, dest, dir, ran⟩ := served opened accepted (by simp)
  rw [action] at ran
  unfold run at ran
  obtain ⟨answer, _, step, ran⟩ := EST.bind_ok.mp ran
  cases answer with
  | none => cases ran
  | some value =>
    cases ran
    obtain ⟨u, v, result, observed, encoded⟩ := local_observe step
    obtain ⟨m, n, tag, matched, generated, current, label⟩ := Handoff.observe_active observed
    obtain ⟨_, capture⟩ := Handoff.active_capture current
    exact ⟨echo, agreed, valid, claim, selected, dest, dir, u, v, result, observed,
      encoded, m, n, tag, matched, generated, current, label, capture⟩

/-- The configured cache receiver uses the same observation rule. -/
public theorem openCall_observe
    (opened : openCall order registry origin a = .ok call b)
    (action : q.action = .observe reference)
    (accepted : call q s = .ok ⟨echoed, .confirmed report⟩ t) :
    echoed = q ∧ (q.order == order) = true ∧ q.check.isOk = true ∧
    ∃ claim, order.check = .ok claim ∧ registry.destination = claim.destination ∧
      registry.directory.toString = order.directory ∧
      ∃ u v, ∃ result : Confirmed claim, observe claim registry reference u = .ok result v ∧
        encode result.retained = .ok report ∧
        ∃ m n tag, registry.matchesReference claim.key reference.toUTF8 #[claim.root] u = .ok true m ∧
          Handoff.Tagged m tag n ∧ registry.observeReference reference.toUTF8 tag n =
            .ok (.retained result.retained) v ∧ (Handoff.answer result).tag = tag ∧
          ∃ x y, PublicationEvidence.capture registry.nix registry.client
            ⟨registry.destination, tag, registry.storeDir⟩ result.retained.observation.roots
            (some result.retained.original) x = .ok result.retained.observation y := by
  exact openCallWith_observe opened action accepted

/-- The configured cache route checks the advertisement and trust before
copying the selected path. A successful copy may reuse every local path. -/
public theorem cacheTransfer_iff {nix : System.FilePath} {destination : Nix.Client}
    {scope : PublicationEvidence.Scope} {root : PublicationEvidence.Artifact}
    {expected : PublicationEvidence.Table} :
    cacheTransfer nix origin destination scope root expected s = .ok () t ↔
      ∃ u, PublicationEvidence.checkAdvertisement nix origin scope #[root] expected s = .ok () u ∧
        origin.copyTo nix destination root.path u = .ok () t := by
  unfold cacheTransfer
  constructor
  · intro ok
    obtain ⟨_, u, advertised, copied⟩ := EST.bind_ok.mp ok
    exact ⟨u, advertised, copied⟩
  · rintro ⟨u, advertised, copied⟩
    exact EST.bind_ok.mpr ⟨(), u, advertised, copied⟩

/-- A local hit or the complete installation sequence. Following a miss
the receiver checks its own store before reconsidering the order under
the delivery lock. A concurrent installation can supply the report. -/
public def Installation (order : Order) (claim : Claim) (registry : Registry)
    (transfer : Transfer) (report : Json) (s t : World) : Prop :=
  localStep order claim registry none none s = .ok (some report) t ∨
    ∃ a b c d tag evidence,
      localStep order claim registry none none s = .ok none a ∧
      Handoff.Tagged a tag b ∧
      transfer ⟨claim.reference, tag, registry.storeDir⟩ claim.root claim.table b = .ok () c ∧
      PublicationEvidence.capture registry.nix registry.client
        ⟨registry.destination, tag, registry.storeDir⟩ #[claim.root] (some claim.table) c =
          .ok evidence d ∧
      localStep order claim registry none (some evidence) d = .ok (some report) t

/-- The transfer cannot supply the receipt for the receiving registry.
Every newly staged candidate follows a successful transfer action and
a fresh local capture against the provisioned worker's full table. -/
public theorem openCallWith_install
    (opened : openCallWith order registry transfer a = .ok call b)
    (action : q.action = .install)
    (accepted : call q s = .ok ⟨echoed, .confirmed report⟩ t) :
    echoed = q ∧ (q.order == order) = true ∧ q.check.isOk = true ∧
    ∃ claim, order.check = .ok claim ∧ registry.destination = claim.destination ∧
      registry.directory.toString = order.directory ∧
      Installation order claim registry transfer report s t := by
  obtain ⟨echo, agreed, valid, claim, selected, dest, dir, ran⟩ := served opened accepted (by simp)
  refine ⟨echo, agreed, valid, claim, selected, dest, dir, ?_⟩
  rw [action] at ran
  unfold run at ran
  obtain ⟨prior, _, first, ran⟩ := EST.bind_ok.mp ran
  cases prior with
  | some => cases ran; exact .inl first
  | none =>
    obtain ⟨tag, _, generated, ran⟩ := EST.bind_ok.mp ran
    obtain ⟨evidence, _, received, ran⟩ := EST.bind_ok.mp ran
    obtain ⟨next, _, second, done⟩ := EST.bind_ok.mp ran
    cases next with
    | none => cases done
    | some =>
      cases done
      unfold stage at received
      obtain ⟨_, _, copied, verified⟩ := EST.bind_ok.mp received
      exact .inr ⟨_, _, _, _, tag, evidence, first, Handoff.tag_iff.mpr generated, copied, verified, second⟩

private theorem checked_directory {expected : Option ByteArray} {result : Confirmed claim}
    {action : IO (Confirmed claim)}
    (ok : checked registry expected action s = .ok result t) :
    result.retained.handle.directory = registry.directory.toString ∧
      ∃ u, action s = .ok result u := by
  unfold checked at ok
  obtain ⟨_, u, ran, done⟩ := EST.bind_ok.mp ok
  split at done
  · rename_i valid
    cases done
    exact ⟨valid.1, _, ran⟩
  · cases done

/-- A positive report encodes a result of a registry operation for this
claim. A concurrent installation can make the probe succeed before the
receiver needs to use its own staged candidate. -/
private def FromRegistry (claim : Claim) (registry : Registry) (report : Json) : Prop :=
  ∃ result : Confirmed claim, encode result.retained = .ok report ∧
    result.retained.handle.directory = registry.directory.toString ∧
    ((∃ ref u v, observe claim registry ref u = .ok result v) ∨
      ∃ evidence u v, registry.ensure claim.key evidence none u = .ok result.retained v)

private theorem local_report {expected : Option String} {staged : Option PublicationEvidence.Receipt}
    (ok : localStep order claim registry expected staged s = .ok (some report) t) :
    FromRegistry claim registry report := by
  unfold localStep at ok
  obtain ⟨_, saved, _, _, _, step⟩ := withOrder_action ok
  simp only at step
  cases expected <;> simp only at step
  case' some =>
    split at step
    case isFalse => cases step
  all_goals
    obtain ⟨reply, _, probed, rest⟩ := EST.bind_ok.mp step
    cases reply with
    | some value =>
      have eq := saved_result rest
      obtain (⟨bad, _⟩ | ⟨ref, _, result, json, _, observed, emitted, same⟩) := probe_returns probed
      · contradiction
      cases same
      have directory : result.retained.handle.directory = registry.directory.toString := by
        unfold observe at observed
        exact (checked_directory observed).1
      exact ⟨result, eq ▸ emitted, directory, .inl ⟨_, _, _, observed⟩⟩
    | none =>
      cases staged with
      | none => cases rest
      | some evidence =>
        obtain ⟨result, _, installed, rest⟩ := EST.bind_ok.mp rest
        obtain ⟨value, _, encoded, rest⟩ := EST.bind_ok.mp rest
        have eq := saved_result rest
        unfold IO.ofExcept at encoded
        cases he : encode result.retained <;> rw [he] at encoded <;> cases encoded
        obtain ⟨directory, _, confirmed⟩ := checked_directory installed
        refine ⟨result, eq ▸ he, directory, .inr ?_⟩
        obtain ⟨_, _, assured, reply⟩ := EST.bind_ok.mp confirmed
        unfold confirm at reply
        split at reply <;> cases reply
        exact ⟨_, _, _, assured⟩

private theorem run_report {action : Action}
    (ok : run order claim registry transfer action s = .ok (.confirmed report) t) :
    FromRegistry claim registry report := by
  unfold run at ok
  obtain ⟨reply, _, first, next⟩ := EST.bind_ok.mp ok
  cases reply with
  | some => cases next; exact local_report first
  | none =>
    cases action
    case probe | observe => cases next
    case install =>
      obtain ⟨_, _, _, next⟩ := EST.bind_ok.mp next
      obtain ⟨_, _, _, next⟩ := EST.bind_ok.mp next
      obtain ⟨reply, _, second, done⟩ := EST.bind_ok.mp next
      cases reply <;> cases done
      exact local_report second

/-- Regardless of phase or transfer route, a positive reply encodes
a confirmation from this registry. Its exact observation comes from
a receiving Nix capture. Another caller can have installed the pin.
Delivery can outlive the observation and the root can be released. -/
public theorem openCallWith_confirmed
    (opened : openCallWith order registry transfer a = .ok call b)
    (accepted : call q s = .ok ⟨echoed, .confirmed report⟩ t) :
    echoed = q ∧ (q.order == order) = true ∧ q.check.isOk = true ∧
    ∃ claim, order.check = .ok claim ∧ registry.destination = claim.destination ∧
      registry.directory.toString = order.directory ∧
      ∃ result : Confirmed claim, encode result.retained = .ok report ∧
        result.retained.handle.directory = registry.directory.toString ∧
        ((∃ ref u v, observe claim registry ref u = .ok result v) ∨
          ∃ evidence u v, registry.ensure claim.key evidence none u = .ok result.retained v) ∧
        ∃ x y, PublicationEvidence.capture registry.nix registry.client
          ⟨registry.destination, (Handoff.answer result).tag, registry.storeDir⟩
          #[claim.root] (some result.retained.original) x = .ok result.retained.observation y := by
  obtain ⟨echo, agreed, valid, claim, selected, dest, dir, ran⟩ := served opened accepted (by simp)
  obtain ⟨result, encoded, directory, source⟩ := run_report ran
  refine ⟨echo, agreed, valid, claim, selected, dest, dir, result, encoded, directory, source, ?_⟩
  rw [← result.roots]
  rcases source with ⟨_, _, _, observed⟩ | ⟨_, _, _, installed⟩
  · obtain ⟨_, _, _, _, _, seen, tag⟩ := Handoff.observe_active observed
    rw [tag]
    exact (Handoff.active_capture seen).2
  · obtain ⟨x, y, capture⟩ := Handoff.ensure_capture installed
    have eq := congrArg PublicationEvidence.Scope.observation (PublicationEvidence.capture_result capture).1
    change (Handoff.answer result).tag = _ at eq
    rw [eq]
    exact ⟨x, y, capture⟩

private theorem different_tail {α β : Type}
    {x : EST IO.Error IO.RealWorld α} {f g : α → EST IO.Error IO.RealWorld β}
    (h : (x >>= f) s ≠ (x >>= g) s) : ∃ v u, x s = .ok v u ∧ f v u ≠ g v u := by
  rw [EST.bind_apply, EST.bind_apply] at h
  cases seen : x s <;> rw [seen] at h
  · exact ⟨_, _, rfl, h⟩
  · exact (h rfl).elim

private theorem different_head {α β : Type}
    {x y : EST IO.Error IO.RealWorld α} {f : α → EST IO.Error IO.RealWorld β}
    (h : (x >>= f) s ≠ (y >>= f) s) : x s ≠ y s := by
  intro eq
  apply h
  rw [EST.bind_apply, EST.bind_apply, eq]

private theorem missed
    (h : localStep order claim registry none none s = .ok none t) :
    ∃ x y, probe claim registry none x = .ok none y := by
  unfold localStep at h
  obtain ⟨_, _, _, _, _, step⟩ := withOrder_action h
  simp only at step
  obtain ⟨reply, _, probed, rest⟩ := EST.bind_ok.mp step
  cases reply with
  | none =>
    obtain (⟨_, known⟩ | ⟨_, _, _, _, _, _, _, bad⟩) := probe_returns probed
    · rw [known] at probed
      exact ⟨_, _, probed⟩
    · contradiction
  | some =>
    obtain ⟨_, _, _, rest⟩ := EST.bind_ok.mp rest
    split at rest
    case isFalse => cases rest
    split at rest
    · obtain ⟨_, _, _, rest⟩ := EST.bind_ok.mp rest
      cases rest
    · cases rest

variable {other : Transfer} {peer : Call} {c d : World}

/-- At one input world a change of route can affect even an error only
on a checked installation after a local miss. The differing actions take
the same worker reference, observation tag, store directory, root and
complete metadata. Worlds for separate physical runs need not agree. -/
public theorem openCallWith_difference
    (opened : openCallWith order registry transfer a = .ok call b)
    (also : openCallWith order registry other c = .ok peer d)
    (different : call q s ≠ peer q s) :
    (q.order == order) = true ∧ q.check.isOk = true ∧ q.action = .install ∧
      ∃ claim u tag v, order.check = .ok claim ∧
        (∃ x y, probe claim registry none x = .ok none y) ∧
        Handoff.Tagged u tag v ∧
        transfer ⟨claim.reference, tag, registry.storeDir⟩ claim.root claim.table v ≠
          other ⟨claim.reference, tag, registry.storeDir⟩ claim.root claim.table v := by
  unfold openCallWith at opened also
  obtain ⟨claim, _, selected, opened⟩ := EST.bind_ok.mp opened
  obtain ⟨alt, _, checked, also⟩ := EST.bind_ok.mp also
  unfold IO.ofExcept at selected checked
  cases he : order.check <;> rw [he] at selected checked <;> cases selected
  cases checked
  split at opened
  case isFalse => cases opened
  rename_i bound
  simp only [bound] at also
  obtain ⟨_, _, _, opened⟩ := EST.bind_ok.mp opened
  obtain ⟨_, _, _, also⟩ := EST.bind_ok.mp also
  cases opened
  cases also
  simp only at different
  split at different
  case isFalse => exact (different rfl).elim
  rename_i agreed
  cases valid : q.check <;> rw [valid] at different
  case error => exact (different rfl).elim
  have ran := different_head different
  unfold run at ran
  cases act : q.action <;> rw [act] at ran
  case probe | observe => exact (ran rfl).elim
  obtain ⟨reply, _, first, ran⟩ := different_tail ran
  cases reply
  case some => exact (ran rfl).elim
  obtain ⟨tag, _, generated, ran⟩ := different_tail ran
  have staged := different_head ran
  unfold stage at staged
  exact ⟨agreed, rfl, rfl, _, _, _, _, rfl, missed first, Handoff.tag_iff.mpr generated,
    different_head staged⟩

/-- Two successful confirmations for the same order and request agree
on the subject and every durable metadata entry, even across different
registries and IO worlds. The opaque receiving references and observation
tags may differ. No assertion about current availability follows. -/
public theorem openCallWith_agree {remote : Registry} {x y : World}
    {reply : Json} {echo : Request}
    (opened : openCallWith order registry transfer a = .ok call b)
    (also : openCallWith order remote other c = .ok peer d)
    (accepted : call q s = .ok ⟨echoed, .confirmed report⟩ t)
    (returned : peer q x = .ok ⟨echo, .confirmed reply⟩ y) :
    echoed = q ∧ echo = q ∧ ∃ claim, order.check = .ok claim ∧
      ∃ left right : Confirmed claim,
        encode left.retained = .ok report ∧ encode right.retained = .ok reply ∧
        (Handoff.answer left).subject = (Handoff.answer right).subject ∧
        ∀ path : String, left.retained.original[path]? = right.retained.original[path]? ∧
          left.retained.observation.table[path]? = right.retained.observation.table[path]? := by
  obtain ⟨eq, _, _, claim, selected, _, dir, left, l, ld, _⟩ :=
    openCallWith_confirmed opened accepted
  obtain ⟨eq', _, _, alt, checked, _, loc, right, r, rd, _⟩ :=
    openCallWith_confirmed also returned
  cases Except.ok.inj (selected.symm.trans checked)
  refine ⟨eq, eq', claim, selected, left, right, l, r, ?_, ?_⟩
  · simp only [Handoff.answer, left.key, right.key, left.destination, right.destination,
      left.roots, right.roots, ld, rd, dir, loc, Handoff.Subject.mk.injEq, true_and]
    exact funext fun path => (left.metadata_eq path).symm.trans (right.metadata_eq path)
  · intro path
    rw [left.retained.metadata_eq, right.retained.metadata_eq, ← left.metadata_eq,
      ← right.metadata_eq]
    exact ⟨rfl, rfl⟩

end Hydra.Store.NamedReceipt.Receiver
