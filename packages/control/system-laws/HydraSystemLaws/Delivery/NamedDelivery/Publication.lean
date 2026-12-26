module

import Std.Data.TreeMap.Raw.Lemmas
public import HydraDeliveryNix.Store.NamedReceipt.Receiver
public import HydraDeliveryNix.NamedRetention
public import HydraQueue.NamedRealizationConsumer
public import HydraStoreNixLaws.NamedReceipt
public import HydraStoreNixLaws.Retention
public import HydraDelivery.NamedDelivery.Publication
public import HydraDeliveryNix.NamedDelivery.Publication.Managed
public import HydraDeliveryNixLaws.NamedDelivery.Listener
public import HydraDeliveryFiles.NamedDelivery.Acknowledgement
public import HydraDeliveryFiles.NamedDelivery.Files
public import HydraDeliveryFiles.NamedDelivery.Publication.Subscriber
public import HydraDeliveryLaws.Protocol.NamedDelivery
public import HydraSystemLaws.Store.PublicationRefinement
public import HydraSystemLaws.Store.PublicationRefinement.Joint
public import HydraDeliverySession.Protocol.NamedDelivery
public import HydraAdmissionLaws.LiveAdmission
public import HydraFoundationProof.WP
import HydraStoreLaws.Realization
import all HydraDeliveryFiles.NamedDelivery.Acknowledgement
import all HydraDeliveryFiles.NamedDelivery.Publication.Subscriber
import all HydraDeliveryNix.NamedDelivery.Publication.Managed
import all HydraDeliveryNix.Store.NamedReceipt.Receiver
import all HydraSystemLaws.Store.PublicationRefinement
import all HydraDelivery.NamedDelivery.Publication

namespace Hydra.Store.NamedReceipt.Receiver

open Lean Retention Controller.NamedDelivery PublicationEvidence PublicationRefinement
open Hydra.WP Std.WP

section

variable {order : Order} {claim : Claim} {registry : Retention.Registry} {origin : Nix.Client}
  {s t : World} {reference : String} {report : Json}

private def ReadMarker (order : Order) (claim : Claim) (registry : Registry)
    (saved : Option String) : Prop :=
  ∃ u v raw prior,
    IO.FS.readFile (registry.directory / (claim.key ++ ".delivery.json")) u = .ok raw v ∧
    (Json.parse raw >>= (·.getObjVal? "report")) = .ok prior ∧
    raw = record order prior ∧
    ((prior == Json.null) = true ∧ saved = none ∨
     ∃ ref, checkReport claim order.directory prior = .ok ref ∧ saved = some ref)

private theorem parse_order_report {raw : String} {stored : OrderRecord}
    (hp : (Json.parse raw >>= fromJson? (α := OrderRecord)) = .ok stored) :
    (Json.parse raw >>= (·.getObjVal? "report")) = .ok stored.report := by
  cases hRaw : Json.parse raw with
  | error => simp [hRaw, Bind.bind, Except.bind] at hp
  | ok doc =>
    simp only [hRaw, bind, Except.bind] at hp ⊢
    cases doc <;> simp [fromJson?, Hydra.Config.decodeObj, Json.getObj?, Bind.bind, Except.bind] at hp
    rename_i fields
    simp only [Hydra.Config.field, Hydra.Config.fieldWith, Hydra.Config.Validate.toExceptString, Hydra.Config.Validate.toExcept,
      Hydra.Config.Validate.ofExcept, Hydra.Config.Validate.mapErrors, Functor.map, Hydra.Config.Validate.map, Seq.seq,
      Hydra.Config.Validate.seq, Hydra.Config.Validate.fail, pure, Except.pure, Std.TreeMap.Raw.get?_eq_getElem?] at hp
    cases hOrd : fields["order"]? <;> cases hRep : fields["report"]? <;> simp [hOrd, hRep] at hp
    · split at hp <;> simp at hp; split at * <;> simp_all
    · split at hp <;> simp at hp
      rcases hp with rfl; simp [Json.getObjVal?, pure, Except.pure, Std.TreeMap.Raw.get?_eq_getElem?, hRep]
      repeat (split at * <;> simp_all [fromJson?])
      subst_vars; rfl

private theorem withOrder_action {α : Type} {act : System.FilePath → Option String → IO α} {x : α}
    (h : withOrder order claim registry false act s = .ok x t) :
    ∃ path saved u v, ReadMarker order claim registry saved ∧ act path saved u = .ok x v := by
  apply Triple.of_ok h; unfold withOrder; simp only [EarlyReturn.runK, EarlyReturnT.return, ExceptT.run]
  set_option experimental.vcgen true in vcgen <;> simp_all [Pure.pure]
  all_goals
    obtain ⟨rfl, rfl⟩ := EIO.pure_ok (by assumption : (pure (Except.ok _) : IO _) _ = .ok (_ : Except α α) _)
    obtain ⟨rfl, rfl⟩ := EIO.pure_ok (by assumption : (pure _ : IO _) _ = .ok x t); subst_vars
  · exact ⟨_, none, ⟨_, _, _, _, ‹IO.FS.readFile _ _ = _›, parse_order_report ‹_ = Except.ok stored›, rfl, .inl ⟨‹_ == Json.null›, rfl⟩⟩, _, _, ‹act _ none _ = _›⟩
  · exact ⟨_, some _, ⟨_, _, _, _, ‹IO.FS.readFile _ _ = _›, parse_order_report ‹_ = Except.ok stored›, rfl, .inr ⟨_, ‹checkReport claim _ _ = _›, rfl⟩⟩, _, _, ‹act _ _ _ = _›⟩

@[spec]
private theorem Spec.withOrder {α : Type} (order : Order) (claim : Claim) (registry : Registry)
    (act : System.FilePath → Option String → IO α)
    (post : α → World → Prop) (eposts : IO.Error → World → Prop) :
    Triple (Receiver.withOrder order claim registry false act)
      (fun s =>
        (∀ path saved u, ReadMarker order claim registry saved →
          wp (act path saved)
            (fun x _ => ∀ t, Receiver.withOrder order claim registry false act s = .ok x t → post x t)
            (fun _ _ => True) u) ∧
        (∀ e t, Receiver.withOrder order claim registry false act s = .error e t → eposts e t))
      post eposts := by
  refine Triple.intro fun s ⟨hok, herr⟩ => ?_; rw [EIO.wp_apply_eq]
  cases hw : Receiver.withOrder order claim registry false act s with
  | error e t => exact herr e t hw
  | ok x t => obtain ⟨path, saved, u, _, hread, hact⟩ := withOrder_action hw; have hwp := hok path saved u hread; rw [EIO.wp_apply_eq, hact] at hwp; exact hwp t hw

@[spec]
private theorem Spec.probe (claim : Claim) (registry : Registry) (known : Option String)
    (post : Option Json → World → Prop) (eposts : IO.Error → World → Prop) :
    Triple (Receiver.probe claim registry known)
      (fun s =>
        (∀ t, known = none → Receiver.probe claim registry known s = .ok none t → post none t) ∧
        (∀ report t ref u result, known.all (· == ref) = true →
          observe claim registry ref u = .ok result t →
          encode result.retained = .ok report → post (some report) t) ∧
        (∀ e t, Receiver.probe claim registry known s = .error e t → eposts e t))
      post eposts := by
  refine Triple.intro fun s ⟨hnone, hsome, herr⟩ => ?_; rw [EIO.wp_apply_eq]
  cases hp : Receiver.probe claim registry known s with
  | error e t => exact herr e t hp
  | ok reply t =>
    rcases probe_returns hp with ⟨rfl, hk⟩ | ⟨ref, u, result, report, hk, hobs, henc, rfl⟩
    · exact hnone t hk hp
    · exact hsome report t ref u result hk hobs henc

private theorem local_observe_ref {sv : Option String} {r : String} {u v : World}
    {res : Confirmed claim}
    (h1 : Option.all (fun x => x == reference) sv = true)
    (_ : observe claim registry r u = .ok res v)
    (h2 : Option.all (fun x => x == r) (sv <|> some reference) = true) :
    r = reference := by
  cases sv <;> simp_all [beq_iff_eq]

private theorem local_observe {targetRef : String}
    (h : localStep order claim registry (some targetRef) none s = .ok (some report) t) :
    ∃ u v result, observe claim registry targetRef u = .ok result v ∧ encode result.retained = .ok report := by
  apply Triple.of_ok h; unfold localStep; set_option experimental.vcgen true in vcgen
  all_goals try (subst_vars; cases ‹none = some _›)
  all_goals dsimp only [known] at *; have hs := local_observe_ref ‹Option.all (fun x => x == targetRef) _ = true› ‹observe _ _ _ _ = _› ‹Option.all (fun x => x == _) (_ <|> some targetRef) = true›; cases ‹_ = t›; cases ‹_ = some _›; rw [hs] at ‹observe _ _ _ _ = _›; exact ⟨_, _, _, by assumption, ‹encode _ = _›⟩

variable {call : Call} {a b : World} {q echoed : Request} {transfer : Transfer}

private theorem openCallWith_ok
    (opened : openCallWith order registry transfer a = .ok call b) :
    ∃ claim, order.check = .ok claim ∧ registry.destination = claim.destination ∧
      registry.directory.toString = order.directory ∧
      call = (fun req =>
        if req.order == order then
          match req.check with
          | .ok _ => do
            let outcome ← run order claim registry transfer req.action
            pure ⟨req, outcome⟩
          | _ => pure ⟨req, .refused⟩
        else
          pure ⟨req, .refused⟩) := by
  apply Triple.of_ok opened; unfold openCallWith; set_option experimental.vcgen true in vcgen
  rename_i claim hchk hbound _ _ _ hcall _; simp only [Bool.and_eq_true, beq_iff_eq] at hbound
  exact ⟨claim, hchk, hbound.1, hbound.2, hcall.symm⟩

private theorem served {outcome : Outcome}
    (opened : openCallWith order registry transfer a = .ok call b)
    (accepted : call q s = .ok ⟨echoed, outcome⟩ t) (valid : outcome ≠ .refused) :
    echoed = q ∧ (q.order == order) = true ∧ q.check.isOk = true ∧
    ∃ claim, order.check = .ok claim ∧ registry.destination = claim.destination ∧
      registry.directory.toString = order.directory ∧
      run order claim registry transfer q.action s = .ok outcome t := by
  obtain ⟨claim, selected, dest, dir, hcall⟩ := openCallWith_ok opened; rw [hcall] at accepted
  have ⟨_, horder, hchk, heq, hrun⟩ : ∃ (_ : Unit), (q.order == order) = true ∧
      q.check.isOk = true ∧ echoed = q ∧ run order claim registry transfer q.action s = .ok outcome t := by
    apply Triple.of_ok accepted; set_option experimental.vcgen true in vcgen
    all_goals obtain ⟨h1, h2⟩ := Reply.mk.inj ‹Reply.mk _ _ = Reply.mk _ _›; cases h1; cases h2
    all_goals try exact absurd rfl valid
    cases ‹_ = t›; exact ⟨(), ‹(q.order == order) = true›, by rw [‹q.check = Except.ok _›]; rfl, rfl, ‹run _ _ _ _ _ _ = _›⟩
  exact ⟨heq, horder, hchk, claim, selected, dest, dir, hrun⟩

/-- A confirmation of a supplied reference by this provisioned call went
through an actual observation in that registry. The report comes from the
new capture even when the receiver already has a saved confirmation.
Delivery can outlive this observation and the root can be released. -/
public theorem openCallWith_observe (opened : openCallWith order registry transfer a = .ok call b)
    (action : q.action = .observe reference) (accepted : call q s = .ok ⟨echoed, .confirmed report⟩ t) :
    echoed = q ∧ (q.order == order) = true ∧ q.check.isOk = true ∧
    ∃ claim, order.check = .ok claim ∧ registry.destination = claim.destination ∧ registry.directory.toString = order.directory ∧
      ∃ u v, ∃ result : Confirmed claim, observe claim registry reference u = .ok result v ∧ encode result.retained = .ok report ∧
        ∃ m n tag, registry.matchesReference claim.key reference.toUTF8 #[claim.root] u = .ok true m ∧
          Handoff.Tagged m tag n ∧ registry.observeReference reference.toUTF8 tag n = .ok (.retained result.retained) v ∧ (Handoff.answer result).tag = tag ∧
          ∃ x y, PublicationEvidence.capture registry.nix registry.client ⟨registry.destination, tag, registry.storeDir⟩
            result.retained.observation.roots (some result.retained.original) x = .ok result.retained.observation y := by
  obtain ⟨echo, agreed, valid, claim, selected, dest, dir, ran⟩ := served opened accepted (by simp); rw [action] at ran
  have ⟨_, step⟩ : ∃ b, localStep order claim registry (some reference) none s = .ok (some report) b := by
    apply Triple.of_ok ran; unfold run; set_option experimental.vcgen true in vcgen
    all_goals try (rw [action] at *; cases ‹Outcome.refused = _›)
    cases ‹Outcome.confirmed _ = Outcome.confirmed _›; cases ‹_ = some _›; rw [action] at *; exact ⟨_, ‹localStep _ _ _ _ _ _ = _›⟩
  obtain ⟨u, v, result, observed, encoded⟩ := local_observe step; obtain ⟨m, n, tag, matched, generated, current, label⟩ := Handoff.observe_active observed
  exact ⟨echo, agreed, valid, claim, selected, dest, dir, u, v, result, observed, encoded, m, n, tag, matched, generated, current, label, (Handoff.active_capture current).2⟩

/-- The configured cache route checks the advertisement and trust before
copying the selected path. A successful copy may reuse every local path. -/
private theorem cacheTransfer_iff {nix : System.FilePath} {destination : Nix.Client}
    {scope : PublicationEvidence.Scope} {root : PublicationEvidence.Artifact}
    {expected : PublicationEvidence.Table} :
    cacheTransfer nix origin destination scope root expected s = .ok () t ↔
      ∃ u, PublicationEvidence.checkAdvertisement nix origin scope #[root] expected s = .ok () u ∧
        origin.copyTo nix destination root.path u = .ok () t := by
  unfold cacheTransfer cacheTransferRoots
  simp only [← Array.forIn_toList, List.forIn_cons, List.forIn_nil, bind_assoc, pure_bind]
  refine ⟨fun ok => ?_, fun ⟨u, advertised, copied⟩ => ?_⟩
  · obtain ⟨_, u, advertised, rest⟩ := EIO.bind_ok ok
    obtain ⟨_, v, copied, done⟩ := EIO.bind_ok rest
    obtain ⟨_, rfl⟩ := EIO.pure_ok done
    exact ⟨u, advertised, copied⟩
  · rw [EIO.bind_of_ok _ advertised, EIO.bind_of_ok _ copied]
    exact EIO.pure_eq _ _

/-- A local hit or the complete installation sequence. Following a miss
the receiver checks its own store before reconsidering the order under
the delivery lock. A concurrent installation can supply the report. -/
private def Installation (order : Order) (claim : Claim) (registry : Registry)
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
private theorem openCallWith_install
    (opened : openCallWith order registry transfer a = .ok call b)
    (action : q.action = .install)
    (accepted : call q s = .ok ⟨echoed, .confirmed report⟩ t) :
    echoed = q ∧ (q.order == order) = true ∧ q.check.isOk = true ∧
    ∃ claim, order.check = .ok claim ∧ registry.destination = claim.destination ∧
      registry.directory.toString = order.directory ∧
      Installation order claim registry transfer report s t := by
  obtain ⟨echo, agreed, valid, claim, selected, dest, dir, ran⟩ := served opened accepted (by simp)
  refine ⟨echo, agreed, valid, claim, selected, dest, dir, ?_⟩; rw [action] at ran; apply Triple.of_ok ran; unfold run stage stageRoots; simp only [Claim.toRoots_reference, Claim.toRoots_roots, Claim.toRoots_table]; set_option experimental.vcgen true in vcgen
  · cases ‹Outcome.confirmed _ = Outcome.confirmed _›; cases ‹_ = some _›; cases ‹_ = t›; exact .inl (by rw [action] at *; exact ‹_›)
  all_goals try (rw [action] at *; cases ‹Outcome.refused = _›)
  · cases ‹Outcome.confirmed _ = Outcome.confirmed _›; cases ‹_ = some _›; cases ‹_ = t›
    have hrep : report = none := by
      have : ∀ {x y : Option Json}, x = y → (∀ r, y = some r → False) → x = none := fun {_ y} h g => match y, h, g with | none, h, _ => h | some r, _, g => absurd rfl (g r)
      exact this (by assumption) (by assumption)
    refine .inr ⟨_, _, _, _, _, _, ?_, Handoff.tag_iff.mpr ‹freshTag _ = _›, ‹transfer _ _ _ _ = _›, ‹PublicationEvidence.capture _ _ _ _ _ _ = _›, ‹localStep _ _ _ none (some _) _ = _›⟩
    rw [← hrep]; exact (by assumption)

private theorem checked_directory {expected : Option ByteArray} {result : Confirmed claim}
    {action : IO (Confirmed claim)}
    (ok : checked registry expected action s = .ok result t) :
    result.retained.handle.directory = registry.directory.toString ∧
      ∃ u, action s = .ok result u := by
  apply Triple.of_ok ok; unfold checked; set_option experimental.vcgen true in vcgen <;> subst_vars
  · exact (by assumption : _ ∧ _).1
  · exact ⟨_, by assumption⟩

/-- A positive report encodes a result of a registry operation for this
claim. A concurrent installation can make the probe succeed before the
receiver needs to use its own staged candidate. -/
private def FromRegistry (claim : Claim) (registry : Registry) (report : Json) : Prop :=
  ∃ result : Confirmed claim, encode result.retained = .ok report ∧
    result.retained.handle.directory = registry.directory.toString ∧
    ((∃ ref u v, observe claim registry ref u = .ok result v) ∨
      ∃ evidence u v, registry.ensure claim.key evidence none u = .ok result.retained v)

private theorem confirm_ensure {evidence : PublicationEvidence.Receipt} {res : Confirmed claim}
    (ok : (registry.ensure claim.key evidence >>= confirm claim) s = .ok res t) :
    ∃ v, registry.ensure claim.key evidence none s = .ok res.retained v := by
  apply Triple.of_ok ok; unfold confirm; set_option experimental.vcgen true in vcgen
  cases ‹_ = t›; cases ‹_ = res›; exact ⟨_, ‹Registry.ensure _ _ _ _ _ = _›⟩

private theorem local_report {expected : Option String} {staged : Option PublicationEvidence.Receipt}
    (ok : localStep order claim registry expected staged s = .ok (some report) t) :
    FromRegistry claim registry report := by
  apply Triple.of_ok ok; unfold localStep; set_option experimental.vcgen true in vcgen <;> simp_all
  all_goals first
    | (have hobs := ‹observe _ _ _ _ = _›; exact ⟨_, ‹encode _ = _›, by unfold observe at hobs; exact (checked_directory hobs).1, .inl ⟨_, _, _, hobs⟩⟩)
    | (obtain ⟨dir, _, confirmed⟩ := checked_directory ‹checked _ _ _ _ = _›; obtain ⟨_, ensured⟩ := confirm_ensure confirmed; exact ⟨_, ‹encode _ = _›, dir, .inr ⟨_, _, _, ensured⟩⟩)

private theorem run_report {action : Action}
    (ok : run order claim registry transfer action s = .ok (.confirmed report) t) :
    FromRegistry claim registry report := by
  apply Triple.of_ok ok; unfold run; set_option experimental.vcgen true in vcgen
  · cases ‹Outcome.confirmed _ = Outcome.confirmed _›; cases ‹_ = some _›; exact local_report ‹localStep _ _ _ _ _ _ = _›
  all_goals try cases ‹Outcome.need = _›
  all_goals try cases ‹Outcome.refused = _›
  cases ‹Outcome.confirmed _ = Outcome.confirmed _›; cases ‹_ = some _›; exact local_report ‹localStep _ _ _ _ _ _ = _›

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
  refine ⟨echo, agreed, valid, claim, selected, dest, dir, result, encoded, directory, source, ?_⟩; rw [← result.roots]
  rcases source with ⟨_, _, _, observed⟩ | ⟨_, _, _, installed⟩
  · obtain ⟨_, _, _, _, _, seen, tag⟩ := Handoff.observe_active observed; rw [tag]; exact (Handoff.active_capture seen).2
  · obtain ⟨x, y, capture⟩ := Handoff.ensure_capture installed; have eq := congrArg PublicationEvidence.Scope.observation (PublicationEvidence.capture_result capture).1
    change (Handoff.answer result).tag = _ at eq; rw [eq]; exact ⟨x, y, capture⟩

variable {other : Transfer} {peer : Call} {c d : World}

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
  obtain ⟨eq, _, _, claim, selected, _, dir, left, l, ld, _⟩ := openCallWith_confirmed opened accepted
  obtain ⟨eq', _, _, alt, checked, _, loc, right, r, rd, _⟩ := openCallWith_confirmed also returned
  cases Except.ok.inj (selected.symm.trans checked); refine ⟨eq, eq', claim, selected, left, right, l, r, ?_, fun path => ?_⟩
  · simp only [Handoff.answer, Handoff.answerRoots, Confirmed.toRoots, left.key, right.key,
      left.destination, right.destination, left.roots, right.roots, ld, rd, dir, loc,
      Handoff.Subject.mk.injEq, true_and]
    exact funext fun path => (left.metadata_eq path).symm.trans (right.metadata_eq path)
  · rw [left.retained.metadata_eq, right.retained.metadata_eq, ← left.metadata_eq, ← right.metadata_eq]; exact ⟨rfl, rfl⟩

/-- A local hit, or a checked advertisement and copy followed by independent
receiving verification and a second local decision. The registry may find
another installer's pin at that decision. -/
public def CacheInstallation (order : Order) (claim : Claim) (registry : Retention.Registry) (origin : Nix.Client) (report : Json) (s t : World) : Prop :=
  localStep order claim registry none none s = .ok (some report) t ∨
    ∃ a b c d e f g h tag advertised stdout, ∃ evidence : Receipt, ∃ before after out,
      localStep order claim registry none none s = .ok none a ∧ Handoff.Tagged a tag b ∧
      Query registry.nix origin ⟨claim.reference, tag, registry.storeDir⟩ #[claim.root] advertised b c ∧
      checkClosure advertised #[claim.root] = true ∧ recordedView advertised = recordedView claim.table ∧
      Command registry.nix origin #["store", "verify", "--no-contents", "--stdin"]
        (some (String.intercalate "\n" (advertised.toList.map Prod.fst) ++ "\n")) stdout c d ∧
      origin.copyTo registry.nix registry.client claim.root.path d = .ok () e ∧
      capture registry.nix registry.client ⟨registry.destination, tag, registry.storeDir⟩ #[claim.root] (some claim.table) e = .ok evidence h ∧
      Query registry.nix registry.client ⟨registry.destination, tag, registry.storeDir⟩ #[claim.root] before e f ∧
      recordedView before = recordedView claim.table ∧
      Command registry.nix registry.client #["store", "verify", "--stdin"]
        (some (String.intercalate "\n" (claim.table.toList.map Prod.fst) ++ "\n")) out f g ∧
      Query registry.nix registry.client ⟨registry.destination, tag, registry.storeDir⟩ #[claim.root] after g h ∧
      recordedView after = recordedView claim.table ∧ evidence.table.toList = claim.table.toList ∧
      localStep order claim registry none (some evidence) h = .ok (some report) t

private theorem cache_installation {claim : Claim}
    (steps : Installation order claim registry (cacheTransfer registry.nix origin registry.client)
      report s t) : CacheInstallation order claim registry origin report s t := by
  rcases steps with hit | ⟨_, _, _, _, tag, receipt, miss, generated, copied, captured, done⟩; · exact .inl hit
  obtain ⟨_, check, copy⟩ := cacheTransfer_iff.mp copied; obtain ⟨_, _, _, query, closed, ad, trust⟩ := checkAdvertisement_calls check
  obtain ⟨_, _, _, expected, _, _, _, _, _, first, left, verify, last, right⟩ := capture_calls captured
  have rows := expected claim.table rfl; have same : sameMetadata receipt.table claim.table = true := decide_eq_true rows
  have views : recordedView receipt.table = recordedView claim.table := Joint.recordedView_eq ((sameObservation_iff ..).mpr fun p => by rw [sameMetadata_lookup same])
  rw [rows] at verify
  exact .inr ⟨_, _, _, _, _, _, _, _, tag, _, _, receipt, _, _, _, miss, generated, query, closed, (Joint.recordedView_eq ad).symm,
    trust, copy, captured, first, (Joint.recordedView_eq left).trans views, verify, last, (Joint.recordedView_eq right).symm.trans views, rows, done⟩

/-- The actual confirmation verifies the same graph as the worker claim,
including on a local hit. Interpret the final registrations and acceptance
of the verified addresses in a single receiver view. A miss additionally
checks the supplying cache and stages a candidate before confirming. -/
public theorem openCall_install (opened : openCall order registry origin a = .ok call b)
    (action : q.action = .install) (accepted : call q s = .ok ⟨echoed, .confirmed report⟩ t) :
    echoed = q ∧ (q.order == order) = true ∧ q.check.isOk = true ∧
    ∃ claim, order.check = .ok claim ∧ registry.destination = claim.destination ∧ registry.directory.toString = order.directory ∧
      CacheInstallation order claim registry origin report s t ∧
      ∃ result : Confirmed claim, encode result.retained = .ok report ∧ result.retained.handle.directory = registry.directory.toString ∧
        ∃ x u v w stdout before live,
          capture registry.nix registry.client ⟨registry.destination, (Handoff.answer result).tag, registry.storeDir⟩
            #[claim.root] (some result.retained.original) x = .ok result.retained.observation w ∧
          Query registry.nix registry.client ⟨registry.destination, (Handoff.answer result).tag, registry.storeDir⟩
            #[claim.root] before x u ∧ sameObservation before result.retained.observation.table = true ∧
          Command registry.nix registry.client #["store", "verify", "--stdin"]
            (some (String.intercalate "\n" (claim.table.toList.map Prod.fst) ++ "\n")) stdout u v ∧
          Query registry.nix registry.client ⟨registry.destination, (Handoff.answer result).tag, registry.storeDir⟩
            #[claim.root] live v w ∧ recordedView live = recordedView claim.table ∧
          ∀ worker receiver : JobPublication.DestinationObservation Artifact String,
            Coherent claim.table worker.references worker.resolve worker.accepted →
            (∀ path row, live[path]? = some row → receiver.resolve path = some (row.artifact path) ∧ receiver.references (row.artifact path) = {p | p ∈ row.references}) →
            (∀ path ∈ claim.table.toList.map Prod.fst, ∀ artifact, receiver.resolve path = some artifact → artifact ∈ receiver.accepted) →
            JobPublication.Transfer worker receiver {claim.root} := by
  unfold openCall at opened; obtain ⟨echo, agreed, valid, claim, checked, dest, dir, steps⟩ := openCallWith_install opened action accepted
  obtain ⟨_, _, _, other, checked', _, _, result, encoded, directory, _, _, _, captured⟩ := openCallWith_confirmed opened accepted
  cases Except.ok.inj (checked'.symm.trans checked); obtain ⟨_, _, _, _, _, _, _, _, _, first, agreedRows, verify, last, same⟩ := capture_calls captured
  have rows := of_decide_eq_true result.exactMetadata; rw [← rows] at verify
  refine ⟨echo, agreed, valid, _, checked, dest, dir, cache_installation steps, result, encoded, directory, _, _, _, _, _, _, _, captured, first, agreedRows, verify, last,
    (Joint.recordedView_eq ((sameObservation_iff ..).mpr fun p => by rw [result.metadata_eq p]; exact (sameObservation_iff ..).mp same p)).symm, fun worker receiver source registered trusted => ?_⟩
  rw [rows] at trusted; exact named_receipt_transfer result source (Joint.verified_rows same registered trusted)

end

end Hydra.Store.NamedReceipt.Receiver

namespace Hydra.Controller.NamedDelivery.Publication
open Lean Store Protocol.NamedDelivery
open Hydra.WP Std.WP

variable {q : Query} {e : Entry} {order : Order} {reference : String}

/-- Identify the exact occurrence and dispatch checks, including both JSON comparisons. -/
public theorem bindEntry_iff :
    bindEntry q e = some (order, reference) ↔
      q.attempt = 0 ∧ q.selection = e.issued.request.selection ∧
      q.receiver = e.issued.request.receiver ∧
      q.citation.history = e.issued.request.history ∧ q.citation.scope = e.issued.request.scope ∧
      q.winner = handle e.winner ∧ q.workerPath.all (· == e.winner.path) = true ∧
      (e.issued.citation == q.citation) = true ∧ (e.issued.evidence == q.evidence) = true ∧
      (e.registration? == q.registration) = true ∧
      Issue.assemble q.selection.job q.selection.output q.citation e.winner
        ⟨q.receiver, e.issued.request.directory⟩ e.issued.request.source e.issued.order.receipt =
        .ok order ∧ (order == e.issued.order) = true ∧
      order.checkReport e.first = .ok reference := by
  have option {α : Type} (x : Except String α) (a : α) :
      x.toOption = some a ↔ x = .ok a := by cases x <;> simp [Except.toOption]
  simp [bindEntry, guard, Option.bind_eq_some_iff, and_assoc, option]

variable {s t : World} {call : Call} {root : PublicationEvidence.Artifact}
  {lookup : Query → IO (Option Entry)}

private theorem reader_apply :
    reader lookup call q s = match read lookup call q s with
      | .ok answer u => ⟨answer, u⟩
      | .error _ u => ⟨.unavailable, u⟩ := by
  cases h : read lookup call q s <;> (apply Triple.BaseIO_of; unfold reader; set_option experimental.vcgen true in vcgen <;> simp_all [Except.toOption])

/-- An absent association returns immediately without a receiver request. -/
public theorem missing (absent : lookup q s = .ok none t) :
    reader lookup call q s = ⟨.missing, t⟩ := by
  rw [reader_apply, read, EIO.bind_of_ok _ absent]; simp only [EIO.pure_eq]

/-- A mismatched association cannot start a receiver request. -/
public theorem conflict (found : lookup q s = .ok (some e) t) (invalid : bindEntry q e = none) :
    reader lookup call q s = ⟨.conflict, t⟩ := by
  rw [reader_apply, read, EIO.bind_of_ok _ found]; simp only [invalid, EIO.pure_eq]

private theorem observation {u : World}
    (found : lookup q s = .ok (some e) u)
    (bound : bindEntry q e = some (order, reference)) :
    read lookup call q s = observe order reference call u := by
  unfold read; simp only [EIO.bind_of_ok _ found, bound]

/-- Every reported artifact comes from a bound entry and a successful observation. -/
public theorem observed_iff :
    reader lookup call q s = ⟨.observed root, t⟩ ↔
      ∃ e u order reference, lookup q s = .ok (some e) u ∧
        bindEntry q e = some (order, reference) ∧
        observe order reference call u = .ok (.observed root) t := by
  rw [reader_apply]; constructor
  · intro h; cases ok : read lookup call q s <;> rw [ok] at h <;> cases h; apply Triple.of_ok ok; unfold read; set_option experimental.vcgen true in vcgen; all_goals grind
  · rintro ⟨e, u, order, reference, found, bound, done⟩; rw [observation found bound, done]

/-- An inconclusive receiving call cannot authorize publication. -/
private theorem unavailable {u : World} {err : IO.Error}
    (found : lookup q s = .ok (some e) u) (bound : bindEntry q e = some (order, reference))
    (failed : observe order reference call u = .error err t) :
    reader lookup call q s = ⟨.unavailable, t⟩ := by
  rw [reader_apply, observation found bound, failed]

/-- Preserve an explicit refusal from the receiving call. -/
private theorem refused {u : World}
    (found : lookup q s = .ok (some e) u) (bound : bindEntry q e = some (order, reference))
    (denied : observe order reference call u = .ok .refused t) :
    reader lookup call q s = ⟨.refused, t⟩ := by
  rw [reader_apply, observation found bound, denied]

open NamedReceipt hiding observe

/-- Verified receiving capture of a checked claim at a pinned reference. -/
public abbrev ObservedCapture (claim : Claim) (registry : Retention.Registry)
    (reference : String) (root : PublicationEvidence.Artifact)
    (table : String → Option PublicationEvidence.Metadata) : Prop :=
  registry.destination = claim.destination ∧
  ∃ (x y : World) (result : Confirmed claim),
    NamedReceipt.observe claim registry reference x = .ok result y ∧
    result.retained.observation.roots = #[root] ∧
    (∀ p : String, table p = result.retained.observation.table[p]?) ∧
    ∃ z, PublicationRefinement.Joint.VerifiedRead registry (Handoff.answer result).tag result.retained z

/-- Invert a positive `observe` call to its underlying `.observe` RPC exchange. -/
public theorem observe_confirmed {order : Order} {reference : String}
    (run : observe order reference call s = .ok (.observed root) t) :
    ∃ claim nonce report u, order.check = .ok claim ∧ claim.root = root ∧
      ∃ echo, call ⟨order, nonce, .observe reference⟩ u = .ok ⟨echo, .confirmed report⟩ t := by
  apply Triple.of_ok run; unfold observe; set_option experimental.vcgen true in vcgen
  · contradiction
  · rename_i _ _ world hsend ack sent h1 h2; cases h1; cases h2; rw [sent] at hsend
    obtain ⟨same, expected, checked, _⟩ := confirmed (by assumption) ack
    obtain ⟨_, nonce, ⟨echo, _⟩, u', routed, request, reply, _⟩ := send_origin (call := call) (p := .observe) (exchange_iff.mpr hsend)
    rw [expected] at routed; rw [same] at request; subst_vars; exact ⟨_, nonce, _, u', checked, rfl, echo, exchange_iff.mp request⟩

private theorem active {registry : Retention.Registry} {transfer : Transfer} {a b : World}
    (opened : Receiver.openCallWith order registry transfer a = .ok call b)
    (run : observe order reference call s = .ok (.observed root) t) :
    ∃ claim, order.check = .ok claim ∧ root = claim.root ∧
      registry.destination = claim.destination ∧ registry.directory.toString = order.directory ∧
      ∃ u v result, NamedReceipt.observe claim registry reference u = .ok result v ∧
        ∃ y, PublicationRefinement.Joint.VerifiedRead registry (Handoff.answer result).tag result.retained y := by
  obtain ⟨claim, nonce, report, u, checked, rootEq, echo, called⟩ := observe_confirmed run
  obtain ⟨_, _, _, claim', ok, dest, dir, x, y, result, held, _, _, _, tag, _, _, _, tagEq, _, z, captured⟩ := Receiver.openCallWith_observe opened rfl called
  rw [checked] at ok; cases ok
  exact ⟨claim, checked, rootEq.symm, dest, dir, x, y, result, held, z, by rw [tagEq]; exact PublicationRefinement.Joint.retained_read captured⟩

/-- Issued worker receipt and verified receiving capture at the pinned reference. -/
public abbrev IssuedCapture (e : Entry) (order : Order) (registry : Retention.Registry)
    (reference : String) (root : PublicationEvidence.Artifact) : Prop :=
  ∃ held claim, decode e.winner.retained e.issued.request.source = .ok held ∧
    order.check = .ok claim ∧ held.root = root ∧ claim.root = root ∧
    registry.directory.toString = order.directory ∧
    ObservedCapture claim registry reference root (fun p => held.table[p]?)

/-- Under the protected issue event and the actual receiver callback, a
positive answer identifies the winning artifact, its exact held metadata,
and the receiving observation at the original reference. The two reads
need not be simultaneous. Physical identity, trust and later retention
remain deployment assumptions. -/
public theorem observed_read {registry : Retention.Registry} {transfer : Transfer} {a b u : World}
    (found : lookup q s = .ok (some e) u) (bound : bindEntry q e = some (order, reference))
    (opened : Receiver.openCallWith order registry transfer a = .ok call b)
    (ok : reader lookup call q s = ⟨.observed root, t⟩) :
    q.winner = handle e.winner ∧ order.checkReport e.first = .ok reference ∧
    root.path = e.winner.path ∧ (q.citation.path = none ∨ q.citation.path = some root.path) ∧
    IssuedCapture e order registry reference root := by
  obtain ⟨_, _, _, _, _, winner, _, _, _, _, issued, _, pin⟩ := bindEntry_iff.mp bound
  obtain ⟨_, _, _, _, _, _, _, _, _, _, original, held, _, _, _, _, _, _, cited, checked, decoded, _, _, path, rootEq, rows⟩ := Issue.attributed issued
  rw [reader_apply, observation found bound] at ok; cases h : observe order reference call u <;> rw [h] at ok <;> cases ok
  obtain ⟨claim, valid, rfl, dest, dir, x, y, result, read, verified⟩ := active opened h; rw [checked] at valid; cases valid
  exact ⟨winner, pin, path, by rwa [path], held, original, decoded, checked, rootEq, rfl, dir, dest, x, y, result, read, result.roots, fun p => (rows p).symm.trans (result.metadata_eq p), verified⟩

/-- The caller read both protected documents under one shared ACK lock.
The saved worker and registration came from the event. The checked report
came from the ACK. This records calls, without assuming filesystem durability. -/
public def ReadAck (path : System.FilePath) (entry : Entry) (s t : World) : Prop :=
  ∃ h a b c d f g i j event ack reference,
    Command.checkPath path.toString s = .ok () a ∧ Command.regular (path.toString ++ ".lock") a = .ok true b ∧
    IO.FS.Handle.mk (path.toString ++ ".lock") .read b = .ok h c ∧ h.tryLock false c = .ok true d ∧
    Command.regular (path.toString ++ ".publication") d = .ok true f ∧ Command.regular path f = .ok true g ∧
    Command.readExact (α := Issuance.Stored) (path.toString ++ ".publication") g = .ok event i ∧
    Command.readExact (α := Command.Record) path i = .ok ack j ∧
    event.toRecord = entry.issued ∧ event.winner? = some entry.winner ∧
    event.registration? = entry.registration? ∧ entry.registration?.isSome ∧
    (event.order == ack.order) = true ∧ ack.report = some entry.first ∧
    event.order.checkReport entry.first = .ok reference ∧ h.unlock j = .ok () t

/-- A successful load joins the original occurrence and first report on
their checked order. Protection against replacement remains external. -/
public theorem loadAck_read {path : System.FilePath} (ok : loadAck path s = .ok (some e) t) : ReadAck path e s t := by
  apply Triple.of_ok ok; unfold loadAck readPair Command.validateEvent
  set_option experimental.vcgen true in vcgen; all_goals try contradiction
  simp_all +zetaDelta [Bool.and_eq_true, Command.publicationPath]; subst e
  exact ⟨‹IO.FS.Handle›, _, _, _, _, _, _, _, _, ‹Issuance.Stored›, ‹Command.Record›, _,
    by assumption, by assumption, by assumption, by assumption, by assumption, by assumption, by assumption, by assumption,
    rfl, ‹_ = some _›, rfl, ‹Option.isSome _ = true›, ‹((_ == _) = true ∧ _) ∧ _›.1.1, ‹_ = some _›, ‹Order.checkReport _ _ = _›, by assumption⟩

end Hydra.Controller.NamedDelivery.Publication

namespace Hydra.Controller.NamedDelivery.Publication.Managed

open Lean Store Agent Hydra.WP

/-- Supply the authenticated registration, enrolled selection and successful
terminal receipt. The reader premises identify the protected issuance
entry and actual receiver for that order. An observation accepted at the
terminal NAR preserves the invocation, selected output, full dispatch,
launch and citation, first reference and complete receiving table. -/
public theorem received {origin project jobset trigger receiver route registration item}
    {h : Control.DispatchHandle} {receipt : NativeResult.Receipt h .named} {q : Query} {e : Entry} {order : Order} {reference : String}
    {lookup : Query → IO (Option Entry)} {call : Call} {registry : Retention.Registry} {transfer : NamedReceipt.Transfer} {a b s u t : World}
    (projected : query origin project jobset trigger receiver route registration item receipt = .ok q)
    (found : lookup q s = .ok (some e) u) (bound : bindEntry q e = some (order, reference))
    (opened : NamedReceipt.Receiver.openCallWith order registry transfer a = .ok call b)
    (ok : reader lookup call q s = ⟨.observed receipt.result.artifact, t⟩) :
    item.origin.attempt.number = 0 ∧
    e.issued.request.selection = ⟨"/managed/" ++ origin, project, jobset, trigger, toString item.origin.attempt.invocation, item.origin.name, item.origin.selection⟩ ∧
    e.issued.request.receiver = receiver ∧ e.issued.request.history = route.history ∧ e.issued.request.scope = route.scope ∧
    handle e.winner = h ∧ (e.registration? == some registration) = true ∧
    ∃ evidence, String.fromUTF8? item.evidence = some evidence ∧ (e.issued.evidence == toJson (item.ordinal, evidence)) = true ∧
      (order == e.issued.order) = true ∧ order.checkReport e.first = .ok reference ∧
      permits receipt.result.artifact order ∧ IssuedCapture e order registry reference receipt.result.artifact := by
  obtain ⟨zero, selection, target, history, scope, winner, _, _, same, launch, _, issued, pinned⟩ := bindEntry_iff.mp bound
  obtain ⟨_, _, _, _, held, claim, decoded, checked, worker, root, dir, active⟩ := observed_read found bound opened ok
  unfold query at projected; dsimp only at projected
  split at projected; swap; contradiction
  split at projected; swap; contradiction
  rename_i evidence text; cases descriptor : LaunchDescriptor.NamedCapacity.interpret h.dispatch.descriptor with
  | error => rw [descriptor] at projected; cases projected
  | ok pair =>
    rw [descriptor] at projected; cases projected
    exact ⟨zero, selection.symm, target.symm, history.symm, scope.symm, winner.symm, launch, evidence, text, same, issued, pinned, permits_iff.mpr ⟨_, checked, root⟩, held, claim, decoded, checked, worker, root, dir, active⟩

end Hydra.Controller.NamedDelivery.Publication.Managed

namespace Hydra.Controller.NamedDelivery.Publication.Subscriber

open Hydra.Completion Hydra.Store Hydra.Store.PublicationRefinement Hydra.WP

variable {target : Target} {event : Entry} {order : Order} {receipt : Receipt}
  {s t : World} {call : Call}

private theorem bind_iff :
    target.bind event = some order ↔
      bindEntry target.query event = some (order, target.reference) ∧
      target.query.registration.isSome ∧ target.query.workerPath = some target.root.path ∧
      order.source = target.source ∧ order.directory = target.directory := by
  simp [Target.bind, guard, Option.bind_eq_some_iff, Prod.exists, and_assoc]

/-- A checked receipt records one actual pinned receiving call. -/
public theorem captured (ok : capture target event call s = .ok (some receipt) t) :
    ∃ order, target.bind event = some order ∧
      observe order target.reference call s = .ok (.observed target.root) t ∧
      receipt.event = event ∧ receipt.root = target.root ∧ receipt.scope = target.scope ∧
      receipt.key = target.key ∧ receipt.occurrence = target.occurrence := by
  apply Triple.of_ok ok; unfold capture; set_option experimental.vcgen true in vcgen
  · rename_i hrec _; subst_vars; cases Option.some.inj hrec
    exact ⟨_, ‹target.bind event = some _›, ‹observe _ target.reference call s = .ok _ _›, rfl, rfl, rfl, rfl, rfl⟩
  all_goals exact absurd ‹none = some receipt› (by simp)

private theorem recover_captured {path : System.FilePath} (ok : recover target path call s = .ok (some receipt) t) :
    ∃ u order, ReadAck path receipt.event s u ∧ target.bind receipt.event = some order ∧
      observe order target.reference call u = .ok (.observed target.root) t ∧
      receipt.root = target.root ∧ receipt.scope = target.scope ∧
      receipt.key = target.key ∧ receipt.occurrence = target.occurrence := by
  unfold recover at ok; obtain ⟨_ | e, u, found, rest⟩ := EIO.bind_ok ok
  · cases (EIO.pure_ok rest).1
  obtain ⟨order, bound, live, eventEq, rootEq, scopeEq, keyEq, occEq⟩ := captured rest
  subst e; exact ⟨u, order, loadAck_read found, bound, live, rootEq, scopeEq, keyEq, occEq⟩

open NamedReceipt hiding observe

/-- The observation point is the receiver's verified capture. A retry,
display read or payment can return later. -/
public def CapturedAt (target : Target) (registry : Retention.Registry) (claim : Claim) (result : Confirmed claim) : Prop :=
  claim.root = target.root ∧ registry.destination = claim.destination ∧ registry.directory.toString = target.directory ∧
    ∃ u v z, NamedReceipt.observe claim registry target.reference u = .ok result v ∧
      Joint.VerifiedRead registry (Handoff.answer result).tag result.retained z

/-- Recover the exact first confirmation together with the live, pinned
observation. A partial push without either document or a failed challenge
cannot produce this evidence. -/
private theorem recovered {path : System.FilePath} {registry : Retention.Registry} {transfer : Transfer}
    (ok : recover target path call s = .ok (some receipt) t)
    (opened : ∀ order, target.bind receipt.event = some order → ∃ a b, Receiver.openCallWith order registry transfer a = .ok call b) :
    ∃ u order, ReadAck path receipt.event s u ∧ target.bind receipt.event = some order ∧
      observe order target.reference call u = .ok (.observed target.root) t ∧
      ∃ claim result, order.check = .ok claim ∧ CapturedAt target registry claim result := by
  obtain ⟨u, order, ack, bound, live, _⟩ := recover_captured ok; obtain ⟨_, _, provision⟩ := opened order bound
  obtain ⟨claim, checked, root, dest, dir, x, y, result, read, verified⟩ := active provision live
  exact ⟨u, order, ack, bound, live, claim, result, checked, root.symm, dest, dir.trans (bind_iff.mp bound).2.2.2.2, x, y, _, read, verified.choose_spec⟩

/-- Backend-neutral authority predicate for reading a committed winning grant
dispatch from the protected reservation ledger. -/
public abbrev DispatchReadPort :=
  Completion.LedgerLineage → String → Completion.Key → World →
    Option (Completion.GrantRecovery.Dispatch UInt64 UInt64 String) → World → Prop

/-- Backend-neutral witness for the protected issuance read at the selected
successful grant, parameterized by the authority's `successfulDispatch` read
predicate. -/
public def Issued (successfulDispatch : DispatchReadPort) (q : Query) (e : Entry) : Prop :=
  ∃ (id : NamedRealizationConsumer.Identity) (ledger : NamedRealizationConsumer.Ledger id)
    (boundary : _) (registry : _) (lineage : _) (identity : _) (built : _) (a b c : World)
    (dispatch : Completion.GrantRecovery.Dispatch UInt64 UInt64 String),
    id.history = q.citation.history ∧ id.scope = q.citation.scope ∧
    ledger.store.authority.lineage = some lineage ∧
    dispatch = q.winner.dispatch ∧
    successfulDispatch lineage id.scope q.winner.key a (some dispatch) b ∧
    NamedRetention.selection ledger boundary registry
      ⟨q.winner.key, dispatch.operation, ⟨dispatch.claimant, none, dispatch.descriptor⟩⟩ b =
      .ok (identity, dispatch.assignment, built) c ∧
    built.outputPath = e.winner.path ∧ built.outputName = q.selection.output

/-- The two worker reads at the successful assignment for a bound
publication query, parameterized by the authority's `successfulDispatch` read
predicate. Subscriber state is irrelevant here. -/
public abbrev DispatchRead (successfulDispatch : DispatchReadPort) (q : Query) (path : String) : Prop :=
  ∃ (id : NamedRealizationConsumer.Identity) (ledger : NamedRealizationConsumer.Ledger id)
    (boundary : _) (registry : _) (lineage : _) (identity : _) (built : _) (a b c : World),
    id.history = q.citation.history ∧ id.scope = q.citation.scope ∧
    ledger.store.authority.lineage = some lineage ∧
    successfulDispatch lineage id.scope q.winner.key a (some q.winner.dispatch) b ∧
    NamedRetention.selection ledger boundary registry
      ⟨q.winner.key, q.winner.dispatch.operation,
        ⟨q.winner.dispatch.claimant, none, q.winner.dispatch.descriptor⟩⟩ b =
      .ok (identity, q.winner.dispatch.assignment, built) c ∧
    built.outputPath = path ∧ built.outputName = q.selection.output

/-- Reconstruct the dispatch from the stored worker read and the exact
entry comparison shared by the gateway and subscriber. -/
public theorem Issued.dispatch {successfulDispatch : DispatchReadPort} {q : Query} {reference path : String}
    (issued : Issued successfulDispatch q event) (matched : bindEntry q event = some (order, reference))
    (pickedPath : q.workerPath = some path) : DispatchRead successfulDispatch q path := by
  obtain ⟨id, ledger, boundary, registry, lineage, identity, built, a, b, c, dispatch,
    history, scope, pin, hdisp, success, checked, outPath, outName⟩ := issued
  subst hdisp
  obtain ⟨_, _, _, _, _, _, wp, _⟩ := bindEntry_iff.mp matched
  rw [pickedPath] at wp
  exact ⟨id, ledger, boundary, registry, lineage, identity, built, a, b, c,
    history, scope, pin, success, checked, outPath.trans (eq_of_beq wp).symm, outName⟩

open PublicationEvidence

/-- A successful read alone does not establish simultaneous availability.
For each selected name supply the authenticated association with its exact
output, the protected event and the receiving observation. The same worker
and receiver views must account for every participating table. -/
public theorem published {Fact Id InputKey Provenance Job Diagnostic : Type*}
    (successfulDispatch : DispatchReadPort)
    {request : Capabilities.Request String String} {transcript : Realization.ChainObservation}
    {origin : PublicationEvidence.Receipt} (selected : Selected request transcript origin)
    (history : Evaluation.MembershipHistory UInt64 Id InputKey Provenance (List String) Job Diagnostic)
    {invocation : UInt64} {name : List String} {source : Evaluation.InputObservation Id InputKey Provenance} {job : Job}
    (member : history.lookup invocation name = some (source, job)) (root : Job → String) (requested : request.root = root job)
    (allowed : Evaluation.InputObservation Id InputKey Provenance → Job → Demand Fact (Hydra.Realization.Interpretation String String Artifact))
    (facts : Set Fact) (admitted : (exactView transcript.observed origin.table).outputs ∈ allowed source job facts)
    (classify : Artifact → Option String)
    (classified : ∀ artifact drv, (exactView transcript.observed origin.table).asDerivation artifact = some drv → classify artifact = some drv)
    {worker receiver : JobPublication.DestinationObservation Artifact String}
    (initial : Coherent origin.table worker.references worker.resolve worker.accepted) (targets : request.names → Target)
    (registrations project jobset trigger destination : String)
    (selectedName : ∀ i, (targets i).query.selection = ⟨registrations, project, jobset, trigger, toString invocation, name, i.val⟩ ∧
      (targets i).query.citation.derivation = selected.result.terminal ∧ (targets i).root = selected.result.output i ∧ (targets i).query.receiver = destination)
    (deliveredAll : ∀ i, ∃ path call receipt s t registry transfer,
      recover (targets i) path call s = .ok (some receipt) t ∧ Issued successfulDispatch (targets i).query receipt.event ∧
      (∀ order, (targets i).bind receipt.event = some order → ∃ a b, Receiver.openCallWith order registry transfer a = .ok call b) ∧
      ∀ claim result, CapturedAt (targets i) registry claim result →
        Coherent claim.table worker.references worker.resolve worker.accepted ∧ Coherent result.retained.observation.table receiver.references receiver.resolve receiver.accepted) :
    (source, selected.result.output) ∈ JobPublication.citedResults history invocation name
      (fun source job => JobPublication.directResults (allowed source job) classify (root job) request.chain request.names receiver) facts ∧
    ∀ i, ∃ (event : Entry) (order : Order),
      Issued successfulDispatch (targets i).query event ∧ (targets i).bind event = some order ∧
      event.issued.request.selection = ⟨registrations, project, jobset, trigger, toString invocation, name, i.val⟩ ∧
      event.winner.derivation = selected.result.terminal ∧ handle event.winner = (targets i).query.winner ∧ event.issued.request.receiver = destination := by
  constructor
  · obtain ⟨cited, lookup, answer⟩ := selected.cited_realization history member root requested allowed facts admitted classify classified
    refine ⟨cited, lookup, answer, (selected.named_transfer initial fun i => ?_).exact.1⟩
    obtain ⟨_, _, _, _, _, _, _, ok, _, opened, coherent⟩ := deliveredAll i; obtain ⟨_, _, _, _, _, claim, result, _, live⟩ := recovered ok opened
    exact ⟨claim, result, congrArg Artifact.path (live.1.trans (selectedName i).2.2.1), coherent claim result live⟩
  · intro i; obtain ⟨_, _, _, _, _, _, _, ok, issued, opened, _⟩ := deliveredAll i; obtain ⟨_, _, _, bound, _⟩ := recovered ok opened
    obtain ⟨_, sel, rec, _, _, win, _, _, _, _, assembled, _⟩ := bindEntry_iff.mp (bind_iff.mp bound).1
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, drv, _⟩ := Issue.attributed assembled; obtain ⟨registered, terminal, _, receiver⟩ := selectedName i
    exact ⟨_, _, issued, bound, sel.symm.trans registered, drv.trans terminal, win.symm, rec.symm.trans receiver⟩

end Hydra.Controller.NamedDelivery.Publication.Subscriber

namespace Hydra.Store.NamedReceipt.Receiver

open Lean Retention Controller.NamedDelivery PublicationRefinement.Joint Hydra.WP

variable {row : FamilyRow} {item : Publication.Entry × FamilyMember} {s t : World}

/-- Under the sender lock the protected issuance and first ACK agree.
The local receiver separately recorded a checked confirmation of this
order with that exact reference. The deployment supplies the original
worker read and keeps both files stable through family retention. -/
public def ScheduledMember (row : FamilyRow) (item : Publication.Entry × FamilyMember) : Prop :=
  ∃ a b order reference claim,
    Publication.ReadAck row.ack item.1 a b ∧ Publication.bindEntry row.query item.1 = some (order, reference) ∧
    row.original?.all (fun e => toJson e == toJson (Issuance.Stored.mk item.1.issued (some item.1.winner) item.1.registration?)) = true ∧
    (order == row.authorized) = true ∧ order.check = .ok claim ∧ ReadMarker order claim row.registry (some reference) ∧
    row.registry.directory.toString = order.directory ∧ row.registry.destination = claim.destination ∧
    item.2.registry = row.registry ∧ item.2.root = claim.root ∧ item.2.handle.key = claim.key ∧
    item.2.handle.reference = reference.toUTF8 ∧ row.query.workerPath = some item.2.root.path ∧
    ∀ successfulDispatch,
      Publication.Subscriber.Issued successfulDispatch row.query item.1 →
      Publication.Subscriber.DispatchRead successfulDispatch row.query item.2.root.path

private theorem scheduled_member (ok : readRow row s = .ok item t) : ScheduledMember row item := by
  apply Triple.of_ok ok; unfold readRow; set_option experimental.vcgen true in vcgen
  rename_i loaded _ hEvent order reference hBound hChk _ valid _ _ prior _ _ hSaved hItem _
  subst hEvent; rw [hSaved] at prior; rw [← hItem]
  obtain ⟨issuer, original, wp, dir, dest, key, exactRef⟩ := valid
  exact ⟨s, _, order, reference, claim, Publication.loadAck_read loaded, hBound, issuer, original, hChk,
    prior, dir, dest, rfl, rfl, key, exactRef, wp, fun _ iss => iss.dispatch hBound wp⟩

private theorem scheduled_rows {rows : List FamilyRow} {result : List (Publication.Entry × FamilyMember)}
    (ok : rows.mapM readRow s = .ok result t) : List.Forall₂ ScheduledMember rows result :=
  List.mapM_EIO_inv (fun pref acc _ => List.Forall₂ ScheduledMember pref acc)
    (fun _ _ _ _ _ _ _ _ hinv hstep => by
      clear * - hinv hstep
      induction hinv with
      | nil => exact .cons (scheduled_member hstep) .nil
      | cons h _ ih => exact .cons h ih)
    .nil ok

/-- A successful scheduled retention checks the caller's exact selection
and both protected histories before the family lock. Its durable evidence
contains the ordered publication entries, even when two occurrences
export the same orders. -/
private theorem retainScheduled_read {registry : Registry} {key tag : String}
    {family : FamilySelection} {rows : List FamilyRow} {pin : Retained} {source : FamilySource}
    (ok : retainScheduled registry key family rows tag s = .ok (some (pin, source)) t) :
    (family.registration == .null) = false ∧ registry.destination = family.receiver ∧
    rows.map (·.query.selection.output) = family.first.output :: family.remaining ∧
    (family.first.output :: family.remaining).Nodup ∧ (∀ r ∈ rows, family.matchesRow r = true) ∧
    ∃ checked u, List.Forall₂ ScheduledMember rows checked ∧
      let members := (checked.map Prod.snd).toArray
      let evidence := some (toJson (checked.map Prod.fst)).compress
      registry.retainFamily key members tag evidence u = .ok (some (pin, source)) t ∧
      pin.observation.roots = members.map (·.root) ∧
      FamilyCheck registry key members tag evidence pin source ∧ ∃ b, VerifiedRead registry tag pin b := by
  unfold retainScheduled at ok; dsimp only at ok; split at ok
  case isFalse => cases (EIO.pure_ok ok).1
  rename_i valid; obtain ⟨_, _, _, rest⟩ := EIO.bind_ok ok; obtain ⟨checked, u, read, retained⟩ := EIO.bind_ok rest
  obtain ⟨_, _, _, _, _, roots, proof⟩ := retainFamily_read retained; obtain ⟨nonempty, site, order, unique, allRows⟩ := valid
  exact ⟨nonempty, site, order, unique, List.all_eq_true.mp allRows, checked, u, scheduled_rows read, retained, roots, proof⟩

open PublicationEvidence JobPublication in
/-- Pin the observation to an independently authorized output order and
the exact artifacts returned at capture. With provenance for each original
worker read, recover its dispatch. At the interpreted receiving view the
remaining publication test is one interpretation covering all outputs. -/
public theorem retainScheduled_direct (successfulDispatch : Publication.Subscriber.DispatchReadPort)
    {registry : Registry} {key tag : String}
    {family : FamilySelection} {rows : List FamilyRow} {pin : Retained} {source : FamilySource}
    (ok : retainScheduled registry key family rows tag s = .ok (some (pin, source)) t)
    (authorized : ∀ row ∈ rows, ∀ event a b, Publication.ReadAck row.ack event a b →
      Publication.Subscriber.Issued successfulDispatch row.query event)
    {Fact : Type*} (allowed : Demand Fact (Hydra.Realization.Interpretation String String Artifact))
    (facts : Set Fact) (names : Set String) (answer : names → Artifact) (order : Array names) (covered : ∀ i, i ∈ order)
    (selected : (order.map Subtype.val).toList = family.first.output :: family.remaining)
    (aligned : pin.observation.roots = order.map answer) :
    rows.map (·.query.selection.output) = (order.map Subtype.val).toList ∧
    (∀ row ∈ rows, ∃ path, row.query.workerPath = some path ∧
      Publication.Subscriber.DispatchRead successfulDispatch row.query path) ∧
    ∃ b, VerifiedRead registry tag pin b ∧
      ∀ receiver, Interprets registry tag pin b receiver →
        (answer ∈ directResults allowed (fun _ => none) family.derivation [] names receiver facts ↔
          ∃ interpretation ∈ allowed facts, ∀ i, interpretation.output family.derivation i.val = some (answer i)) := by
  obtain ⟨_, _, namesEq, _, _, checked, _, related, actual, roots, _⟩ := retainScheduled_read ok
  refine ⟨namesEq.trans selected.symm, fun row member => ?_,
    retainFamily_direct actual allowed facts family.derivation names answer order covered (roots.symm.trans aligned)⟩
  have found : ∃ item, ScheduledMember row item := by
    clear * - member related; induction related with
    | nil => cases member
    | cons head _ ih => rcases List.mem_cons.mp member with rfl | tail; exact ⟨_, head⟩; exact ih tail
  obtain ⟨item, a, b, _, _, _, loaded, _, _, _, _, _, _, _, _, _, _, _, wp, dispatch⟩ := found
  exact ⟨_, wp, dispatch successfulDispatch (authorized row member _ _ _ loaded)⟩

open PublicationEvidence JobPublication
open Hydra.Realization (Interpretation)

/-- The winning worker's original retained output supplies the full NAR
identity for this row. A matching path alone would not imply this. -/
public theorem ScheduledMember.worker (seen : ScheduledMember row item) :
    item.1.issued.request.selection = row.query.selection ∧ item.1.winner.derivation = row.query.citation.derivation ∧
    item.1.winner.output = row.query.selection.output ∧
    ∃ live, decode item.1.winner.retained item.1.issued.request.source = .ok live ∧
      live.root = item.2.root ∧ item.2.root.path = item.1.winner.path := by
  obtain ⟨_, _, order, _, claim, _, bound, _, _, checked, _, _, _, _, root, _⟩ := seen
  obtain ⟨_, sel, _, _, _, _, _, _, _, _, assembled, _⟩ := Publication.bindEntry_iff.mp bound
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, held, _, _, _, _, drv, out, _, checked', decoded, _, _, path, rootEq, _⟩ :=
    Issue.attributed assembled
  have eq := Except.ok.inj (checked.symm.trans checked')
  exact ⟨sel.symm, drv, out, held, decoded, (eq ▸ rootEq).trans root.symm, by rw [root, eq, path]⟩

end Hydra.Store.NamedReceipt.Receiver
