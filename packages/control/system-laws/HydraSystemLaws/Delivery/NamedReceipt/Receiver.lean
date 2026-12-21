module

public import HydraDeliveryNix.Store.NamedReceipt.Receiver
public import HydraSystemLaws.Store.NamedReceipt.Guard
public import HydraStoreNixLaws.NamedReceipt
public import HydraStoreNixLaws.Retention
public import HydraSystemLaws.Store.PublicationRefinement.Joint
import HydraStoreNixLaws.NamedReceipt.Probe
import all HydraDeliveryNix.Store.NamedReceipt.Receiver
import all HydraSystemLaws.Store.NamedReceipt.Guard
import all HydraStore.NamedReceipt
import all HydraStore.Retention
import all HydraStore.PublicationEvidence
public import HydraFoundationProof.WP
import HydraFoundation.Config
import all Lean.Data.Json.Basic
import all Lean.Data.Json.FromToJson.Basic

namespace Hydra.Store.NamedReceipt.Receiver

open Lean Retention Controller.NamedDelivery PublicationEvidence PublicationRefinement
open Hydra.WP Std.WP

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
    simp only [Hydra.Config.field, Hydra.Config.fieldWith, Hydra.Config.Validate.toExceptString,
      Hydra.Config.Validate.toExcept, Hydra.Config.Validate.ofExcept, Hydra.Config.Validate.mapErrors,
      Functor.map, Hydra.Config.Validate.map, Seq.seq, Hydra.Config.Validate.seq,
      Hydra.Config.Validate.fail, pure, Except.pure] at hp
    cases hOrd : fields.get? "order" <;> cases hRep : fields.get? "report" <;> simp [hOrd, hRep] at hp
    · split at hp <;> simp at hp
      split at * <;> simp_all
    · split at hp <;> simp at hp
      rcases hp with rfl; simp [Json.getObjVal?, pure, Except.pure, hRep]
      repeat (split at * <;> simp_all [fromJson?])
      subst_vars; rfl

@[spec]
private theorem Spec.tryFinally_EIO {ε α β : Type} (x : EIO ε α) (cleanup : EIO ε β)
    (post : α → World → Prop) (eposts : ε → World → Prop) :
    Triple (tryFinally x cleanup)
      (wp x (fun a s' => wp cleanup (fun _ s'' => post a s'') eposts s')
        (fun e s' => wp cleanup (fun _ s'' => eposts e s'') eposts s'))
      post eposts :=
  Triple.intro fun s hs =>
    (Spec.tryFinally x cleanup post eposts).le_wp s
      ((Spec.tryFinally'_EIO x (fun _ => cleanup) (fun p => post p.1) eposts).le_wp s hs)

private theorem withOrder_action {α : Type} {act : System.FilePath → Option String → IO α} {x : α}
    (h : withOrder order claim registry false act s = .ok x t) :
    ∃ path saved u v, ReadMarker order claim registry saved ∧ act path saved u = .ok x v := by
  apply Triple.of_ok h; unfold withOrder
  simp only [EarlyReturn.runK, EarlyReturnT.return, ExceptT.run]
  set_option experimental.vcgen true in vcgen <;> simp_all [Pure.pure]
  all_goals
    obtain ⟨rfl, rfl⟩ := EIO.pure_ok (by assumption : (pure (Except.ok _) : IO _) _ = .ok (_ : Except α α) _)
    obtain ⟨rfl, rfl⟩ := EIO.pure_ok (by assumption : (pure _ : IO _) _ = .ok x t)
    subst_vars
  · exact ⟨_, none, ⟨_, _, _, _, ‹IO.FS.readFile _ _ = _›, parse_order_report ‹_ = Except.ok stored›,
      rfl, .inl ⟨‹_ == Json.null›, rfl⟩⟩, _, _, ‹act _ none _ = _›⟩
  · exact ⟨_, some _, ⟨_, _, _, _, ‹IO.FS.readFile _ _ = _›, parse_order_report ‹_ = Except.ok stored›,
      rfl, .inr ⟨_, ‹checkReport claim _ _ = _›, rfl⟩⟩, _, _, ‹act _ _ _ = _›⟩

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
  | ok x t =>
    obtain ⟨path, saved, u, _, hread, hact⟩ := withOrder_action hw
    have hwp := hok path saved u hread; rw [EIO.wp_apply_eq, hact] at hwp; exact hwp t hw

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
    ∃ u v result, observe claim registry targetRef u = .ok result v ∧
      encode result.retained = .ok report := by
  apply Triple.of_ok h; unfold localStep; set_option experimental.vcgen true in vcgen
  all_goals try (subst_vars; cases ‹none = some _›)
  all_goals
    dsimp only [known] at *
    have hs := local_observe_ref ‹Option.all (fun x => x == targetRef) _ = true›
      ‹observe _ _ _ _ = _› ‹Option.all (fun x => x == _) (_ <|> some targetRef) = true›
    cases ‹_ = t›; cases ‹_ = some _›; rw [hs] at ‹observe _ _ _ _ = _›
    exact ⟨_, _, _, ‹observe _ _ _ _ = _›, ‹encode _ = _›⟩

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

private theorem opened_destination
    (opened : openCallWith order registry transfer a = .ok call b) :
    ∃ claim, order.check = .ok claim ∧ registry.destination = claim.destination := by
  obtain ⟨claim, hchk, hdest, _⟩ := openCallWith_ok opened
  exact ⟨claim, hchk, hdest⟩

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
  obtain ⟨claim, selected, dest, dir, hcall⟩ := openCallWith_ok opened
  rw [hcall] at accepted
  have ⟨_, horder, hchk, heq, hrun⟩ : ∃ (_ : Unit), (q.order == order) = true ∧
      q.check.isOk = true ∧ echoed = q ∧ run order claim registry transfer q.action s = .ok outcome t := by
    apply Triple.of_ok accepted; set_option experimental.vcgen true in vcgen
    all_goals obtain ⟨h1, h2⟩ := Reply.mk.inj ‹Reply.mk _ _ = Reply.mk _ _›; cases h1; cases h2
    all_goals try exact absurd rfl valid
    cases ‹_ = t›
    exact ⟨(), ‹(q.order == order) = true›, by rw [‹q.check = Except.ok _›]; rfl, rfl, ‹run _ _ _ _ _ _ = _›⟩
  exact ⟨heq, horder, hchk, claim, selected, dest, dir, hrun⟩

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
  rw [action] at ran; refine ⟨echo, agreed, checked, claim, selected, dest, dir, ?_⟩
  apply Triple.of_ok ran; unfold run localStep; set_option experimental.vcgen true in vcgen
  all_goals
    obtain ⟨i, j, raw, prior, read, parsed, canonical, marker⟩ := ‹ReadMarker _ _ _ _›
    refine ⟨i, j, raw, prior, read, parsed, canonical, ?_⟩
    rcases marker with ⟨pending, hsaved⟩ | ⟨ref, pinned, hsaved⟩
    · exact .inl pending
    · simp only [hsaved, known] at *
      first
      | (have h := ‹(_ <|> _) = none›; simp [expected] at h)
      | exact absurd ‹Option.isNone _ = true› (by simp)
      | ( subst_vars
          have hpin {r : String} (h : Option.all (fun x => x == r) (some ref <|> expected) = true) : r = ref :=
            (eq_of_beq (by simpa [expected] using h : (ref == r) = true)).symm
          have href1 : ∀ r u' v' (res : Confirmed claim), observe claim registry r u' = .ok res v' →
              Option.all (fun x => x == r) (some ref <|> expected) = true →
              observe claim registry ref u' = .ok res v' :=
            fun _ _ _ _ ho hp => by rw [← hpin hp]; exact ho
          have hobs := href1 _ _ _ _ ‹observe _ _ _ _ = _› (by assumption)
          obtain ⟨_, _, _, _, _, seen, tag⟩ := Handoff.observe_active hobs
          have href2 : ∀ r rep, checkReport claim order.directory rep = .ok r →
              Option.all (fun x => x == r) (some ref <|> expected) = true →
              checkReport claim order.directory rep = .ok ref :=
            fun _ _ hr hp => by rw [← hpin hp]; exact hr
          refine .inr ⟨ref, _, _, _, _, pinned, rfl, href2 _ _ (by assumption) (by assumption), hobs, ‹encode _ = _›,
            by rw [tag]; simpa [Confirmed.roots] using (Handoff.active_capture seen).2⟩ )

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
  have ⟨_, step⟩ : ∃ b, localStep order claim registry (some reference) none s = .ok (some report) b := by
    apply Triple.of_ok ran; unfold run; set_option experimental.vcgen true in vcgen
    all_goals try (rw [action] at *; cases ‹Outcome.refused = _›)
    cases ‹Outcome.confirmed _ = Outcome.confirmed _›; cases ‹_ = some _›; rw [action] at *
    exact ⟨_, ‹localStep _ _ _ _ _ _ = _›⟩
  obtain ⟨u, v, result, observed, encoded⟩ := local_observe step
  obtain ⟨m, n, tag, matched, generated, current, label⟩ := Handoff.observe_active observed
  exact ⟨echo, agreed, valid, claim, selected, dest, dir, u, v, result, observed,
    encoded, m, n, tag, matched, generated, current, label, (Handoff.active_capture current).2⟩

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
            (some result.retained.original) x = .ok result.retained.observation y :=
  openCallWith_observe opened action accepted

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
    apply Triple.of_ok ok
    set_option experimental.vcgen true in vcgen
    subst_vars
    exact ⟨_, ‹PublicationEvidence.checkAdvertisement _ _ _ _ _ _ = _›, ‹Nix.Client.copyTo _ _ _ _ _ = _›⟩
  · rintro ⟨u, advertised, copied⟩
    exact (EIO.bind_of_ok _ advertised).trans copied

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
  rw [action] at ran; apply Triple.of_ok ran; unfold run stage; set_option experimental.vcgen true in vcgen
  · cases ‹Outcome.confirmed _ = Outcome.confirmed _›; cases ‹_ = some _›; cases ‹_ = t›
    exact .inl (by rw [action] at *; exact ‹_›)
  all_goals try (rw [action] at *; cases ‹Outcome.refused = _›)
  · cases ‹Outcome.confirmed _ = Outcome.confirmed _›; cases ‹_ = some _›; cases ‹_ = t›
    refine .inr ⟨_, _, _, _, _, _, ?_, Handoff.tag_iff.mpr ‹freshTag _ = _›,
      ‹transfer _ _ _ _ = _›, ‹PublicationEvidence.capture _ _ _ _ _ _ = _›,
      ‹localStep _ _ _ none (some _) _ = _›⟩
    have hrep : report = none := by
      have hfalse : ∀ {x y : Option Json}, x = y → (∀ r, y = some r → False) → x = none := by
        rintro _ (_ | r) rfl h; rfl; exact absurd rfl (h r)
      exact hfalse (by assumption) (by assumption)
    change localStep order claim registry expected none s = .ok none _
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
    | (have hobs := ‹observe _ _ _ _ = _›
       exact ⟨_, ‹encode _ = _›, by unfold observe at hobs; exact (checked_directory hobs).1, .inl ⟨_, _, _, hobs⟩⟩)
    | (obtain ⟨dir, _, confirmed⟩ := checked_directory ‹checked _ _ _ _ = _›
       obtain ⟨_, ensured⟩ := confirm_ensure confirmed
       exact ⟨_, ‹encode _ = _›, dir, .inr ⟨_, _, _, ensured⟩⟩)

private theorem run_report {action : Action}
    (ok : run order claim registry transfer action s = .ok (.confirmed report) t) :
    FromRegistry claim registry report := by
  apply Triple.of_ok ok; unfold run; set_option experimental.vcgen true in vcgen
  · cases ‹Outcome.confirmed _ = Outcome.confirmed _›; cases ‹_ = some _›
    exact local_report ‹localStep _ _ _ _ _ _ = _›
  all_goals try cases ‹Outcome.need = _›
  all_goals try cases ‹Outcome.refused = _›
  cases ‹Outcome.confirmed _ = Outcome.confirmed _›; cases ‹_ = some _›
  exact local_report ‹localStep _ _ _ _ _ _ = _›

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
    rw [tag]; exact (Handoff.active_capture seen).2
  · obtain ⟨x, y, capture⟩ := Handoff.ensure_capture installed
    have eq := congrArg PublicationEvidence.Scope.observation (PublicationEvidence.capture_result capture).1
    change (Handoff.answer result).tag = _ at eq; rw [eq]; exact ⟨x, y, capture⟩

private theorem different_tail {α β : Type}
    {x : IO α} {f g : α → IO β}
    (h : (x >>= f) s ≠ (x >>= g) s) : ∃ v u, x s = .ok v u ∧ f v u ≠ g v u := by
  rw [EIO.bind_eq, EIO.bind_eq] at h; cases seen : x s <;> rw [seen] at h
  · exact ⟨_, _, rfl, h⟩
  · exact (h rfl).elim

private theorem different_head {α β : Type}
    {x y : IO α} {f : α → IO β}
    (h : (x >>= f) s ≠ (y >>= f) s) : x s ≠ y s := by
  intro eq; apply h; rw [EIO.bind_eq, EIO.bind_eq, eq]

private theorem missed
    (h : localStep order claim registry none none s = .ok none t) :
    ∃ x y, probe claim registry none x = .ok none y := by
  apply Triple.of_ok h; unfold localStep; set_option experimental.vcgen true in vcgen <;> simp_all
  exact ⟨_, _, ‹probe _ _ _ _ = _›⟩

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
  obtain ⟨claim, selected, _, _, hcall⟩ := openCallWith_ok opened
  obtain ⟨alt, checked, _, _, hpeer⟩ := openCallWith_ok also
  cases Except.ok.inj (selected.symm.trans checked); rw [hcall, hpeer] at different; dsimp only at different
  split at different
  case isFalse => exact (different rfl).elim
  rename_i agreed; cases valid : q.check <;> rw [valid] at different
  case error => exact (different rfl).elim
  have ran := different_head different; unfold run at ran
  cases act : q.action <;> rw [act] at ran
  case probe | observe => exact (ran rfl).elim
  obtain ⟨reply, _, first, ran⟩ := different_tail ran
  cases reply
  case some => exact (ran rfl).elim
  obtain ⟨tag, _, generated, ran⟩ := different_tail ran
  have staged := different_head ran; unfold stage at staged
  exact ⟨agreed, rfl, rfl, _, _, _, _, selected, missed first, Handoff.tag_iff.mpr generated,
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
  obtain ⟨eq, _, _, claim, selected, _, dir, left, l, ld, _⟩ := openCallWith_confirmed opened accepted
  obtain ⟨eq', _, _, alt, checked, _, loc, right, r, rd, _⟩ := openCallWith_confirmed also returned
  cases Except.ok.inj (selected.symm.trans checked)
  refine ⟨eq, eq', claim, selected, left, right, l, r, ?_, fun path => ?_⟩
  · simp only [Handoff.answer, left.key, right.key, left.destination, right.destination,
      left.roots, right.roots, ld, rd, dir, loc, Handoff.Subject.mk.injEq, true_and]
    exact funext fun path => (left.metadata_eq path).symm.trans (right.metadata_eq path)
  · rw [left.retained.metadata_eq, right.retained.metadata_eq, ← left.metadata_eq, ← right.metadata_eq]
    exact ⟨rfl, rfl⟩

/-- A local hit, or a checked advertisement and copy followed by independent
receiving verification and a second local decision. The registry may find
another installer's pin at that decision. -/
public def CacheInstallation (order : Order) (claim : Claim) (registry : Retention.Registry)
    (origin : Nix.Client) (report : Json) (s t : World) : Prop :=
  localStep order claim registry none none s = .ok (some report) t ∨
    ∃ a b c d e f g h tag advertised stdout, ∃ evidence : Receipt, ∃ before after out,
      localStep order claim registry none none s = .ok none a ∧ Handoff.Tagged a tag b ∧
      Query registry.nix origin ⟨claim.reference, tag, registry.storeDir⟩ #[claim.root] advertised b c ∧
      checkClosure advertised #[claim.root] = true ∧ recordedView advertised = recordedView claim.table ∧
      Command registry.nix origin #["store", "verify", "--no-contents", "--stdin"]
        (some (String.intercalate "\n" (advertised.toList.map Prod.fst) ++ "\n")) stdout c d ∧
      origin.copyTo registry.nix registry.client claim.root.path d = .ok () e ∧
      capture registry.nix registry.client ⟨registry.destination, tag, registry.storeDir⟩
        #[claim.root] (some claim.table) e = .ok evidence h ∧
      Query registry.nix registry.client ⟨registry.destination, tag, registry.storeDir⟩
        #[claim.root] before e f ∧ recordedView before = recordedView claim.table ∧
      Command registry.nix registry.client #["store", "verify", "--stdin"]
        (some (String.intercalate "\n" (claim.table.toList.map Prod.fst) ++ "\n")) out f g ∧
      Query registry.nix registry.client ⟨registry.destination, tag, registry.storeDir⟩
        #[claim.root] after g h ∧ recordedView after = recordedView claim.table ∧
      evidence.table.toList = claim.table.toList ∧
      localStep order claim registry none (some evidence) h = .ok (some report) t

private theorem cache_installation {claim : Claim}
    (steps : Installation order claim registry (cacheTransfer registry.nix origin registry.client)
      report s t) : CacheInstallation order claim registry origin report s t := by
  rcases steps with hit | ⟨_, _, _, _, tag, receipt, miss, generated, copied, captured, done⟩
  · exact .inl hit
  obtain ⟨_, check, copy⟩ := cacheTransfer_iff.mp copied
  obtain ⟨_, _, _, query, closed, ad, trust⟩ := checkAdvertisement_calls check
  obtain ⟨_, _, _, expected, _, _, _, _, _, first, left, verify, last, right⟩ := capture_calls captured
  have rows := expected claim.table rfl
  have same : sameMetadata receipt.table claim.table = true := decide_eq_true rows
  have views : recordedView receipt.table = recordedView claim.table :=
    Joint.recordedView_eq ((sameObservation_iff ..).mpr fun p => by rw [sameMetadata_lookup same])
  rw [rows] at verify
  exact .inr ⟨_, _, _, _, _, _, _, _, tag, _, _, receipt, _, _, _, miss, generated,
    query, closed, (Joint.recordedView_eq ad).symm, trust, copy, captured, first,
    (Joint.recordedView_eq left).trans views, verify, last,
    (Joint.recordedView_eq right).symm.trans views, rows, done⟩

/-- The actual confirmation verifies the same graph as the worker claim,
including on a local hit. Interpret the final registrations and acceptance
of the verified addresses in a single receiver view. A miss additionally
checks the supplying cache and stages a candidate before confirming. -/
public theorem openCall_install (opened : openCall order registry origin a = .ok call b)
    (action : q.action = .install) (accepted : call q s = .ok ⟨echoed, .confirmed report⟩ t) :
    echoed = q ∧ (q.order == order) = true ∧ q.check.isOk = true ∧
    ∃ claim, order.check = .ok claim ∧ registry.destination = claim.destination ∧
      registry.directory.toString = order.directory ∧
      CacheInstallation order claim registry origin report s t ∧
      ∃ result : Confirmed claim, encode result.retained = .ok report ∧
        result.retained.handle.directory = registry.directory.toString ∧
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
            (∀ path row, live[path]? = some row → receiver.resolve path = some (row.artifact path) ∧
              receiver.references (row.artifact path) = {p | p ∈ row.references}) →
            (∀ path ∈ claim.table.toList.map Prod.fst, ∀ artifact,
              receiver.resolve path = some artifact → artifact ∈ receiver.accepted) →
            JobPublication.Transfer worker receiver {claim.root} := by
  unfold openCall at opened
  obtain ⟨echo, agreed, valid, claim, checked, dest, dir, steps⟩ := openCallWith_install opened action accepted
  obtain ⟨_, _, _, other, checked', _, _, result, encoded, directory, _, _, _, captured⟩ :=
    openCallWith_confirmed opened accepted
  cases Except.ok.inj (checked'.symm.trans checked)
  obtain ⟨_, _, _, _, _, _, _, _, _, first, agreedRows, verify, last, same⟩ := capture_calls captured
  have rows := of_decide_eq_true result.exactMetadata; rw [← rows] at verify
  refine ⟨echo, agreed, valid, _, checked, dest, dir, cache_installation steps,
    result, encoded, directory, _, _, _, _, _, _, _, captured, first, agreedRows, verify, last,
    (Joint.recordedView_eq ((sameObservation_iff ..).mpr fun p => by
      rw [result.metadata_eq p]; exact (sameObservation_iff ..).mp same p)).symm,
    fun worker receiver source registered trusted => ?_⟩
  rw [rows] at trusted
  exact named_receipt_transfer result source (Joint.verified_rows same registered trusted)

open Availability

/-- A receiving capture checks every recorded path. Its final registrations
and verification must admit a common interpretation. The collection test
varies availability alone, keeping resolution and references fixed. -/
@[expose] public def VerifiedGraph (registry : Retention.Registry) {claim : Claim} (result : Confirmed claim) : Prop :=
  ∃ x u v w stdout before live,
    capture registry.nix registry.client ⟨registry.destination, (Handoff.answer result).tag, registry.storeDir⟩
      #[claim.root] (some result.retained.original) x = .ok result.retained.observation w ∧
    Query registry.nix registry.client ⟨registry.destination, (Handoff.answer result).tag, registry.storeDir⟩
      #[claim.root] before x u ∧ sameObservation before result.retained.observation.table = true ∧
    Command registry.nix registry.client #["store", "verify", "--stdin"]
      (some (String.intercalate "\n" (claim.table.toList.map Prod.fst) ++ "\n")) stdout u v ∧
    Query registry.nix registry.client ⟨registry.destination, (Handoff.answer result).tag, registry.storeDir⟩
      #[claim.root] live v w ∧ sameObservation result.retained.observation.table live = true ∧
    ∀ receiver : JobPublication.DestinationObservation Artifact String,
      (∀ path row, live[path]? = some row → receiver.resolve path = some (row.artifact path) ∧
        receiver.references (row.artifact path) = {p | p ∈ row.references}) →
      (∀ path ∈ claim.table.toList.map Prod.fst, ∀ artifact,
        receiver.resolve path = some artifact → artifact ∈ receiver.accepted) →
      let recorded := recordedView claim.table
      let reachable := referenceClosure recorded.resolved.refersTo {claim.root}
      referenceClosure receiver.resolved.refersTo {claim.root} = reachable ∧ reachable ⊆ receiver.accepted ∧
        Set.EqOn (fun x => receiver.resolve x.path) some reachable ∧
        Set.EqOn receiver.references recorded.references reachable ∧
        ∀ lost : Set Artifact, usable receiver.resolved.refersTo (receiver.accepted \ lost) {claim.root} ↔
          Disjoint reachable lost

/-- Every positive reply carries the same graph guarantee, including a
probe or observation after a lost reply. The transfer supplies no proof
of continued custody. -/
public theorem openCallWith_graph {transfer : Transfer}
    (opened : openCallWith order registry transfer a = .ok call b)
    (accepted : call q s = .ok ⟨echoed, .confirmed report⟩ t) :
    ∃ claim, order.check = .ok claim ∧
      ∃ result : Confirmed claim, encode result.retained = .ok report ∧
        VerifiedGraph registry result := by
  obtain ⟨_, _, _, claim, checked, _, _, result, encoded, _, _, _, _, captured⟩ :=
    openCallWith_confirmed opened accepted
  obtain ⟨_, _, _, _, _, _, _, _, _, first, left, verify, last, same⟩ := capture_calls captured
  have rows := of_decide_eq_true result.exactMetadata; rw [← rows] at verify
  refine ⟨claim, checked, result, encoded, _, _, _, _, _, _, _, captured,
    first, left, verify, last, same, fun receiver registered trusted => ?_⟩
  rw [rows] at trusted
  obtain ⟨graph, available, resolves, references⟩ :=
    named_receipt_graph result (Joint.verified_rows same registered trusted)
  exact ⟨graph, available, resolves, references, fun lost => by
    rw [usable_iff, graph, Set.subset_sdiff, and_iff_right available]⟩

/-- The final verification and registrations of a confirmed cache install
determine the graph reachable from the claimed root, including its lookup.
The caller supplies a single faithful receiving view of these two calls. -/
public theorem openCall_graph
    (opened : openCall order registry origin a = .ok call b)
    (action : q.action = .install)
    (accepted : call q s = .ok ⟨echoed, .confirmed report⟩ t) :
    ∃ claim, order.check = .ok claim ∧ CacheInstallation order claim registry origin report s t ∧
      ∃ result : Confirmed claim, encode result.retained = .ok report ∧
        VerifiedGraph registry result := by
  unfold openCall at opened
  obtain ⟨_, _, _, claim, checked, _, _, steps⟩ := openCallWith_install opened action accepted
  obtain ⟨other, selected, result, encoded, graph⟩ := openCallWith_graph opened accepted
  cases Except.ok.inj (selected.symm.trans checked)
  exact ⟨claim, checked, cache_installation steps, result, encoded, graph⟩

end Hydra.Store.NamedReceipt.Receiver
