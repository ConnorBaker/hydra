module

import all HydraJobsetApi.Service
import all HydraJobsetApi.Service.Types.Core
import all HydraJobsetApi.Service.Types.Activity
import all HydraWebGatewayLaws.Jobsets.NativeAttribution.Browser
import all HydraWebGatewayLaws.Http.Endpoint
import all HydraWeb.Jobsets.Durable
import all HydraWebGatewayLaws.Jobsets.ReadObservation
import all HydraRegistryLaws.Protocol.JobsetRegistration.Promotion
import all HydraRegistryLaws.Protocol.JobsetRegistration
import all HydraRegistryLaws.Protocol.JobsetRegistryRead
import all HydraAuthority.AuthorityPromotion
import all HydraWebLocal.Jobsets.Definition
import all HydraJobsetApi.Protocol.JobsetGateway.Core
import all HydraJobsetApi.Service.Types.Port
import all HydraWebLocal.Http
import all HydraFoundation.Config

/-!
A protected trigger can be replayed and read at its original epoch. This
uses the actual POST and GET handlers on one minimal registry. The resolver
and Ensure throw, so fresh registration cannot explain replay. Also read
the same invocation in a different epoch; this must not select a run.

The former correspondence implicitly asked for an epochless POST success
and an epoch-bearing GET of the same registration. A theorem about that
pair can typecheck even though no such pair of observations is possible.
-/
namespace Hydra.Web.Jobsets.EpochCheck
open Lean Hydra.WP DurableService Hydra.Web.Http Hydra.Web.Http.Observation
open Hydra.Web.Http.ReadRecovery Hydra.Web.Jobsets.NativeAttribution
open Hydra.Protocol.JobsetRegistration
open Hydra.Protocol.JobsetRegistryRead (observe)
private abbrev Raw := Controller.JobsetRunRegistry.Run ByteArray ByteArray
private abbrev Input := Service.Command (ByteArray × ByteArray) ByteArray ByteArray
private abbrev Log := Hydra.AuthorityPromotion.State (ByteArray × Raw)
private abbrev Port := Controller.JobsetRunRegistry.Registry ByteArray ByteArray ByteArray ByteArray
private def job : Jobset := ⟨"demo", "one", true, "src", #[], #[⟨["job"], "out"⟩]⟩
private def scope := ("demo", "one")
private def addr := scopeBytes scope
private def key := "x".toUTF8
private def binding : LaunchBinding := ⟨job.source, job.arguments, job.selections,
  { profile := "jobs", journalSource := "{}".toUTF8, historyEpoch := some "213" }⟩
private def raw : Raw := ⟨forceBytes false, (toJson binding).compress.toUTF8, ⟨4, 0⟩⟩
private def r : Matched scope "x" false := ⟨⟨scope, "x", false, raw.attempt, binding, none⟩, rfl, rfl, rfl⟩
private def command : Input := ⟨⟨(addr,key),raw.request⟩,raw.binding⟩
private def issued (cmd : Input) (t : Evaluator.Journal.Attempt) := cmd = command ∧ t = raw.attempt
private def empty : Log := ⟨⟨0, []⟩, [], List.prefix_rfl⟩
private theorem commit : Promotion.Commit issued addr empty 0 (key,raw) where
  fence := rfl
  accepted := ⟨command, ⟨fun _ => none, fun _ _ => some raw.attempt⟩, ⟨rfl, rfl⟩, rfl,
    fun _ _ => by change none = some _ ↔ _ ∈ ([] : List (ByteArray × Raw)); simp, rfl⟩
  positive := by change 0 < (4:UInt64).toNat; decide
  later := by intro _ h; cases h

private def cut : Promotion.Cut issued addr where
  active := commit.protectedState
  reached := ⟨empty, rfl, .tail (.single (.append commit)) (.protect ⟨rfl, (empty.append 0 [(key,raw)]).covers, List.prefix_rfl⟩)⟩
  rows := [(key,raw)]
  epoch := 0
  served := ⟨rfl, List.prefix_rfl, List.prefix_rfl⟩
private def view := Promotion.snapshot (issued := issued) fun s =>
  if same : s = addr then same.symm ▸ cut
  else ⟨empty, ⟨empty, rfl, .refl⟩, [], 0, rfl, List.prefix_rfl, List.prefix_rfl⟩

private theorem serves : Serves issued commit.protectedState addr view :=
  ⟨cut, .refl, by simp [view, Promotion.snapshot]⟩

private def port : Port where
  ensure _ _ _ _ := throw (IO.userError "unexpected fresh write")
  lookup s k := pure (observe view (.lookup s k))
  latest s := pure (observe view (.latest s))
  inventory s := pure (observe view (.inventory s))
  page s a n := pure (observe view (.page s a n))
private def durable : DurableService := ⟨#[job],port,fun _ => throw (IO.userError "unexpected resolver"),none⟩
private def wake (_ : DurableReceipt) : BaseIO Bool := pure false
private def build : Jobset.Build :=
  { selection := ⟨["job"], "out"⟩, status := .pending, derivationPath := "/test/job.drv" }
private def showRun (a : DurableReceipt) : Displayed a :=
  ⟨{ id := a.attempt.invocation.toNat, source := a.binding.source, builds := #[build] }, rfl, rfl⟩
private def reader (a : DurableReceipt) : IO (Displayed a) := pure (showRun a)
private def first := durable.gateway (pure #[]) (fun _ _ => pure none) wake
private def front : Hydra.Jobset.Service := {first with run := durable.readHistory #[job] reader}
private def answer (epochValid : ¬ "213".trimAscii.isEmpty = true) :
    { x // Hydra.Jobset.RunDetail.corresponds "demo" "one" "213" 4 x } :=
  ⟨⟨"demo","one","213",binding.selections,(showRun r.val).val,none⟩,rfl,rfl,rfl,rfl,epochValid,rfl⟩
private def body := r#"{"force":false,"triggerId":"x"}"#.toUTF8

private def Observations (s : World) (epochValid : ¬ "213".trimAscii.isEmpty = true) : Prop :=
  Protects commit.protectedState durable port "demo" "one" "x" false true s ∧
  Serves issued commit.protectedState addr view ∧
  Trigger.submit first "demo" "one" body s = .ok (Trigger.reply (.registered 4 true (some "213"))) s ∧
  Historical.read front "demo" "one" "213" "4" s = .ok (.ok, toJson (answer epochValid).val) s ∧
  durable.readHistory #[job] reader "demo" "one" "214" 4 s = .ok none s ∧
  ∃ row : Matched scope "x" false, ∃ shown : Displayed row.val,
    durable.register scope "x" false s = .ok (.accepted row.val true) s ∧
    row.val.binding.producer.historyEpoch = some "213" ∧ reader row.val s = .ok shown s ∧
    shown.val.builds = #[build]

private theorem replay (s : World) (valid : ¬ "x".trimAscii.isEmpty = true)
    (epochValid : ¬ "213".trimAscii.isEmpty = true) (idOK : "4".toNat? = some 4)
    (canonical : toString (4:Nat) = "4") (decoded : Decodes scope "x" raw r.val)
    (parse : Trigger.decode body = .ok (false,some "x")) : Observations s epochValid := by
  have used : durable.Uses port := rfl
  have ep : r.val.binding.producer.historyEpoch.all (fun e => !e.trimAscii.isEmpty) = true := by
    change (!"213".trimAscii.isEmpty) = true; simp [epochValid]
  have saved : (key,raw) ∈ commit.protectedState.protectedLog := saved_commit commit
  have point : port.lookup addr key s = .ok (observe view (.lookup addr key)) s := EIO.pure_eq _ _
  have invoked : dispatch first (.trigger "demo" "one" false (some "x")) s =
      .ok (.observed (.registered 4 true (some "213"))) s :=
    by
    have h := (protected_trigger (p := "demo") (n := "one") (force := false) (list := pure #[])
      (read := fun _ _ => pure none) (wake := wake) valid used serves saved point).2 rfl r ep decoded
    rw [show wake r.val s = ⟨false, s⟩ from Hydra.WP.BaseIO.pure_eq ..] at h; exact h
  have covered : Protects commit.protectedState durable port "demo" "one" "x" false true s := by
    rw [lookup_saved serves saved] at point
    rintro _ _ ⟨_, ⟨found,_⟩ | ⟨_,_,_,miss,_⟩⟩
    · cases point.symm.trans found; exact saved
    · cases point.symm.trans miss
  have page : port.page addr 3 1 s = .ok (observe view (.page addr 3 1)) s := EIO.pure_eq _ _
  have inventory : durable.inventoryPage scope 3 1 s = .ok #[r.val] s := by
    have one : observe view (.page addr 3 1) = #[(key,raw)] := protected_page serves saved
    rw [one] at page
    exact singleton used decoded page
  have refused : durable.readHistory #[job] reader "demo" "one" "214" 4 s = .ok none s := by
    apply history_refused (by simp [job]) (by decide) (by decide) inventory
    intro row eq
    cases Option.some.inj eq
    exact .inr (by decide)
  have seen : dispatch front (.run "demo" "one" "213" 4) s = .ok (.observed (some (answer epochValid,false))) s := by
    apply (run_iff _).mpr
    exact ⟨(history_iff (jobs := #[job]) (service := durable) (reader := reader)).mpr
      ⟨by simp [job], by decide, by decide, _, s, r.val, showRun r.val, inventory, rfl, rfl, rfl, EIO.pure_eq _ _, rfl⟩,rfl⟩
  obtain ⟨_, row, _, _, shown, registered, _, _, woke, _, _, _, era, _, displayed, detail⟩ := trigger_history
    (first := first) (front := front) (jobs := #[job]) (reader := reader) (wake := wake)
    rfl used invoked covered serves used page rfl seen
  rw [show wake row.val _ = ⟨false, _⟩ from Hydra.WP.BaseIO.pure_eq ..] at woke
  dsimp only at woke
  exact ⟨covered,serves,submit_registered_iff.mpr ⟨_,_,parse,invoked⟩,
    (historical_ok_iff (id := 4) idOK).mpr ⟨canonical,epochValid,answer epochValid,false,seen,rfl⟩,
    refused, row, shown, woke ▸ registered, era, displayed,
    (congrArg (fun x : Jobset.RunDetail => x.run.builds) detail).symm⟩

-- Explicitly handle the codec boundary: Lean's JSON parser and printer use
-- partial definitions. We prove the continuation for their actual returned
-- values; evaluate that each check takes its positive branch with #guard.
private theorem parsed {α : Type} [FromJson α] {txt : String} {x : α}
    (ok : Config.parseJson txt = .ok x) (s : World) : decode txt.toUTF8 s = .ok x s := by
  have back : String.fromUTF8? txt.toUTF8 = some txt := by simp [String.fromUTF8?,txt.isValidUTF8]
  unfold decode; rw [back]; exact IO.ofExcept_ok_iff.mpr ⟨ok,rfl⟩

private theorem decodes
    (submitted : Config.parseJson (toJson false).compress = .ok (Submission.mk false none))
    (launched : Config.parseJson (toJson binding).compress = .ok binding) : Decodes scope "x" raw r.val := by
  refine ⟨rfl, fun s => ?_⟩
  unfold receipt
  rw [EIO.bind_of_ok _ (show decode raw.request s = .ok (Submission.mk false none) s from parsed submitted s),
    EIO.bind_of_ok _ (show decode raw.binding s = .ok binding s from parsed launched s)]
  exact EIO.pure_eq _ _

private def exercised : Option (PLift (∃ h, ∀ s, Observations s h)) :=
  if v : "x".trimAscii.isEmpty then none else
  if e : "213".trimAscii.isEmpty then none else
  if i : "4".toNat? = some 4 then
    if j : toString (4:Nat) = "4" then
      match k : Trigger.decode body with
      | .ok cmd =>
        if c : cmd = (false,some "x") then
          match q : Config.parseJson (α := Submission) (toJson false).compress with
          | .ok ⟨false,none⟩ =>
            match l : Config.parseJson (α := LaunchBinding) (toJson binding).compress with
            | .ok x =>
              if a : x = binding then
                some ⟨⟨e, fun s => replay s v e i j (decodes q (a ▸ l)) (c ▸ k)⟩⟩
              else none
            | .error _ => none
          | _ => none
        else none
      | .error _ => none
    else none
  else none
#guard exercised.isSome
end Hydra.Web.Jobsets.EpochCheck
