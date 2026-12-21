module

public import HydraWorkerRecovery.TerminationEvidence
public import HydraWorkerRecovery.WorkerInstance

/-! Round-trip, injectivity, actor-binding, and non-termination rejection laws
for `Hydra.Agent.TerminationEvidence`. -/

namespace Hydra.Agent.TerminationEvidence

private theorem not_colon_of_all {s : String}
    (h : s.toList.all (fun c => c.isAlphanum || c == '.' || c == '_' || c == '-') = true) :
    ':' ∉ s.toList := by
  intro hmem
  have hc := List.all_eq_true.mp h ':' hmem
  revert hc
  decide

private theorem not_colon_of_validToken {s : String} (h : validToken s = true) :
    ':' ∉ s.toList := by
  simp only [validToken, Bool.and_eq_true] at h
  exact not_colon_of_all h.2

private theorem not_colon_of_workerInstance (actor : WorkerInstance) :
    ':' ∉ actor.text.toList := by
  have h := actor.checked
  simp only [WorkerInstance.valid, Bool.and_eq_true] at h
  exact not_colon_of_all h.2

private theorem toString_self (s : String) : toString s = s := rfl

/-- Rendering pod termination evidence splits into the exact 2-element colon sequence. -/
public theorem render_split_pod (actor : WorkerInstance) :
    ((TerminationEvidence.podTerminated actor).render.split ':').toList.map String.Slice.copy =
      ["pod-terminated", actor.text] := by
  unfold TerminationEvidence.render
  rw [String.toList_split_char]
  have h1 : ("pod-terminated:" : String).toList = "pod-terminated".toList ++ [':'] := by decide
  have h2 : ':' ∉ ("pod-terminated" : String).toList := by decide
  simp only [toString_self, String.toList_append, h1, List.append_assoc, List.cons_append,
    List.nil_append]
  rw [List.splitOn_append_cons_self_of_not_mem h2,
    List.splitOn_eq_singleton (not_colon_of_workerInstance actor)]
  simp

/-- Rendering host termination evidence splits into the exact 5-element colon sequence. -/
public theorem render_split_host {provider instanceId proof : String} {actor : WorkerInstance}
    (hp : validProvider provider = true) (hi : validInstanceId instanceId = true)
    (hpr : validProof proof = true) :
    ((TerminationEvidence.hostTerminated provider instanceId actor proof hp hi hpr).render.split ':').toList.map String.Slice.copy =
      ["host-terminated", provider, instanceId, actor.text, proof] := by
  unfold TerminationEvidence.render
  rw [String.toList_split_char]
  have hp' : ':' ∉ provider.toList := not_colon_of_validToken (Bool.and_eq_true _ _ |>.mp hp).1
  have hi' : ':' ∉ instanceId.toList := not_colon_of_validToken (Bool.and_eq_true _ _ |>.mp hi).1
  have hpr' : ':' ∉ proof.toList := not_colon_of_validToken (Bool.and_eq_true _ _ |>.mp hpr).1
  have h1 : ("host-terminated:" : String).toList = "host-terminated".toList ++ [':'] := by decide
  have h2 : (":" : String).toList = [':'] := by decide
  have h3 : ':' ∉ ("host-terminated" : String).toList := by decide
  simp only [toString_self, String.toList_append, h1, h2, List.append_assoc, List.cons_append,
    List.nil_append]
  rw [List.splitOn_append_cons_self_of_not_mem h3,
    List.splitOn_append_cons_self_of_not_mem hp',
    List.splitOn_append_cons_self_of_not_mem hi',
    List.splitOn_append_cons_self_of_not_mem (not_colon_of_workerInstance actor),
    List.splitOn_eq_singleton hpr']
  simp

private theorem workerInstance_parse_self (actor : WorkerInstance) :
    WorkerInstance.parse actor.text = .ok actor := by
  unfold WorkerInstance.parse
  simp [actor.checked]

private theorem render_not_empty (ev : TerminationEvidence) : ev.render.isEmpty = false := by
  have hne : ev.render ≠ "" := by
    intro h
    have hsplit : ((ev.render.split ':').toList.map String.Slice.copy).length = 1 := by
      rw [h, String.toList_split_char]
      simp [List.splitOn_nil]
    cases ev with
    | podTerminated actor =>
      rw [render_split_pod] at hsplit
      simp at hsplit
    | hostTerminated provider instanceId actor proof hp hi hpr =>
      rw [render_split_host hp hi hpr] at hsplit
      simp at hsplit
  cases hEmpty : ev.render.isEmpty with
  | false => rfl
  | true => exact absurd (String.isEmpty_iff.mp hEmpty) hne

/-- Parsing rendered termination evidence recovers the original value exactly. -/
public theorem parse_render (ev : TerminationEvidence) :
    TerminationEvidence.parse ev.render = .ok ev := by
  cases ev with
  | podTerminated actor =>
    unfold TerminationEvidence.parse
    simp only [render_not_empty, Bool.false_eq_true, ↓reduceIte, render_split_pod,
      workerInstance_parse_self]
  | hostTerminated provider instanceId actor proof hp hi hpr =>
    unfold TerminationEvidence.parse
    simp only [render_not_empty, Bool.false_eq_true, ↓reduceIte, render_split_host hp hi hpr,
      hp, hi, hpr, ↓reduceDIte, workerInstance_parse_self]

/-- Rendered termination evidence uniquely determines the typed evidence value. -/
public theorem render_injective {a b : TerminationEvidence}
    (h : a.render = b.render) : a = b := by
  have ha := parse_render a
  have hb := parse_render b
  rw [h] at ha
  rw [ha] at hb
  exact Except.ok.inj hb

/-- `parseFor expected` succeeds only when the parsed evidence binds `expected`. -/
public theorem parseFor_boundActor {expected : WorkerInstance} {raw : String}
    {ev : TerminationEvidence}
    (h : TerminationEvidence.parseFor expected raw = .ok ev) :
    ev.boundActor = expected := by
  unfold TerminationEvidence.parseFor at h
  cases hp : TerminationEvidence.parse raw with
  | error e => simp [hp] at h
  | ok parsed =>
    simp only [hp] at h
    split at h
    · rename_i heq
      cases h
      exact beq_iff_eq.mp heq
    · simp at h

/-- Parsing rendered evidence for its own bound actor succeeds with the original value. -/
public theorem parseFor_render (ev : TerminationEvidence) :
    TerminationEvidence.parseFor ev.boundActor ev.render = .ok ev := by
  unfold TerminationEvidence.parseFor
  simp [parse_render]

/-- Empty strings are rejected as termination evidence. -/
public theorem parse_empty :
    TerminationEvidence.parse "" = .error "empty termination evidence" := by
  have hempty : ("" : String).isEmpty = true := String.isEmpty_iff.mpr rfl
  simp [TerminationEvidence.parse, hempty]

/-- Any string whose colon-separated head is neither `"pod-terminated"` nor
`"host-terminated"` is rejected. -/
public theorem parse_rejects_bad_prefix {raw : String}
    (hnotPod : ((raw.split ':').toList.map String.Slice.copy).head? ≠ some "pod-terminated")
    (hnotHost : ((raw.split ':').toList.map String.Slice.copy).head? ≠ some "host-terminated") :
    ∃ err, TerminationEvidence.parse raw = .error err := by
  unfold TerminationEvidence.parse
  by_cases hempty : raw.isEmpty = true
  · exact ⟨"empty termination evidence", by simp [hempty]⟩
  · simp only [hempty, Bool.false_eq_true, ↓reduceIte]
    split
    · next heq => exact absurd (by simp [heq]) hnotPod
    · next heq => exact absurd (by simp [heq]) hnotHost
    · split <;> exact ⟨_, rfl⟩
    · exact ⟨"invalid termination evidence", rfl⟩

/-- Any `host-terminated` evidence carrying a liveness/timeout token in its
provider, instance ID, or proof field is rejected. -/
public theorem parse_rejects_host_nonTermination {raw provider instanceId actorText proof : String}
    (hsplit : (raw.split ':').toList.map String.Slice.copy =
      ["host-terminated", provider, instanceId, actorText, proof])
    (hbad : isNonTerminationToken provider = true ∨
      isNonTerminationToken instanceId = true ∨
      isNonTerminationToken proof = true) :
    ∃ err, TerminationEvidence.parse raw = .error err := by
  unfold TerminationEvidence.parse
  by_cases hempty : raw.isEmpty = true
  · exact ⟨"empty termination evidence", by simp [hempty]⟩
  · simp only [hempty, Bool.false_eq_true, ↓reduceIte, hsplit]
    by_cases hp : validProvider provider = true
    · by_cases hi : validInstanceId instanceId = true
      · simp only [hp, hi, ↓reduceDIte]
        have hbadProof : isNonTerminationToken proof = true := by
          rcases hbad with h1 | h2 | h3
          · simp [validProvider, h1] at hp
          · simp [validInstanceId, h2] at hi
          · exact h3
        have hpr : ¬ validProof proof = true := by simp [validProof, hbadProof]
        cases WorkerInstance.parse actorText with
        | ok actor => exact ⟨"invalid termination proof", by simp [hpr]⟩
        | error e => exact ⟨e, by simp⟩
      · exact ⟨"invalid termination instance id", by simp [hp, hi]⟩
    · exact ⟨"invalid termination provider", by simp [hp]⟩

private theorem reject_single_token (s : String)
    (hc : ':' ∉ s.toList) (h1 : s ≠ "pod-terminated") (h2 : s ≠ "host-terminated") :
    ∃ err, TerminationEvidence.parse s = .error err := by
  apply parse_rejects_bad_prefix <;>
    (rw [String.toList_split_char, List.splitOn_eq_singleton hc]; simp [h1, h2])

private theorem reject_prefixed (raw p rest : String)
    (hlist : raw.toList = p.toList ++ ':' :: rest.toList)
    (hc : ':' ∉ p.toList) (h1 : p ≠ "pod-terminated") (h2 : p ≠ "host-terminated") :
    ∃ err, TerminationEvidence.parse raw = .error err := by
  apply parse_rejects_bad_prefix <;>
    (rw [String.toList_split_char, hlist, List.splitOn_append_cons_self_of_not_mem hc]; simp [h1, h2])

private theorem reject_host_5 (raw p i a pr : String)
    (hlist : raw.toList =
      "host-terminated".toList ++ ':' :: p.toList ++ ':' :: i.toList ++ ':' :: a.toList ++ ':' :: pr.toList)
    (hp : ':' ∉ p.toList) (hi : ':' ∉ i.toList) (ha : ':' ∉ a.toList) (hpr : ':' ∉ pr.toList)
    (hbad : isNonTerminationToken p = true ∨ isNonTerminationToken i = true ∨ isNonTerminationToken pr = true) :
    ∃ err, TerminationEvidence.parse raw = .error err := by
  apply parse_rejects_host_nonTermination (provider := p) (instanceId := i) (actorText := a) (proof := pr)
  · rw [String.toList_split_char, hlist]
    have hhost : ':' ∉ ("host-terminated" : String).toList := by decide
    simp only [List.append_assoc, List.cons_append]
    rw [List.splitOn_append_cons_self_of_not_mem hhost,
      List.splitOn_append_cons_self_of_not_mem hp,
      List.splitOn_append_cons_self_of_not_mem hi,
      List.splitOn_append_cons_self_of_not_mem ha,
      List.splitOn_eq_singleton hpr]
    simp
  · exact hbad

/-- Concrete liveness, healthcheck, timeout, and empty evidence strings are rejected. -/
public theorem parse_rejects_nonTermination :
    (∃ err, TerminationEvidence.parse "" = .error err) ∧
    (∃ err, TerminationEvidence.parse "timeout" = .error err) ∧
    (∃ err, TerminationEvidence.parse "timeout:worker-1" = .error err) ∧
    (∃ err, TerminationEvidence.parse "healthcheck:worker-1" = .error err) ∧
    (∃ err, TerminationEvidence.parse "health-check:worker-1" = .error err) ∧
    (∃ err, TerminationEvidence.parse "unreachable:worker-1" = .error err) ∧
    (∃ err, TerminationEvidence.parse "probe-failed:worker-1" = .error err) ∧
    (∃ err, TerminationEvidence.parse "heartbeat-timeout:worker-1" = .error err) ∧
    (∃ err, TerminationEvidence.parse "liveness:worker-1" = .error err) ∧
    (∃ err, TerminationEvidence.parse "readiness:worker-1" = .error err) ∧
    (∃ err, TerminationEvidence.parse "host-terminated:aws:i-1:worker-1:timeout" = .error err) ∧
    (∃ err, TerminationEvidence.parse "host-terminated:aws:i-1:worker-1:healthcheck" = .error err) ∧
    (∃ err, TerminationEvidence.parse "host-terminated:aws:i-1:worker-1:unreachable" = .error err) ∧
    (∃ err, TerminationEvidence.parse "host-terminated:aws:i-1:worker-1:TIMEOUT" = .error err) ∧
    (∃ err, TerminationEvidence.parse "host-terminated:timeout:i-1:worker-1:sigkill" = .error err) ∧
    (∃ err, TerminationEvidence.parse "host-terminated:aws:unreachable:worker-1:sigkill" = .error err) := by
  refine ⟨⟨_, parse_empty⟩, ?_⟩
  refine ⟨reject_single_token _ (by decide) (by decide) (by decide), ?_⟩
  refine ⟨reject_prefixed _ "timeout" "worker-1" (by decide) (by decide) (by decide) (by decide), ?_⟩
  refine ⟨reject_prefixed _ "healthcheck" "worker-1" (by decide) (by decide) (by decide) (by decide), ?_⟩
  refine ⟨reject_prefixed _ "health-check" "worker-1" (by decide) (by decide) (by decide) (by decide), ?_⟩
  refine ⟨reject_prefixed _ "unreachable" "worker-1" (by decide) (by decide) (by decide) (by decide), ?_⟩
  refine ⟨reject_prefixed _ "probe-failed" "worker-1" (by decide) (by decide) (by decide) (by decide), ?_⟩
  refine ⟨reject_prefixed _ "heartbeat-timeout" "worker-1" (by decide) (by decide) (by decide) (by decide), ?_⟩
  refine ⟨reject_prefixed _ "liveness" "worker-1" (by decide) (by decide) (by decide) (by decide), ?_⟩
  refine ⟨reject_prefixed _ "readiness" "worker-1" (by decide) (by decide) (by decide) (by decide), ?_⟩
  refine ⟨reject_host_5 _ "aws" "i-1" "worker-1" "timeout" (by decide)
    (by decide) (by decide) (by decide) (by decide)
    (.inr (.inr (by simp only [isNonTerminationToken, String.toLower, String.toList_map]; decide))), ?_⟩
  refine ⟨reject_host_5 _ "aws" "i-1" "worker-1" "healthcheck" (by decide)
    (by decide) (by decide) (by decide) (by decide)
    (.inr (.inr (by simp only [isNonTerminationToken, String.toLower, String.toList_map]; decide))), ?_⟩
  refine ⟨reject_host_5 _ "aws" "i-1" "worker-1" "unreachable" (by decide)
    (by decide) (by decide) (by decide) (by decide)
    (.inr (.inr (by simp only [isNonTerminationToken, String.toLower, String.toList_map]; decide))), ?_⟩
  refine ⟨reject_host_5 _ "aws" "i-1" "worker-1" "TIMEOUT" (by decide)
    (by decide) (by decide) (by decide) (by decide)
    (.inr (.inr (by simp only [isNonTerminationToken, String.toLower, String.toList_map]; decide))), ?_⟩
  refine ⟨reject_host_5 _ "timeout" "i-1" "worker-1" "sigkill" (by decide)
    (by decide) (by decide) (by decide) (by decide)
    (.inl (by simp only [isNonTerminationToken, String.toLower, String.toList_map]; decide)), ?_⟩
  exact reject_host_5 _ "aws" "unreachable" "worker-1" "sigkill" (by decide)
    (by decide) (by decide) (by decide) (by decide)
    (.inr (.inl (by simp only [isNonTerminationToken, String.toLower, String.toList_map]; decide)))

end Hydra.Agent.TerminationEvidence
