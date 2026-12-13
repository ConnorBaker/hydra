import HydraDocs.Diagrams.Flow

/-! Relations in Hydra.JobPublication.mem_cited_publication_iff, specialized
to a positive lookup and one answer at a fixed destination observation. -/

namespace HydraDocs.IdentityFlow

private inductive Node where
  | invocation | membership | jobName
  | source | demand | job
  | outputs | answer | witness
  | destination | certificate | roots
  deriving DecidableEq

private def box : Node → Flow.Box
  | .invocation => ⟨"Invocation", "input-does-not-identify-membership", 90, 30, 130⟩
  | .membership => ⟨"Membership", "job-membership", 320, 30, 124⟩
  | .jobName => ⟨"Job name", "job-membership", 550, 30, 130⟩
  | .source => ⟨"Source input", "discovery-observation", 90, 130, 148⟩
  | .demand => ⟨"Demand", "evidence-demand", 320, 130, 124⟩
  | .job => ⟨"Reported job", "membership-history", 550, 130, 148⟩
  | .outputs => ⟨"Output names", "realization-witness", 90, 230, 148⟩
  | .answer => ⟨"Output map", "attributed-job-publication", 320, 230, 124⟩
  | .witness => ⟨"Interpretation", "dynamic-output-lookup", 550, 230, 148⟩
  | .destination => ⟨"Destination view", "artifact-publication", 90, 330, 160⟩
  | .certificate => ⟨"Certificate", "addressed-closure-certificate", 320, 330, 124⟩
  | .roots => ⟨"Root artifacts", "addressed-reference-closure", 550, 330, 148⟩

private def nodes : List Node :=
  [Node.invocation, .membership, .jobName, .source, .demand, .job,
    .outputs, .answer, .witness, .destination, .certificate, .roots]

example (n : Node) : n ∈ nodes := by cases n <;> decide
example : nodes.Nodup := by decide

private def edges : List (Node × Node × Flow.Route) :=
  [
    -- history.lookup invocation name = some (source, job)
    (.invocation, .membership,
      { title := "by ID", x := 202, y := 30, start := .right, finish := .left }),
    (.jobName, .membership,
      { title := "by name", x := 438, y := 30, start := .left, finish := .right }),
    (.membership, .source,
      { title := "retains", x := 190, y := 80, start := .bottom, finish := .top,
        startOffset := -30, via := [(290, 80), (90, 80)] }),
    (.membership, .job,
      { title := "reports", x := 450, y := 80, start := .bottom, finish := .top,
        startOffset := 30, via := [(350, 80), (550, 80)] }),
    -- interpretation ∈ allowed source job facts
    (.source, .demand,
      { title := "context", x := 209, y := 130, start := .right, finish := .left }),
    (.job, .demand,
      { title := "target", x := 431, y := 130, start := .left, finish := .right }),
    (.demand, .witness,
      { title := "admits", x := 435, y := 180, start := .bottom, finish := .top,
        via := [(320, 180), (550, 180)] }),
    -- answer : names → Artifact, supplied by one interpretation
    (.outputs, .answer,
      { title := "domain", x := 209, y := 230, start := .right, finish := .left }),
    (.witness, .answer,
      { title := "supplies", x := 434, y := 230, start := .left, finish := .right }),
    (.answer, .roots,
      { title := "has range", x := 435, y := 280, start := .bottom, finish := .top,
        via := [(320, 280), (550, 280)] }),
    -- Set.range answer ⊆ certificate, closed and accepted in this view
    (.destination, .certificate,
      { title := "supports", x := 209, y := 330, start := .right, finish := .left }),
    (.certificate, .roots,
      { title := "contains", x := 425, y := 330, start := .right, finish := .left })
  ]

example : (edges.map fun (a, b, _) => (a, b)).Nodup := by decide

/-- The keys and evidence of one attributed publication. -/
def diagram : Flow.Graph :=
  Flow.graph 640 360 nodes edges box id

end HydraDocs.IdentityFlow
