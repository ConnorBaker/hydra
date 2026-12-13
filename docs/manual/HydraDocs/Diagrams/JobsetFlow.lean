import HydraDocs.Diagrams.Flow
import HydraDocs.Diagrams.FlowData

namespace HydraDocs.JobsetFlow

private def box (r : Role) : Flow.Box :=
  let (title, label) := role r
  let (x, y, width) := match r with
    | .request => (84, 28, 146)
    | .input => (426, 28, 146)
    | .evaluation => (255, 108, 144)
    | .scheduling => (255, 188, 144)
    | .grant => (255, 268, 144)
    | .realization => (255, 364, 144)
    | .notifications => (84, 308, 146)
    | .destination => (84, 364, 146)
    | .history => (426, 268, 146)
    | .publication => (255, 444, 160)
  ⟨title, label, x, y, width⟩

private def route (e : Contribution) : Flow.Route :=
  let title := contribution e
  match e with
  | .policy => { title, x := 84, y := 76, start := .bottom, finish := .left, via := [(84, 108)] }
  | .snapshot => { title, x := 426, y := 76, start := .bottom, finish := .right, via := [(426, 108)] }
  | .job => { title, x := 204, y := 148, start := .bottom, finish := .top }
  | .proposal => { title, x := 216, y := 228, start := .bottom, finish := .top }
  | .assignment => { title, x := 206, y := 324, start := .bottom, finish := .top }
  | .notice => { title, x := 114, y := 254, start := .left, finish := .top, via := [(84, 268)] }
  | .membership =>
    { title, x := 426, y := 200, start := .bottom, finish := .top,
      via := [(298, 148), (426, 148)], startOffset := 43 }
  | .citation => { title, x := 426, y := 362, start := .bottom, finish := .right, via := [(426, 444)] }
  | .outputs => { title, x := 220, y := 404, start := .bottom, finish := .top }
  | .availability => { title, x := 84, y := 412, start := .bottom, finish := .left, via := [(84, 444)] }

/-- Each contribution supplies the endpoints. The drawing supplies only their positions. -/
def diagram : Flow.Graph :=
  Flow.graph 510 472 roles overview box (fun e => (e.source, e.target, route e))

end HydraDocs.JobsetFlow
