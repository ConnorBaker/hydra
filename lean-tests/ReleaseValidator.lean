import HydraExecutionLaws.ReleaseValidator

open Hydra.Release.Validator

namespace ReleaseCheck

def x : Path := ["a.b"]
def y : Path := ["a", "b"]
def first : Attempt := ("producer", 12, 0)
def retry : Attempt := ("producer", 12, 1)
def later : Attempt := ("producer", 13, 0)
def src : Source := ("pin", "inputs", "origin")
def nextSrc : Source := ("pin2", "inputs2", "origin")

def expected : Manifest :=
  ⟨[(x, "dev"), (y, "out")], [(first, src, 4), (retry, src, 4), (later, nextSrc, 5)],
    "registry", ("receiver", 7)⟩

def lib : Job := ⟨4, "one.drv", "dev", "library"⟩
def app : Job := ⟨8, "two.drv", "out", "application"⟩
def scan (a : Attempt) : Scan :=
  ⟨a, if a = later then nextSrc else src, [(y, .ok app), (x, .ok lib)], [x, y], true⟩

def registration (a : Attempt) (s : Source) (n : Path) (j : Job) (k : UInt64) :
    Origin × Binding := (⟨a, n, j.output⟩, j.ordinal, (s, j), ⟨k, 0⟩)

def rows : List (Origin × Binding) :=
  [registration first src x lib 1, registration first src y app 2,
   registration retry src x lib 3, registration retry src y app 4,
   registration later nextSrc x lib 5, registration later nextSrc y app 6]

def receipt (j : Job) (k : UInt64) : Receipt := ⟨⟨k, 0⟩, j, j.artifact⟩

def observed : Observations :=
  ⟨scan, some ∘ scan, ⟨"registry", 7, rows⟩,
    ⟨"registry", [receipt lib 1, receipt lib 3, receipt lib 5]⟩,
    ⟨"registry", [receipt app 2, receipt app 4]⟩,
    ⟨("receiver", 7), [("library", ["runtime"]), ("application", []), ("runtime", [])]⟩⟩

#guard (validate expected observed).map (fun (a, rs) => (a, rs.map fun (n, r) => (n, r.key.request))) ==
  [(first, [(x, 1), (y, 2)]), (retry, [(x, 3), (y, 4)])]
#guard current expected { observed with right.successes := receipt app 6 :: observed.right.successes }
  == [later]

def single : Manifest := { expected with candidates := [(first, src, 4)] }

#guard current single observed == [first]
#guard (current single { observed with right.scope := "other" }).isEmpty
#guard (current single { observed with registry.scope := "other" }).isEmpty
#guard (current single { observed with right.successes := [receipt app 4] }).isEmpty
#guard (current single { observed with right.successes := [{ receipt app 2 with key := ⟨2, 1⟩ }] }).isEmpty
#guard (current single { observed with right.successes := [{ receipt app 2 with artifact := "runtime" }] }).isEmpty
#guard (current single { observed with registry.next := 6 }).isEmpty
#guard (current single { observed with registry.rows := registration retry src y app 2 :: rows.take 2 }).isEmpty
#guard (current single { observed with history := fun _ => none }).isEmpty
#guard (current { single with candidates := [(first, nextSrc, 4)] } observed).isEmpty
#guard (current { single with selection := [(x, "out"), (y, "out")] } observed).isEmpty
#guard (current { single with selection := [(x, "dev"), (x, "dev")] } observed).isEmpty
#guard (current single { observed with destination.cut := ("receiver", 6) }).isEmpty
#guard (current single { observed with destination.objects := observed.destination.objects.take 2 }).isEmpty

def rescan (s : Scan) : Observations := { observed with scan := fun _ => s, history := fun _ => some s }

#guard (current single (rescan (scan retry))).isEmpty
#guard (current single (rescan { scan first with coverage := [x] })).isEmpty
#guard (current single (rescan { scan first with succeeded := false })).isEmpty
#guard (current single (rescan { scan first with reports := [(x, .ok lib), (y, .error ())] })).isEmpty
#guard (current single { rescan { scan first with reports := [(x, .ok lib)] } with
  right.successes := [] }).isEmpty

-- Even internally consistent bindings cannot reuse a report ordinal.
def duplicate : Job := { app with ordinal := lib.ordinal }
#guard (current single { rescan { scan first with reports := [(x, .ok lib), (y, .ok duplicate)] } with
  registry.rows := [registration first src x lib 1, registration first src y duplicate 2]
  right.successes := [receipt duplicate 2] }).isEmpty

-- Each singleton publishes at its own cut. Neither cut supports both jobs.
def before : Observations := { observed with
  destination.objects := [("library", ["runtime"]), ("runtime", [])] }
def after : Observations := { observed with destination := ⟨("receiver", 8), [("application", [])]⟩ }
def newer : Manifest := { single with destination := ("receiver", 8) }

def isolate (o : Observations) (n : Path) (j : Job) : Observations :=
  { rescan { scan first with reports := [(n, .ok j)] } with destination := o.destination }

#guard current { single with selection := [(x, "dev")] } (isolate before x lib) == [first]
#guard current { newer with selection := [(y, "out")] } (isolate after y app) == [first]
#guard (current single before).isEmpty
#guard (current newer after).isEmpty

end ReleaseCheck
