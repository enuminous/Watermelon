import Watermelon.Grid
open Watermelon Watermelon.Grid

def main : IO Unit := do
  IO.println "gamma,omega,width,kick,regime"
  for r in rows do
    for j in kicks do
      let label ← match classify r j with
        | some .interior => pure "interior"
        | some .gap => pure "no regular periodic orbit"
        | some .shell => pure "shell return"
        | none => throw <| IO.userError "undecided grid cell"
      IO.println s!"{r.p.gamma},{r.p.omega},{r.p.width},{j},{label}"
