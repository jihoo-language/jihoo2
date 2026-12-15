import Examples

/-! Time native calls with the terms already built. No parser, Lake
    invocation or Lean elaboration is inside the timed region. -/

open Jihoo Jihoo.Tm Jihoo.Examples

private inductive Query where
  | proof (a t : Tm)
  | path (a x y p : Tm)
  | cube (a t : Tm) (sides : List Side)
  | composition (a x y z p q : Tm)
  | word (t : Tm)
  | execute (t : Tm)

@[noinline] private def run : Query → Bool
  | .proof a t => (check a t).isOk
  | .path a x y p => (checkPath a x y p).isOk
  | .cube a t sides => (checkCube a t sides).isOk
  | .composition a x y z p q => (composePaths a x y z p q).isOk
  | .word t => (Word.compile t).isOk
  | .execute t => (Jihoo.execute bit t).toOption == some yes.erase

private def elapsed (q : Query) (n : Nat) : IO Nat := do
  let start ← IO.monoNanosNow
  for _ in [:n] do
    unless run q do throw (IO.userError "unexpected rejection during timing")
  return (← IO.monoNanosNow) - start

private def reportTime (name : String) (q : Query) : IO Unit := do
  let mut n := 1
  for _ in [:20] do
    if (← elapsed q n) ≥ 10000000 then break
    n := n * 2
  let mut times : Array Nat := #[]
  for _ in [:7] do times := times.push (← elapsed q n)
  let median := (times.qsort (· < ·))[3]!
  IO.println s!"{name}: {median / n} ns/query (median of 7 × {n})"

-- Reflexivity checks only after computing the chain in the goal.
private def flips (n : Nat) : Tm := n.repeat (fun x => app flip x) yes

def main : IO Unit := do
  reportTime "transitivity" (.proof transitivity compose)
  reportTime "path" (.path sampleType (sample Dim.zero) (sample Dim.one) sweep)
  reportTime "square" (.cube sampleType tile edges)
  reportTime "composition" (.composition observeType (observe Dim.zero Dim.zero)
    (observe Dim.one Dim.zero) (observe Dim.one Dim.one) across upward)
  reportTime "word compilation" (.word (selectAt Dim.zero))
  for n in [8, 32, 128, 512] do
    let t := flips n
    reportTime s!"proof with {n} negations" (.proof (equal t yes) (reflexivity yes))
    reportTime s!"execute {n} negations" (.execute t)
