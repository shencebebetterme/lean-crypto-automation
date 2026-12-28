import CaseStudies.Fanout

/-! A reproducible execution benchmark. No time limit or required ratio. -/
open CryptoAutomation.Symbolic CaseStudies.Fanout

private def source (seed : Nat) : File UInt32 :=
  fun _ j => (1664525 : UInt32) * (seed + j).toUInt32 + 1013904223

-- Keep the state outside the loop. Matching inside a function-valued
-- binding can compile to a fresh execution per output.
@[noinline] private def collect (file : File UInt32) : Array UInt32 :=
  Array.ofFn fun j : Fin 16 => file 0 j.val

-- Each invocation executes the entire program and reads the 16 outputs.
@[noinline] private def compute (cache : Option Nat) (p : List (Write Unit Unit))
    (seed : Nat) : Array UInt32 :=
  let input := source seed
  match cache with
  | none => collect (run add32 input p)
  | some n =>
    let state := Replay.execute n add32 input p
    collect state.read

private def reference (depth seed : Nat) : Array UInt32 := Id.run do
  let mut row := Array.ofFn fun j : Fin 16 => source seed 0 j.val
  for _ in [:depth] do
    let old := row
    row := Array.ofFn fun j : Fin 16 => old[j.val]! + old[(j.val+1)%16]!
  return row

private def check : IO Unit := do
  for d in [0,1,2,6,9,12] do
    for seed in [0,1,0x80000001,0xfffffffe] do
      let expected := reference d seed
      for width in [none, some 0, some 5, some 16, some 23] do
        unless compute width (program d) seed == expected do
          throw (IO.userError s!"mismatch at depth {d}, input {seed}, cache {width}")
  IO.println "Checked 120 output vectors against a separate array loop."

private def batch (p : List (Write Unit Unit)) (cache : Option Nat) (base reps : Nat) :
    IO (Nat × UInt32) := do
  let start ← IO.monoNanosNow
  let mut sum := 0
  for j in [:reps] do
    let row := compute cache p (base + j)
    for x in row do sum := sum + x
  let elapsed := (← IO.monoNanosNow) - start
  return (elapsed / reps, sum)

private def sample (d : Nat) : IO Unit := do
  let p := program d
  let reps := if d < 9 then 128 else 32
  let mut direct := #[]
  let mut cached := #[]
  for i in [:8] do
    let flip := i % 2 == 1
    let (a, u) ← batch p (if flip then some 16 else none) (i*reps) reps
    let (b, v) ← batch p (if flip then none else some 16) (i*reps) reps
    unless u == v do throw (IO.userError "checksum mismatch")
    if i > 0 then
      direct := direct.push (if flip then b else a)
      cached := cached.push (if flip then a else b)
  let cold := direct.qsort (· < ·)
  let hot := cached.qsort (· < ·)
  IO.println s!"{d} {reps} {16*(2^d-1)} {16*d} {cold[3]!} {hot[3]!}"

def main (args : List String) : IO Unit := do
  check
  if args == ["--check"] then return
  unless args.isEmpty do throw (IO.userError "usage: fanout [--check]")
  IO.println "depth repetitions expanded_additions stored_lanes run_ns replay_ns"
  for d in [1,3,6,9,12] do sample d
