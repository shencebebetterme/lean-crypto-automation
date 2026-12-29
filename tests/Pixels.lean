import CryptoAutomation

open CryptoAutomation.Pixels

namespace PixelTests

private def src : Tile Nat :=
  (List.range 4).map fun c => (List.range 16).map fun i => c * 16 + i

-- Read from both operands, then read the new register twice in one instruction.
private def mixed : Program :=
  ⟨[⟨1, 3, (List.range 16).map (2 * ·)⟩, ⟨4, 4, (List.range 16).map (31 - ·)⟩], [4, 5, 2, 0]⟩

example : run mixed src =
    some [[16,18,20,22,24,26,28,30,48,50,52,54,56,58,60,62],
          [62,60,58,56,54,52,50,48,30,28,26,24,22,20,18,16],
          [32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47],
          [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]] := by decide +kernel

-- Even an unused instruction must have a legal width, lane and two defined operands.
private def dead (op : Instr) : Program := ⟨[op], [0, 1, 2, 3]⟩

example : run (dead ⟨0, 1, List.range 15⟩) src = none := by decide +kernel
example : run (dead ⟨0, 1, List.replicate 16 32⟩) src = none := by decide +kernel
example : run (dead ⟨0, 4, List.range 16⟩) src = none := by decide +kernel
example : run ⟨[], [0, 1, 2, 4]⟩ src = none := by decide +kernel

private def solid (v : Nat) : Trace :=
  let t := List.replicate 4 (List.replicate 16 v)
  ⟨false, mixed, mixed, t, t, t, t⟩

-- Agreeing byte data is insufficient, and the byte and shape checks are independent.
example : observations (solid 255) = true ∧ check (solid 255) = false := by decide +kernel
example : observations (solid 256) = false := by decide +kernel
example : observations { solid 0 with input := [] } = false := by decide +kernel

#crypto_roots [CryptoAutomation.Pixels.run_map, CryptoAutomation.Pixels.sound,
  CryptoAutomation.Pixels.complete, Correct.routes, Correct.inverse, pipeline_sound]

end PixelTests
