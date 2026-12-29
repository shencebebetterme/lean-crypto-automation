import Std

/-!
Four 16-byte channel registers (a 4×4 tile) ↔ four rows of RGBA pixels.
We interpret straight-line, two-input shuffles and read back the registers
stored to the four distinct destinations. The polymorphic interpreter
lifts one run on coordinates to a routing proof for arbitrary values.
-/

namespace CryptoAutomation.Pixels

abbrev Tile (α : Type) := List (List α)

structure Instr where
  left : Nat
  right : Nat
  mask : List Nat

structure Program where
  code : List Instr
  outputs : List Nat

variable {α β : Type}

def paint (f : α → β) (xs : Tile α) : Tile β := xs.map (List.map f)

@[simp] theorem paint_id (xs : Tile α) : paint id xs = xs := by
  simp [paint, show List.map (id : α → α) = id from funext List.map_id]

/-- Out-of-range reads fail, even when the result would be dead. -/
def gather (xs : List α) (mask : List Nat) : Option (List α) :=
  mask.mapM fun i => xs[i]?

def write (file : Tile α) (op : Instr) : Option (Tile α) := do
  if op.mask.length != 16 then none else
    let a ← file[op.left]?
    let b ← file[op.right]?
    let value ← gather (a ++ b) op.mask
    return file ++ [value]

def run (p : Program) (input : Tile α) : Option (Tile α) := do
  let file ← p.code.foldlM write input
  gather file p.outputs

theorem gather_map (f : α → β) (xs : List α) (is : List Nat) :
    gather (xs.map f) is = (gather xs is).map (List.map f) := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    unfold gather at *
    rw [List.mapM_cons, List.mapM_cons, List.getElem?_map, ih]
    cases xs[i]? <;> cases is.mapM (fun j => xs[j]?) <;> rfl

theorem write_map (f : α → β) (xs : Tile α) (op : Instr) :
    write (paint f xs) op = (write xs op).map (paint f) := by
  unfold write paint
  split
  · rfl
  rw [List.getElem?_map, List.getElem?_map]
  cases xs[op.left]? with
  | none => rfl
  | some a =>
    cases xs[op.right]? with
    | none => rfl
    | some b =>
      change (gather (a.map f ++ b.map f) op.mask).bind _ = (Option.bind (gather (a ++ b) op.mask) _).map _
      rw [← List.map_append, gather_map]
      cases gather (a ++ b) op.mask <;> simp

theorem file_map (f : α → β) (xs : Tile α) (ops : List Instr) :
    ops.foldlM write (paint f xs) = (ops.foldlM write xs).map (paint f) := by
  induction ops generalizing xs with
  | nil => rfl
  | cons op ops ih =>
    rw [List.foldlM_cons, List.foldlM_cons, write_map]
    cases write xs op with
    | none => rfl
    | some ys => exact ih ys

/-- Functoriality includes failures and all intermediate register reads. -/
theorem run_map (p : Program) (f : α → β) (xs : Tile α) :
    run p (paint f xs) = (run p xs).map (paint f) := by
  unfold run
  rw [file_map]
  cases p.code.foldlM write xs with
  | none => rfl
  | some file => exact gather_map (List.map f) file p.outputs

structure Cell where
  row : Nat
  column : Nat
  channel : Nat
  deriving DecidableEq

/-- The first index is the channel. Lane 4y+x holds the pixel at (y,x). -/
def planes : Tile Cell :=
  (List.range 4).map fun c => (List.range 16).map fun i => ⟨i / 4, i % 4, c⟩

/-- The first index is the physical row, with RGBA components interleaved. -/
def rows (bottomUp : Bool) : Tile Cell :=
  (List.range 4).map fun r => (List.range 16).map fun i =>
    ⟨if bottomUp then 3 - r else r, i / 4, i % 4⟩

def lane (xs : Tile α) (reg i : Nat) : Option α :=
  xs[reg]?.bind fun v => v[i]?

theorem planes_at (image : Cell → α) (y x c : Nat) (hy : y < 4) (hx : x < 4) (hc : c < 4) :
    lane (paint image planes) c (4*y+x) = some (image ⟨y, x, c⟩) := by
  unfold lane paint planes
  rw [List.getElem?_eq_getElem (by simpa using hc)]
  simp only [List.getElem_map, List.getElem_range]
  change ((List.map image _)[4*y+x]?) = _
  rw [List.getElem?_eq_getElem (by simp; omega)]
  simp only [List.getElem_map, List.getElem_range, show (4*y+x)/4 = y by omega,
    show (4*y+x)%4 = x by omega]

theorem rows_at (bottomUp : Bool) (image : Cell → α) (r x c : Nat)
    (hr : r < 4) (hx : x < 4) (hc : c < 4) :
    lane (paint image (rows bottomUp)) r (4*x+c) =
      some (image ⟨if bottomUp then 3 - r else r, x, c⟩) := by
  unfold lane paint rows
  rw [List.getElem?_eq_getElem (by simpa using hr)]
  simp only [List.getElem_map, List.getElem_range]
  change ((List.map image _)[4*x+c]?) = _
  rw [List.getElem?_eq_getElem (by simp; omega)]
  simp only [List.getElem_map, List.getElem_range, show (4*x+c)/4 = x by omega,
    show (4*x+c)%4 = c by omega]

def pipeline (p q : Program) (xs : Tile α) : Option (Tile α) :=
  (run p xs).bind (run q)

/-- A useful weaker property. A compensating decoder can satisfy this even
when rows go to the wrong addresses in the intermediate image. -/
theorem pipeline_sound {p q : Program} {ids : Tile Cell}
    (h : pipeline p q ids = some ids) (image : Cell → α) :
    pipeline p q (paint image ids) = some (paint image ids) := by
  unfold pipeline at *
  rw [run_map]
  cases hrun : run p ids with
  | none => rw [hrun] at h; contradiction
  | some mid =>
    rw [hrun] at h
    change run q mid = _ at h
    change run q (paint image mid) = _
    rw [run_map, h]
    rfl

structure Trace where
  bottomUp : Bool
  pack : Program
  unpack : Program
  input : Tile Nat
  packed : Tile Nat
  decoded : Tile Nat
  restored : Tile Nat

/-- The fixed-point test below requires a complete source tile. -/
def Trace.value (s : Trace) (p : Cell) : Nat :=
  (lane s.input p.channel (4*p.row+p.column)).getD 0

def observations (s : Trace) : Bool :=
  decide (s.input = paint s.value planes) &&
  s.input.all (fun v => v.all (· < 256)) &&
  decide (s.packed = paint s.value (rows s.bottomUp)) &&
  decide (s.decoded = s.input) &&
  decide (s.restored = s.input)

/-- Check source coordinates in both directions, independently of byte values. -/
def check (s : Trace) : Bool :=
  decide (run s.pack planes = some (rows s.bottomUp)) &&
  decide (run s.unpack (rows s.bottomUp) = some planes) &&
  observations s

/-- Both programs must work on arbitrary images. The recorded byte arrays
must also be results of the interpreter. Decoding uses an independently
interleaved reference, while restoration consumes the actual packed output. -/
structure Correct (s : Trace) : Prop where
  encode : ∀ (α : Type) (f : Cell → α),
    run s.pack (paint f planes) = some (paint f (rows s.bottomUp))
  decode : ∀ (α : Type) (f : Cell → α),
    run s.unpack (paint f (rows s.bottomUp)) = some (paint f planes)
  roundTrip : ∀ (α : Type) (f : Cell → α),
    pipeline s.pack s.unpack (paint f planes) = some (paint f planes)
  reverseRoundTrip : ∀ (α : Type) (f : Cell → α),
    pipeline s.unpack s.pack (paint f (rows s.bottomUp)) = some (paint f (rows s.bottomUp))
  input : s.input = paint s.value planes
  bytes : ∀ v ∈ s.input, ∀ b ∈ v, b < 256
  packed : run s.pack s.input = some s.packed
  decoded : run s.unpack (paint s.value (rows s.bottomUp)) = some s.decoded
  restored : run s.unpack s.packed = some s.restored

theorem sound (s : Trace) (h : check s = true) : Correct s := by
  simp only [check, observations, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨hp, hu⟩, ⟨⟨⟨⟨hi, hb⟩, packed⟩, decoded⟩, restored⟩⟩ := h
  have enc : ∀ (α : Type) (f : Cell → α),
      run s.pack (paint f planes) = some (paint f (rows s.bottomUp)) := by
    intro α f
    rw [run_map, hp]
    rfl
  have dec : ∀ (α : Type) (f : Cell → α),
      run s.unpack (paint f (rows s.bottomUp)) = some (paint f planes) := by
    intro α f
    rw [run_map, hu]
    rfl
  refine ⟨enc, dec, ?_, ?_, hi, hb, ?_, ?_, ?_⟩
  · intro α f
    rw [pipeline, enc]
    exact dec α f
  · intro α f
    rw [pipeline, dec]
    exact enc α f
  · rw [hi, packed, enc]
  · rw [decoded, hi, dec]
  · rw [restored, hi, packed, dec]

theorem Correct.packed_eq {s : Trace} (h : Correct s) :
    s.packed = paint s.value (rows s.bottomUp) := by
  have hp := h.packed
  rw [h.input, h.encode] at hp
  exact (Option.some.inj hp).symm

theorem Correct.packed_at {s : Trace} (h : Correct s) (r x c : Nat)
    (hr : r < 4) (hx : x < 4) (hc : c < 4) :
    lane s.packed r (4*x+c) = lane s.input c (4*(if s.bottomUp then 3-r else r)+x) := by
  rw [h.packed_eq, h.input, rows_at _ _ _ _ _ hr hx hc, planes_at _ _ _ _ _ hx hc]
  split <;> omega

/-- Completeness makes a negative verdict a refutation of this exact contract. -/
theorem complete (s : Trace) (h : Correct s) : check s = true := by
  simp only [check, observations, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine ⟨⟨?_, ?_⟩, ⟨⟨⟨⟨h.input, h.bytes⟩, h.packed_eq⟩, ?_⟩, ?_⟩⟩
  · simpa using h.encode Cell id
  · simpa using h.decode Cell id
  · have hd := h.decoded
    rw [h.decode, ← h.input] at hd
    exact (Option.some.inj hd).symm
  · have hr := h.restored
    rw [h.packed_eq, h.decode, ← h.input] at hr
    exact (Option.some.inj hr).symm

theorem rejection (s : Trace) (h : check s = false) : ¬Correct s := by
  intro h'
  rw [complete s h'] at h
  contradiction

/- The coordinate formulation above covers every physical 4×16 register
file, including files with repeated values. No default value is needed from
the caller, even when the element type is abstract. -/

def Full (xs : Tile α) : Prop := xs.length = 4 ∧ ∀ v ∈ xs, v.length = 16

theorem Full.read {xs : Tile α} (h : Full xs) (r i : Nat) (hr : r < 4) (hi : i < 16) :
    ∃ a, lane xs r i = some a := by
  have hr' : r < xs.length := h.1.symm ▸ hr
  have hi' : i < xs[r].length := (h.2 _ (List.getElem_mem hr')).symm ▸ hi
  refine ⟨xs[r][i], ?_⟩
  rw [lane, List.getElem?_eq_getElem hr']
  exact List.getElem?_eq_getElem hi'

theorem Full.ext {xs ys : Tile α} (hx : Full xs) (hy : Full ys)
    (h : ∀ r i, r < 4 → i < 16 → lane xs r i = lane ys r i) : xs = ys := by
  apply List.ext_getElem (hx.1.trans hy.1.symm)
  intro r hr hr'
  have lenx := hx.2 xs[r] (List.getElem_mem hr)
  have leny := hy.2 ys[r] (List.getElem_mem hr')
  apply List.ext_getElem (lenx.trans leny.symm)
  intro i hi hi'
  have hl := h r i (hx.1 ▸ hr) (lenx ▸ hi)
  unfold lane at hl
  rw [List.getElem?_eq_getElem hr, List.getElem?_eq_getElem hr'] at hl
  change xs[r][i]? = ys[r][i]? at hl
  rw [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hi'] at hl
  exact Option.some.inj hl

theorem Full.asPlanes {xs : Tile α} (h : Full xs) : ∃ f : Cell → α, xs = paint f planes := by
  obtain ⟨fallback, _⟩ := h.read 0 0 (by decide) (by decide)
  let f := fun p : Cell => (lane xs p.channel (4*p.row+p.column)).getD fallback
  refine ⟨f, h.ext (by simp [Full, paint, planes]) ?_⟩
  intro r i hr hi
  obtain ⟨a, ha⟩ := h.read r i hr hi
  have hp := planes_at f (i/4) (i%4) r (by omega) (by omega) hr
  rw [Nat.div_add_mod] at hp
  rw [hp]
  simp [f, Nat.div_add_mod, ha]

theorem Full.asRows {xs : Tile α} (h : Full xs) (bottomUp : Bool) :
    ∃ f : Cell → α, xs = paint f (rows bottomUp) := by
  obtain ⟨fallback, _⟩ := h.read 0 0 (by decide) (by decide)
  let physical := fun r : Nat => if bottomUp then 3-r else r
  let f := fun p : Cell => (lane xs (physical p.row) (4*p.column+p.channel)).getD fallback
  refine ⟨f, h.ext (by simp [Full, paint, rows]) ?_⟩
  intro r i hr hi
  obtain ⟨a, ha⟩ := h.read r i hr hi
  have hp := rows_at bottomUp f r (i/4) (i%4) hr (by omega) (by omega)
  rw [Nat.div_add_mod] at hp
  have rev : physical (physical r) = r := by
    unfold physical
    split <;> omega
  rw [hp]
  change lane xs r i = some ((lane xs (physical (physical r)) (4*(i/4)+i%4)).getD fallback)
  rw [rev, Nat.div_add_mod, ha]
  rfl

/-- Left and right inverse laws directly on registers of the given shape. -/
theorem Correct.inverse {s : Trace} (h : Correct s) {xs : Tile α} (valid : Full xs) :
    pipeline s.pack s.unpack xs = some xs ∧ pipeline s.unpack s.pack xs = some xs := by
  constructor
  · obtain ⟨f, eq⟩ := valid.asPlanes
    rw [eq]
    exact h.roundTrip α f
  · obtain ⟨f, eq⟩ := valid.asRows s.bottomUp
    rw [eq]
    exact h.reverseRoundTrip α f

/-- Pixel correspondence for arbitrary raw input buffers and physical row r. -/
theorem Correct.routes {s : Trace} (h : Correct s) {xs : Tile α} (valid : Full xs)
    (r x c : Nat) (hr : r < 4) (hx : x < 4) (hc : c < 4) :
    ((run s.pack xs).bind fun out => lane out r (4*x+c)) =
      lane xs c (4*(if s.bottomUp then 3-r else r)+x) ∧
    ((run s.unpack xs).bind fun out => lane out c (4*(if s.bottomUp then 3-r else r)+x)) =
      lane xs r (4*x+c) := by
  have hy : (if s.bottomUp then 3-r else r) < 4 := by split <;> omega
  constructor
  · obtain ⟨f, eq⟩ := valid.asPlanes
    rw [eq, h.encode, planes_at _ _ _ _ hy hx hc]
    exact rows_at s.bottomUp f r x c hr hx hc
  · obtain ⟨f, eq⟩ := valid.asRows s.bottomUp
    rw [eq, h.decode, rows_at _ _ _ _ _ hr hx hc]
    exact planes_at f _ x c hy hx hc

/-- Mismatching physical offsets in register-major order. Never truncate
the comparison to the shorter input when one read fails. -/
def differences [DecidableEq α] (actual expected : Tile α) : List Nat :=
  (List.range 64).filter fun i => decide (lane actual (i/16) (i%16) ≠ lane expected (i/16) (i%16))

@[simp] theorem differences_self [DecidableEq α] (xs : Tile α) : differences xs xs = [] := by
  simp [differences]

structure Metrics where
  bottomUp : Bool
  shuffles : Nat
  packOriginErrors : Nat
  unpackOriginErrors : Nat
  packedErrors : Nat
  decodedErrors : Nat
  restoredErrors : Nat
  roundTripOriginErrors : Nat
  deriving DecidableEq

/-- Compute the CLI counters independently in the kernel. The acceptance
condition remains the stronger exact check, including the input shape. -/
def metrics (s : Trace) : Option Metrics := do
  let encoded ← run s.pack planes
  let decoded ← run s.unpack (rows s.bottomUp)
  let roundTrip ← run s.unpack encoded
  return ⟨s.bottomUp, s.pack.code.length + s.unpack.code.length,
    (differences encoded (rows s.bottomUp)).length, (differences decoded planes).length,
    (differences s.packed (paint s.value (rows s.bottomUp))).length,
    (differences s.decoded s.input).length, (differences s.restored s.input).length,
    (differences roundTrip planes).length⟩

theorem Correct.zero_errors {s : Trace} (h : Correct s) :
    metrics s = some ⟨s.bottomUp, s.pack.code.length + s.unpack.code.length, 0, 0, 0, 0, 0, 0⟩ := by
  have hc := complete s h
  simp only [check, observations, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨hp, hu⟩, ⟨⟨⟨_, packed⟩, decoded⟩, restored⟩⟩ := hc
  simp [metrics, hp, hu, packed, decoded, restored]

/-- A faithful recording can also describe an incorrect program. This
property compares the three runs without imposing the required layout. -/
abbrev MatchesCPU (s : Trace) : Prop :=
  run s.pack s.input = some s.packed ∧
  run s.unpack (paint s.value (rows s.bottomUp)) = some s.decoded ∧
  run s.unpack s.packed = some s.restored

end CryptoAutomation.Pixels
