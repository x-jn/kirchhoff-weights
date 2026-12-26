module

public import Kirchhoff.Cascade.Bands
public import Kirchhoff.Cascade.Directions
public import Kirchhoff.Dynamics.Lift
public import Kirchhoff.Dynamics.Mark
public import Kirchhoff.Dynamics.Columns
public import Kirchhoff.Dynamics.Passive

@[expose] public section

/-!
# Exact matching of the finite unforced system

On a section one mode has zero position and positive velocity. We use a
padded array for the other modes. Its entry at the omitted index is ignored.
The omitted index can change at each flight. The energy relation recovers
the entire state. The offsets are computed once from the terminal array.
-/

noncomputable section

namespace Kirchhoff.Cascade.Gluing

open Modal Finset

abbrev Pair := ℝ × ℝ
abbrev Chart (ι : Type*) := ι → Pair

variable {ι : Type*} [Fintype ι]

/-- The physical pair of a single oscillator. -/
def slot (z : State ι) (i : ι) : Pair := (z.1 i, z.2 i)

/-- The exact sum used at the last marked section. Both terminal active
labels have generation `N` and are excluded. -/
def offset (gen : ι → ℕ) (N : ℕ) (f : ι → ℝ) : ℝ :=
  ∑ i, if gen i < N then f i ^ 2 else 0

theorem offset_nonneg (gen : ι → ℕ) (N : ℕ) (f : ι → ℝ) : 0 ≤ offset gen N f := by
  unfold offset
  refine sum_nonneg fun i _ => ?_
  split <;> simp [sq_nonneg]

theorem offset_congr {gen : ι → ℕ} {N : ℕ} {f g : ι → ℝ}
    (h : ∀ i, gen i < N → f i = g i) : offset gen N f = offset gen N g := by
  apply sum_congr rfl
  intro i _
  split
  · rename_i hi
    rw [h i hi]
  · rfl

theorem offset_modes (N : ℕ) (f : Fin (N + 1) × Letter → ℝ) :
    offset (fun i => i.1.val) N f = ∑ l : Fin N, ∑ d : Letter, f (l.castSucc, d) ^ 2 := by
  unfold offset
  rw [Fintype.sum_prod_type, Fin.sum_univ_castSucc]
  simp

/-- The energy used on the offset chart. -/
def shiftedEnergy (β B : ℝ) (z : State ι) : ℝ :=
  let X := (∑ i, z.1 i ^ 2) - B
  (∑ i, z.2 i ^ 2) + β * X + X ^ 2 / 2

theorem energy_shift (β B : ℝ) (z : State ι) :
    energy (β - B) z = shiftedEnergy β B z + β * B - B ^ 2 / 2 := by
  unfold energy shiftedEnergy
  ring

theorem shiftedEnergy_flow (β B : ℝ) (ρ : ι → ℝ) (z : State ι) (t : ℝ) :
    shiftedEnergy β B (flow (β - B) ρ z t) = shiftedEnergy β B z := by
  have e := energy_flow (β - B) ρ z t
  rw [energy_shift, energy_shift] at e
  exact add_right_cancel (sub_left_inj.mp e)

variable [DecidableEq ι]

abbrev margin (β E B G : ℝ) (r : ι) (y : Chart ι) := Mark.margin β E B G r y
abbrev restore (β E B G : ℝ) (r : ι) (y : Chart ι) := Mark.restore β E B G r y

section Local

variable {β E B G : ℝ} {r i : ι} {y : Chart ι}

@[simp] theorem restore_x (β E B G : ℝ) (r : ι) (y : Chart ι) :
    (restore β E B G r y).1 r = 0 := by
  simp [restore, Mark.restore]

@[simp] theorem restore_v (β E B G : ℝ) (r : ι) (y : Chart ι) :
    (restore β E B G r y).2 r = Real.sqrt (margin β E B G r y) := by
  simp [restore, Mark.restore]

theorem slot_restore (β E B G : ℝ) (y : Chart ι) (hi : i ≠ r) :
    slot (restore β E B G r y) i = y i := by
  simp [slot, restore, Mark.restore, hi]

/-- Energy restricted to the section differs from the prescribed level
by the actual missing squared velocity minus the margin. -/
theorem section_energy (β E B G : ℝ) {z : State ι}
    (hx : z.1 r = 0) (h : ∀ i, i ≠ r → slot z i = y i) :
    shiftedEnergy β B z = E + G + (z.2 r ^ 2 - margin β E B G r y) := by
  have h₁ : (∑ i, z.1 i ^ 2) = ∑ i ∈ univ.erase r, (y i).1 ^ 2 := by
    rw [← sum_erase_add _ _ (mem_univ r), hx, zero_pow (by decide : 2 ≠ 0), add_zero]
    exact sum_congr rfl fun i hi => congrArg (fun p : Pair => p.1 ^ 2) (h i (mem_erase.mp hi).1)
  have h₂ : (∑ i, z.2 i ^ 2) = (∑ i ∈ univ.erase r, (y i).2 ^ 2) + z.2 r ^ 2 := by
    rw [← sum_erase_add _ _ (mem_univ r)]
    exact congrArg (· + z.2 r ^ 2) (sum_congr rfl fun i hi =>
      congrArg (fun p : Pair => p.2 ^ 2) (h i (mem_erase.mp hi).1))
  unfold shiftedEnergy margin Mark.margin
  rw [h₁, h₂]
  ring

theorem restore_energy (hm : 0 ≤ margin β E B G r y) :
    shiftedEnergy β B (restore β E B G r y) = E + G := by
  rw [section_energy β E B G (restore_x ..) (fun _ h => slot_restore β E B G y h),
      restore_v, Real.sq_sqrt hm, sub_self, add_zero]

/-- Exact recovery at a receiving section. In particular the target
margin follows from the crossing and is not an extra input. -/
theorem recover {z : State ι}
    (hx : z.1 r = 0) (hv : 0 < z.2 r)
    (he : shiftedEnergy β B z = E + G)
    (h : ∀ i, i ≠ r → slot z i = y i) :
    0 < margin β E B G r y ∧ z = restore β E B G r y := by
  rw [section_energy β E B G hx h] at he
  have hm : margin β E B G r y = z.2 r ^ 2 := by linarith
  refine ⟨by rw [hm]; positivity, Prod.ext (funext fun i => ?_) (funext fun i => ?_)⟩
  · by_cases hi : i = r
    · subst i
      rw [restore_x, hx]
    · exact congrArg Prod.fst ((h i hi).trans (slot_restore β E B G y hi).symm)
  · by_cases hi : i = r
    · subst i
      rw [restore_v, hm, Real.sqrt_sq hv.le]
    · exact congrArg Prod.snd ((h i hi).trans (slot_restore β E B G y hi).symm)

/-! ## Transfer on the coefficient of the current arc -/

/-- Columns with initial data `(1,0)` and `(0,1)`. The transfer from an
earlier to a later point uses the matrix of these columns. Outward
continuation from an introduction edge uses its adjugate. -/
structure Frame where
  a : ℝ → ℝ
  b : ℝ → ℝ
  c : ℝ → ℝ
  d : ℝ → ℝ

namespace Frame

def Solves (U : Frame) (ρ : ℝ) (q : ℝ → ℝ) (T : ℝ) : Prop :=
  Passive.Solves ρ q U.a U.c 0 T ∧ Passive.Solves ρ q U.b U.d 0 T ∧
  U.a 0 = 1 ∧ U.c 0 = 0 ∧ U.b 0 = 0 ∧ U.d 0 = 1

def push (U : Frame) (t : ℝ) (p : Pair) : Pair :=
  (U.a t * p.1 + U.b t * p.2, U.c t * p.1 + U.d t * p.2)

def pull (U : Frame) (t : ℝ) (p : Pair) : Pair :=
  (U.d t * p.1 - U.b t * p.2, U.a t * p.2 - U.c t * p.1)

variable {U : Frame} {ρ T : ℝ} {q x v : ℝ → ℝ}

theorem Solves.determinant (h : U.Solves ρ q T) :
    U.a T * U.d T - U.c T * U.b T = 1 := by
  obtain ⟨h₁, h₂, ha, hc, hb, hd⟩ := h
  simpa [Passive.det, ha, hc, hb, hd] using Passive.det_constant h₁ h₂

theorem Solves.push_pull (h : U.Solves ρ q T) (p : Pair) :
    U.push T (U.pull T p) = p := by
  have e := h.determinant
  ext <;> simp only [push, pull]
  · linear_combination p.1 * e
  · linear_combination p.2 * e

theorem Solves.pull_push (h : U.Solves ρ q T) (p : Pair) :
    U.pull T (U.push T p) = p := by
  have e := h.determinant
  ext <;> simp only [push, pull]
  · linear_combination p.1 * e
  · linear_combination p.2 * e

theorem Solves.pull_eq (h : U.Solves ρ q T) (hp : Passive.Solves ρ q x v 0 T) :
    U.pull T (x T, v T) = (x 0, v 0) := by
  obtain ⟨h₁, h₂, ha, hc, hb, hd⟩ := h
  apply Prod.ext
  · simpa [pull, Passive.det, hb, hd, mul_comm] using Passive.det_constant hp h₂
  · simpa [pull, Passive.det, ha, hc] using Passive.det_constant h₁ hp

theorem Solves.push_eq (h : U.Solves ρ q T) (hp : Passive.Solves ρ q x v 0 T) :
    U.push T (x 0, v 0) = (x T, v T) := by
  rw [← h.pull_eq hp, h.push_pull]

/-- Either direction of propagation forces exactly the same endpoint. -/
theorem Solves.match_endpoint (h : U.Solves ρ q T) (hp : Passive.Solves ρ q x v 0 T)
    {p : Pair} (hm : p = U.push T (x 0, v 0) ∨ (x 0, v 0) = U.pull T p) :
    (x T, v T) = p := by
  rw [← h.push_eq hp]
  rcases hm with hm | hm
  · exact hm.symm
  · rw [hm, h.push_pull]

end Frame

/-- Fundamental matrix on the actual trial coefficient. The trial arc
itself includes all the passive modes. -/
def transfer (b : ℝ) (ρ : ι → ℝ) (z : State ι) (i : ι) : Frame :=
  let u := passiveColumn b ρ z (ρ i) (1, 0)
  let v := passiveColumn b ρ z (ρ i) (0, 1)
  ⟨fun s => (u s).1, fun s => (v s).1, fun s => (u s).2, fun s => (v s).2⟩

omit [DecidableEq ι] in
theorem transfer_solves (b : ℝ) (ρ : ι → ℝ) (z : State ι) (i : ι) (T : ℝ) :
    (transfer b ρ z i).Solves (ρ i) (fun s => coeff b (flow b ρ z s)) T := by
  exact ⟨passiveColumn_solves b ρ z (ρ i) (1, 0) 0 T,
    passiveColumn_solves b ρ z (ρ i) (0, 1) 0 T, by simp [transfer]⟩

omit [DecidableEq ι] in
theorem slot_solves (b : ℝ) (ρ : ι → ℝ) (z : State ι) (i : ι) (T : ℝ) :
    Passive.Solves (ρ i) (fun s => coeff b (flow b ρ z s))
      (fun s => (flow b ρ z s).1 i) (fun s => (flow b ρ z s).2 i) 0 T := by
  intro t _
  have h := hasDerivAt_field_iff.mp (hasDerivAt_flow b ρ z t)
  exact ⟨h.1 i, h.2 i⟩

omit [DecidableEq ι] in
theorem transfer_push (b : ℝ) (ρ : ι → ℝ) (z : State ι) (i : ι) (T : ℝ) :
    (transfer b ρ z i).push T (slot z i) = slot (flow b ρ z T) i := by
  simpa only [flow_zero, slot] using
    (transfer_solves b ρ z i T).push_eq (slot_solves b ρ z i T)

omit [DecidableEq ι] in
theorem transfer_pull (b : ℝ) (ρ : ι → ℝ) (z : State ι) (i : ι) (T : ℝ) :
    (transfer b ρ z i).pull T (slot (flow b ρ z T) i) = slot z i := by
  simpa only [flow_zero, slot] using
    (transfer_solves b ρ z i T).pull_eq (slot_solves b ρ z i T)

/-- Both past and future outward fills at a fixed trial use this transfer.
The first alternative describes the past side, in reverse order. -/
def Propagated (b : ℝ) (ρ : ι → ℝ) (z : State ι) (T : ℝ)
    (i : ι) (u v : Pair) : Prop :=
  u = (transfer b ρ z i).pull T v ∨ v = (transfer b ρ z i).push T u

omit [DecidableEq ι] in
theorem Propagated.exact {b T : ℝ} {ρ : ι → ℝ} {z : State ι} {u v : Pair}
    (h : Propagated b ρ z T i u v) (h₀ : slot z i = u) :
    slot (flow b ρ z T) i = v := by
  rw [← transfer_push, h₀]
  rcases h with h | h
  · rw [h, (transfer_solves b ρ z i T).push_pull]
  · exact h.symm

/-! ## Cancellation at a fixed point -/

/-- Retain the active slots except for the omitted oscillator. Different
sides of one flight can omit different oscillators. -/
def restrict (A : Finset ι) (r : ι) (p : Chart ι) : Chart ι :=
  fun i => if i ∈ A ∧ i ≠ r then p i else 0

/-- A reference section input, its ideal map, and the two corrections for
one step. The reference output is `F a`. -/
structure Correction (ι : Type*) where
  active : Finset ι
  a : Chart ι
  F : Chart ι → Chart ι
  w : Chart ι
  w' : Chart ι

namespace Correction

/-- Linear equation solved during the update. The argument `Y` is the
actual output in all coordinates, before any omissions. -/
def LinearStep (C : Correction ι) (r r' : ι) (y : Chart ι) (Y : State ι) : Prop :=
  let D := fderiv ℝ C.F C.a
  C.w' - D C.w =
    restrict C.active r' (slot Y) - C.F C.a - D (restrict C.active r y - C.a)

/-- Equality of trial and corrected active slots at both ends. -/
def Fixed (C : Correction ι) (r r' : ι) (y y' : Chart ι) : Prop :=
  restrict C.active r y = C.a + C.w ∧
  restrict C.active r' y' = C.F C.a + C.w'

variable {C : Correction ι} {r' : ι} {y' : Chart ι} {Y : State ι}

omit [Fintype ι] in
theorem fixed_eq (h : C.LinearStep r r' y Y) (hf : C.Fixed r r' y y') :
    restrict C.active r' (slot Y) = restrict C.active r' y' := by
  unfold LinearStep at h
  rw [hf.1, add_sub_cancel_left] at h
  rw [hf.2, sub_left_inj.mp h, add_sub_cancel]

omit [Fintype ι] in
theorem fixed_slot (h : C.LinearStep r r' y Y) (hf : C.Fixed r r' y y')
    (hi : i ∈ C.active) (hne : i ≠ r') : slot Y i = y' i := by
  simpa [restrict, hi, hne] using congrFun (fixed_eq h hf) i

end Correction

/-- The information from the stopping rule, the linear problem, and the
fixed point. No equation for the missing target phase pair is imposed. -/
def Matched (b : ℝ) (ρ : ι → ℝ) (z : State ι) (T : ℝ) (r r' : ι)
    (y y' : Chart ι) (C : Correction ι) : Prop :=
  let Y := flow b ρ z T
  r ∈ C.active ∧ r' ∈ C.active ∧
  Y.1 r' = 0 ∧ 0 < Y.2 r' ∧ C.LinearStep r r' y Y ∧ C.Fixed r r' y y' ∧
  ∀ i ∉ C.active, Propagated b ρ z T i (y i) (y' i)

/-- Every component of this short arc agrees at the receiving node. The
energy and the positive crossing determine the omitted pair. -/
theorem step {T : ℝ} {ρ : ι → ℝ} {r' : ι} {y' : Chart ι} {C : Correction ι}
    (hm : 0 < margin β E B G r y)
    (h : Matched (β - B) ρ (restore β E B G r y) T r r' y y' C) :
    0 < margin β E B G r' y' ∧
    flow (β - B) ρ (restore β E B G r y) T = restore β E B G r' y' := by
  obtain ⟨hr, _, hx, hv, hstep, hfix, hpass⟩ := h
  refine recover hx hv ((shiftedEnergy_flow ..).trans (restore_energy hm.le)) ?_
  intro i hne
  by_cases hi : i ∈ C.active
  · exact Correction.fixed_slot hstep hfix hi hne
  · exact (hpass i hi).exact (slot_restore β E B G y (by rintro rfl; contradiction))

end Local

/-! ## One clock and one trajectory -/

/-- A flattened list of successive short arcs. Only slots through `steps`
are used. The duplicate middle entries have already been identified. -/
structure Schedule (ι : Type*) where
  gen : ι → ℕ
  N : ℕ
  ω : ι → ℝ
  steps : ℕ
  omitIndex : ℕ → ι
  y : ℕ → Chart ι
  scale : ℕ → ℝ
  duration : ℕ → ℝ
  corr : ℕ → Correction ι

namespace Schedule

variable (P : Schedule ι)

/-- Terminal displacement offset. -/
def B : ℝ := offset P.gen P.N fun i => (P.y P.steps i).1

/-- Terminal velocity offset. -/
def G : ℝ := offset P.gen P.N fun i => (P.y P.steps i).2

def state (β E : ℝ) (k : ℕ) : State ι :=
  restore β E P.B P.G (P.omitIndex k) (P.y k)

def time (k : ℕ) : ℝ := ∑ s ∈ range k, P.duration s / P.scale s

def solution (β E : ℝ) : ℝ → State ι :=
  flow (β - P.B) P.ω (P.state β E 0)

def scaled (k : ℕ) (i : ι) : ℝ := P.ω i / P.scale k

def arc (β E : ℝ) (k : ℕ) : ℝ → State ι :=
  flow (β - P.B) (P.scaled k) (P.state β E k)

def MatchedAt (β E : ℝ) (k : ℕ) : Prop :=
  Matched (β - P.B) (P.scaled k) (P.state β E k) (P.duration k)
    (P.omitIndex k) (P.omitIndex (k+1)) (P.y k) (P.y (k+1)) (P.corr k)

omit [DecidableEq ι] in
theorem B_nonneg : 0 ≤ P.B := offset_nonneg ..

omit [DecidableEq ι] in
theorem G_nonneg : 0 ≤ P.G := offset_nonneg ..

omit [Fintype ι] [DecidableEq ι] in
@[simp] theorem time_zero : P.time 0 = 0 := by simp [time]

omit [Fintype ι] [DecidableEq ι] in
theorem time_succ (k : ℕ) : P.time (k+1) = P.time k + P.duration k / P.scale k :=
  sum_range_succ _ _

omit [Fintype ι] [DecidableEq ι] in
theorem time_lt {k : ℕ} (hd : 0 < P.duration k) (hs : 0 < P.scale k) :
    P.time k < P.time (k+1) := by
  rw [time_succ]
  exact lt_add_of_pos_right _ (div_pos hd hs)

theorem arc_eq (β E : ℝ) {k : ℕ} (h : P.solution β E (P.time k) = P.state β E k)
    (s : ℝ) :
    P.solution β E (P.time k + s / P.scale k) = P.arc β E k s := by
  have he : P.scaled k = (P.scale k)⁻¹ • P.ω := by
    funext i
    simp only [scaled, Pi.smul_apply, smul_eq_mul, div_eq_inv_mul]
  unfold solution at h ⊢
  rw [flow_add, h, arc, he, flow_dilate, div_eq_inv_mul]

theorem base (β E : ℝ) : P.solution β E 0 = P.state β E 0 :=
  flow_zero ..

theorem derivative (β E t : ℝ) :
    HasDerivAt (P.solution β E) (field (β - P.B) P.ω (P.solution β E t)) t :=
  hasDerivAt_flow ..

variable {β E : ℝ}
  (hm : 0 < margin β E P.B P.G (P.omitIndex 0) (P.y 0))
  (h : ∀ k < P.steps, P.MatchedAt β E k)

include hm in
theorem energy_eq (t : ℝ) :
    energy (β - P.B) (P.solution β E t) = E + P.G + β * P.B - P.B ^ 2 / 2 := by
  rw [solution, energy_flow, energy_shift, state, restore_energy hm.le]

include hm in
theorem shifted_energy_eq (t : ℝ) :
    shiftedEnergy β P.B (P.solution β E t) = E + P.G := by
  rw [solution, shiftedEnergy_flow, state, restore_energy hm.le]

include hm h in
theorem assemble {k : ℕ} (hk : k ≤ P.steps) :
    0 < margin β E P.B P.G (P.omitIndex k) (P.y k) ∧
    P.solution β E (P.time k) = P.state β E k := by
  induction k with
  | zero => exact ⟨hm, by rw [time_zero, base]⟩
  | succ k ih =>
    have hlt : k < P.steps := hk
    obtain ⟨h₀, h₁⟩ := ih hlt.le
    rw [time_succ, P.arc_eq β E h₁]
    exact step h₀ (h k hlt)

include hm h in
theorem all_arcs {k : ℕ} (hk : k < P.steps) (s : ℝ) :
    P.solution β E (P.time k + s / P.scale k) = P.arc β E k s :=
  P.arc_eq β E (P.assemble hm h hk.le).2 s

include hm h in
theorem terminal_B (hend : P.gen (P.omitIndex P.steps) = P.N) :
    P.B = offset P.gen P.N (P.solution β E (P.time P.steps)).1 := by
  rw [(P.assemble hm h le_rfl).2]
  refine offset_congr fun i hi => ?_
  have hne : i ≠ P.omitIndex P.steps := by rintro rfl; omega
  exact congrArg Prod.fst (slot_restore β E P.B P.G (P.y P.steps) hne).symm

include hm h in
theorem terminal_G (hend : P.gen (P.omitIndex P.steps) = P.N) :
    P.G = offset P.gen P.N (P.solution β E (P.time P.steps)).2 := by
  rw [(P.assemble hm h le_rfl).2]
  refine offset_congr fun i hi => ?_
  have hne : i ≠ P.omitIndex P.steps := by rintro rfl; omega
  exact congrArg Prod.snd (slot_restore β E P.B P.G (P.y P.steps) hne).symm

end Schedule

/-! ## Matrix interfaces for boundary-line selection -/

/-- Real linear transfer of a passive pair. -/
def Frame.pushCLM (U : Frame) (T : ℝ) : Pair →L[ℝ] Pair where
  toFun := U.push T
  map_add' x y := by ext <;> simp [Frame.push] <;> ring
  map_smul' r x := by ext <;> simp [Frame.push] <;> ring
  cont := by unfold Frame.push; fun_prop

/-- Invertibility uses the actual Wronskian of the two passive columns. -/
def transferEquiv (b : ℝ) (ρ : ι → ℝ) (z : State ι) (i : ι) (T : ℝ) :
    Pair ≃L[ℝ] Pair where
  toFun := (transfer b ρ z i).push T
  invFun := (transfer b ρ z i).pull T
  left_inv := (transfer_solves b ρ z i T).pull_push
  right_inv := (transfer_solves b ρ z i T).push_pull
  map_add' x y := by ext <;> simp [Frame.push] <;> ring
  map_smul' r x := by ext <;> simp [Frame.push] <;> ring
  continuous_toFun := by unfold Frame.push; fun_prop
  continuous_invFun := by unfold Frame.pull; fun_prop

omit [DecidableEq ι] in
theorem transferEquiv_apply (b : ℝ) (ρ : ι → ℝ) (z : State ι) (i : ι) (T : ℝ) (p : Pair) :
    transferEquiv b ρ z i T p = (transfer b ρ z i).push T p := rfl

omit [DecidableEq ι] in
theorem transferEquiv_symm_apply (b : ℝ) (ρ : ι → ℝ) (z : State ι) (i : ι) (T : ℝ) (p : Pair) :
    (transferEquiv b ρ z i T).symm p = (transfer b ρ z i).pull T p := rfl

theorem Frame.pushCLM_apply (U : Frame) (T : ℝ) (p : Pair) :
    U.pushCLM T p = U.push T p := rfl

theorem Frame.Solves.det_pushCLM {U : Frame} {r T : ℝ} {q : ℝ → ℝ}
    (h : U.Solves r q T) : (U.pushCLM T).det = 1 := by
  rw [Directions.pair_det]
  simpa [Frame.pushCLM_apply, Frame.push, mul_comm (U.b T)] using h.determinant

omit [DecidableEq ι] in
theorem det_transfer (b : ℝ) (ρ : ι → ℝ) (z : State ι) (i : ι) (T : ℝ) :
    ((transfer b ρ z i).pushCLM T).det = 1 :=
  (transfer_solves b ρ z i T).det_pushCLM

omit [DecidableEq ι] in
theorem det_transfer_euclidean (b : ℝ) (ρ : ι → ℝ) (z : State ι) (i : ι) (T : ℝ) :
    (Directions.ofPairOp ((transfer b ρ z i).pushCLM T)).det = 1 := by
  rw [Directions.ofPairOp_det, det_transfer]

/-- Backward propagation in physical pairs is the same adjugate as in the
Euclidean line selection rule. -/
theorem Frame.Solves.adjugate {U : Frame} {r T : ℝ} {q : ℝ → ℝ}
    (h : U.Solves r q T) (p : Pair) :
    Directions.adjugate (Directions.ofPairOp (U.pushCLM T)) (Directions.asPair.symm p) =
      Directions.asPair.symm (U.pull T p) := by
  have hp : Directions.ofPairOp (U.pushCLM T) (Directions.asPair.symm (U.pull T p)) =
      Directions.asPair.symm p := by
    rw [Directions.ofPairOp_apply, ContinuousLinearEquiv.apply_symm_apply,
      Frame.pushCLM_apply, h.push_pull]
  have hd : (Directions.ofPairOp (U.pushCLM T)).det = 1 :=
    (Directions.ofPairOp_det _).trans h.det_pushCLM
  exact (congrArg (Directions.adjugate (Directions.ofPairOp (U.pushCLM T))) hp.symm).trans
    (Directions.inv_apply hd _)

omit [DecidableEq ι] in
/-- Identification with the passive transfer used in the estimates for
the trial system. -/
theorem pushCLM_eq_passiveTransfer (b : ℝ) (ρ : ι → ℝ) (z : State ι) (i : ι) (T : ℝ) :
    (transfer b ρ z i).pushCLM T = passiveTransfer b ρ z (ρ i) T := by
  apply ContinuousLinearMap.ext
  intro p
  ext <;> simp [Frame.pushCLM_apply, Frame.push, transfer, passiveTransfer, mul_comm]

omit [DecidableEq ι] in
theorem continuous_transfer {X : Type*} [TopologicalSpace X] {b T : X → ℝ}
    {ρ : X → ι → ℝ} {z : X → State ι} (i : ι)
    (hb : Continuous b) (hρ : Continuous ρ) (hz : Continuous z) (ht : Continuous T) :
    Continuous (fun x => (transfer (b x) (ρ x) (z x) i).pushCLM (T x)) := by
  simp only [pushCLM_eq_passiveTransfer]
  have h := (contDiff_passiveTransfer_joint (ι := ι)).continuous.comp
    ((((hb.prodMk hρ).prodMk hz).prodMk (continuous_pi_iff.mp hρ i)).prodMk ht)
  simpa only [Function.comp_def] using h

end Kirchhoff.Cascade.Gluing
