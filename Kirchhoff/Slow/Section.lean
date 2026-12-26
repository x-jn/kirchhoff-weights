module

public import Kirchhoff.Slow.Rotation
public import Kirchhoff.Certificate.EventDiff
public import Kirchhoff.Certificate.Nodes

@[expose] public section

/-!
# The lifted fixed-energy section

At either replacement the low velocity is zero in the rotating section.
Solving for its positive position gives a smooth branch through the planar
mark. The divided difference of the planar energy gives the exact factor
ε² in its displacement. In particular, this argument also covers the
low-frequency replacement, where the missing velocity itself depends
on the unknown position.
-/

noncomputable section
open Real Filter Topology
open scoped ContDiff

namespace Kirchhoff.Slow.Section

open Coordinates hiding sq sq_nonneg gap angle
open Rotation

/-- The pair to be duplicated. -/
inductive Side where
  | low
  | high

/-- Detuning, high pair and slow coordinates. -/
abbrev Params := ℝ × Point

def state : Side → Point → ℝ → State
  | .low, z, x => (((x, 0), z.2), z.1)
  | .high, z, x => ((z.1, z.2), (x, 0))

def lowPair : Side → State → Pair
  | .low, w => w.1.1
  | .high, w => w.2

def highPair : Side → State → Pair
  | .low, w => w.2
  | .high, w => w.1.1

@[simp] theorem lowPair_state (s : Side) (z : Point) (x : ℝ) :
    lowPair s (state s z x) = (x, 0) := by cases s <;> rfl

@[simp] theorem highPair_state (s : Side) (z : Point) (x : ℝ) :
    highPair s (state s z x) = z.1 := by cases s <;> rfl

@[simp] theorem slow_state (s : Side) (z : Point) (x : ℝ) :
    (state s z x).1.2 = z.2 := by cases s <;> rfl

def stiffness (β E : ℝ) (Y : Pair) : ℝ := √(β ^ 2 + 2 * (E - Y.2 ^ 2))
def position (β E : ℝ) (Y : Pair) : ℝ := √(stiffness β E Y - β - Y.1 ^ 2)

def planar (β : ℝ) (Y : Pair) (x : ℝ) : ℝ :=
  Y.2 ^ 2 + β * (x ^ 2 + Y.1 ^ 2) + (x ^ 2 + Y.1 ^ 2) ^ 2 / 2

def energy (s : Side) (β : ℝ) (p : Params) (x : ℝ) : ℝ :=
  physicalEnergy β (lift p.1 (state s p.2 x))

def error (s : Side) (β : ℝ) (p : Params) (x : ℝ) : ℝ :=
  energyError β p.1 (state s p.2 x)

theorem energy_eq (s : Side) (β : ℝ) (p : Params) (x : ℝ) :
    energy s β p x = planar β p.2.1 x + p.1 ^ 2 * error s β p x := by
  unfold energy error
  rw [energy_expand]
  cases s <;> simp only [state, planar, planarEnergy] <;> ring

@[simp] theorem energy_zero (s : Side) (β : ℝ) (z : Point) (x : ℝ) :
    energy s β (0, z) x = planar β z.1 x := by simp [energy_eq]

theorem error_zero_momentum (s : Side) (β : ℝ) (p : Params) (x : ℝ)
    (h : p.2.2.2 = 0) : error s β p x = 0 := by
  simp [error, energyError, radial, h]

theorem position_sq {β E : ℝ} {Y : Pair} (hx : 0 < position β E Y) :
    position β E Y ^ 2 = stiffness β E Y - β - Y.1 ^ 2 :=
  Real.sq_sqrt (Real.sqrt_pos.mp hx).le

theorem stiffness_pos {β E : ℝ} {Y : Pair} (hβ : 0 < β) (hx : 0 < position β E Y) :
    0 < stiffness β E Y := by
  linarith [position_sq hx, sq_nonneg (position β E Y), sq_nonneg Y.1]

theorem planar_position {β E : ℝ} {Y : Pair} (hβ : 0 < β) (hx : 0 < position β E Y) :
    planar β Y (position β E Y) = E := by
  have hc : stiffness β E Y ^ 2 = β ^ 2 + 2 * (E - Y.2 ^ 2) :=
    Real.sq_sqrt (Real.sqrt_pos.mp (stiffness_pos hβ hx)).le
  rw [planar, position_sq hx]
  linear_combination hc / 2

theorem position_fixed (Y : Pair) :
    position (1 / 2000) (1001 / 2000) Y = Certificate.Section.x Y.1 Y.2 := by
  unfold position stiffness Certificate.Section.x Certificate.Section.c
  rw [show ((1 : ℝ) / 2000) ^ 2 + 2 * (1001 / 2000 - Y.2 ^ 2) =
    (1 + 1 / 2000) ^ 2 - 2 * Y.2 ^ 2 by ring]

theorem smooth_position {β E : ℝ} {Y : Pair} (hβ : 0 < β) (hx : 0 < position β E Y) :
    ContDiffAt ℝ ω (position β E) Y := by
  have hv : ContDiffAt ℝ ω (fun y : Pair => y.2) Y := contDiffAt_snd
  have hy : ContDiffAt ℝ ω (fun y : Pair => y.1) Y := contDiffAt_fst
  have hc : ContDiffAt ℝ ω (stiffness β E) Y :=
    (contDiffAt_const.add (contDiffAt_const.mul (contDiffAt_const.sub (hv.pow 2)))).sqrt
      (Real.sqrt_pos.mp (stiffness_pos hβ hx)).ne'
  exact ((hc.sub contDiffAt_const).sub (hy.pow 2)).sqrt (Real.sqrt_pos.mp hx).ne'

theorem smooth_state (s : Side) :
    ContDiff ℝ ω (fun w : Params × ℝ => state s w.1.2 w.2) := by
  cases s <;> simp only [state] <;> fun_prop

theorem state_nonzero (s : Side) {z : Point} {x : ℝ} (hx : 0 < x) (hy : 0 < Coordinates.sq z.1) :
    0 < Coordinates.sq (state s z x).1.1 := by
  cases s
  · simpa [Coordinates.sq, state] using sq_pos_of_pos hx
  · exact hy

theorem smooth_error (s : Side) {p : Params} {x : ℝ} (β : ℝ)
    (hx : 0 < x) (hy : 0 < Coordinates.sq p.2.1) :
    ContDiffAt ℝ ω (fun w : Params × ℝ => error s β w.1 w.2) (p, x) :=
  smooth_energyError contDiffAt_const contDiffAt_fst.fst (smooth_state s).contDiffAt
    (state_nonzero s hx hy).ne'

theorem smooth_energy (s : Side) {p : Params} {x : ℝ} (β : ℝ)
    (hx : 0 < x) (hy : 0 < Coordinates.sq p.2.1) :
    ContDiffAt ℝ ω (fun w : Params × ℝ => energy s β w.1 w.2) (p, x) := by
  simp only [energy_eq]
  have hp : ContDiffAt ℝ ω (fun w : Params × ℝ => planar β w.1.2.1 w.2) (p, x) := by
    unfold planar
    fun_prop
  exact hp.add ((contDiffAt_fst.fst.pow 2).mul (smooth_error s β hx hy))

theorem hasDerivAt_planar (β : ℝ) (Y : Pair) (x : ℝ) :
    HasDerivAt (planar β Y) (2 * x * (β + x ^ 2 + Y.1 ^ 2)) x := by
  have hs := ((hasDerivAt_id' x).pow 2).add_const (Y.1 ^ 2)
  apply (((hs.const_mul β).const_add (Y.2 ^ 2)).add ((hs.pow 2).div_const 2)).congr_deriv
  norm_num
  ring

theorem exists_position (s : Side) {β E : ℝ} {z : Point} (hβ : 0 < β)
    (hx : 0 < position β E z.1) (hy : 0 < Coordinates.sq z.1) :
    ∃ X : Params → ℝ, X (0, z) = position β E z.1 ∧ ContDiffAt ℝ ω X (0, z) ∧
      (∀ᶠ p in 𝓝 ((0, z) : Params), energy s β p (X p) = E) ∧
      (∀ᶠ w in 𝓝 (((0, z), position β E z.1) : Params × ℝ),
        energy s β w.1 w.2 = E ↔ X w.1 = w.2) := by
  let x := position β E z.1
  have hp := smooth_energy s (p := (0, z)) β hx hy
  have hd : HasDerivAt (fun t => energy s β (0, z) t)
      (2 * x * (β + x ^ 2 + z.1.1 ^ 2)) x := by
    simp only [energy_zero]
    exact hasDerivAt_planar _ _ _
  have hn : 2 * x * (β + x ^ 2 + z.1.1 ^ 2) ≠ 0 := by unfold x; positivity
  have hω : (ω : ℕ∞ω) ≠ 0 := by simp
  have hi := Certificate.Event.time_partial_invertible (hp.differentiableAt hω) hd hn
  refine ⟨_, hp.implicitFunction_apply_self hω hi, hp.contDiffAt_implicitFunction hω hi, ?_, ?_⟩
  · simpa only [energy_zero, planar_position hβ hx] using hp.eventually_apply_implicitFunction hω hi
  · simpa only [energy_zero, planar_position hβ hx] using hp.eventually_apply_eq_iff_implicitFunction hω hi

/-- A positive derivative margin singles out the large positive root in
the low case. In the high case it is harmless to impose the same bound. -/
def regular (β : ℝ) (p : Params) (x : ℝ) : Prop :=
  0 < x ∧ (p.1 * p.2.2.2) ^ 2 < β * x ^ 4

def meanStiffness (β : ℝ) (Y : Pair) (a b : ℝ) : ℝ :=
  β + Y.1 ^ 2 + (a ^ 2 + b ^ 2) / 2

theorem mean_positive {β : ℝ} (hβ : 0 < β) (Y : Pair) (a b : ℝ) :
    0 < meanStiffness β Y a b := by unfold meanStiffness; positivity

theorem planar_difference (β : ℝ) (Y : Pair) (a b : ℝ) :
    planar β Y a - planar β Y b =
      (a - b) * (a + b) * meanStiffness β Y a b := by
  unfold planar meanStiffness
  ring

theorem energy_low (β : ℝ) (p : Params) (x : ℝ) (hx : 0 < x) :
    energy .low β p x = planar β p.2.1 x + (p.1 * p.2.2.2) ^ 2 / x ^ 2 := by
  simp [energy_eq, error, state, energyError, radial, Coordinates.sq, perp]
  field_simp

theorem low_difference (β : ℝ) (p : Params) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    energy .low β p a - energy .low β p b = (a - b) * (a + b) *
      (meanStiffness β p.2.1 a b - (p.1 * p.2.2.2) ^ 2 / (a ^ 2 * b ^ 2)) := by
  rw [energy_low β p a ha, energy_low β p b hb]
  have h := planar_difference β p.2.1 a b
  rw [show planar β p.2.1 a = _ from sub_eq_iff_eq_add.mp h]
  field_simp
  ring

theorem high_difference (β : ℝ) (p : Params) (a b : ℝ) :
    energy .high β p a - energy .high β p b = (a - b) * (a + b) *
      (meanStiffness β p.2.1 a b + p.1 ^ 2 * (radial p.2.1 p.2.2.2).1 ^ 2) := by
  simp only [energy_eq, error, state, energyError, base]
  rw [sub_eq_iff_eq_add.mp (planar_difference β p.2.1 a b)]
  ring

theorem regular_cross {β : ℝ} (hβ : 0 < β) {p : Params} {a b : ℝ}
    (ha : regular β p a) (hb : regular β p b) :
    (p.1 * p.2.2.2) ^ 2 / (a ^ 2 * b ^ 2) < β := by
  rw [div_lt_iff₀ (mul_pos (sq_pos_of_pos ha.1) (sq_pos_of_pos hb.1))]
  rcases le_total a b with h | h
  · refine ha.2.trans_le (mul_le_mul_of_nonneg_left ?_ hβ.le)
    rw [show a ^ 4 = a ^ 2 * a ^ 2 by ring]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha.1.le h 2) (sq_nonneg _)
  · refine hb.2.trans_le (mul_le_mul_of_nonneg_left ?_ hβ.le)
    rw [show b ^ 4 = b ^ 2 * b ^ 2 by ring]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hb.1.le h 2) (sq_nonneg _)

theorem regular_unique {s : Side} {β : ℝ} (hβ : 0 < β) {p : Params} {a b : ℝ}
    (ha : regular β p a) (hb : regular β p b) (he : energy s β p a = energy s β p b) : a = b := by
  have hp := (add_pos ha.1 hb.1).ne'
  cases s with
  | low =>
    have hc := regular_cross hβ ha hb
    have hpos : 0 < meanStiffness β p.2.1 a b - (p.1 * p.2.2.2) ^ 2 / (a ^ 2 * b ^ 2) := by
      unfold meanStiffness
      linarith [sq_nonneg a, sq_nonneg b, sq_nonneg p.2.1.1]
    have hz := (low_difference β p ha.1 hb.1).symm.trans (sub_eq_zero.mpr he)
    exact sub_eq_zero.mp ((mul_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right hpos.ne')).resolve_right hp)
  | high =>
    have hpos := add_pos_of_pos_of_nonneg (mean_positive hβ p.2.1 a b)
      (mul_nonneg (sq_nonneg p.1) (sq_nonneg (radial p.2.1 p.2.2.2).1))
    have hz := (high_difference β p a b).symm.trans (sub_eq_zero.mpr he)
    exact sub_eq_zero.mp ((mul_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right hpos.ne')).resolve_right hp)

/-- The canonical positive root. On the validity set it is unique by
`regular_unique`, so local choices from the implicit theorem agree. -/
def root (s : Side) (β E : ℝ) (p : Params) : ℝ := by
  classical
  exact if h : ∃ x, regular β p x ∧ energy s β p x = E then h.choose else 0

theorem root_eq {s : Side} {β E : ℝ} (hβ : 0 < β) {p : Params} {x : ℝ}
    (hx : regular β p x) (hE : energy s β p x = E) : root s β E p = x := by
  have h : ∃ y, regular β p y ∧ energy s β p y = E := ⟨x, hx, hE⟩
  rw [root, dite_eq_left h]
  exact regular_unique hβ h.choose_spec.1 hx (h.choose_spec.2.trans hE.symm)

theorem regular_zero {β : ℝ} (hβ : 0 < β) (z : Point) {x : ℝ} (hx : 0 < x) :
    regular β (0, z) x :=
  ⟨hx, by simpa using mul_pos hβ (pow_pos hx 4)⟩

theorem root_zero (s : Side) {β E : ℝ} {z : Point} (hβ : 0 < β)
    (hx : 0 < position β E z.1) :
    root s β E (0, z) = position β E z.1 :=
  root_eq hβ (regular_zero hβ z hx) ((energy_zero s β z _).trans (planar_position hβ hx))

theorem root_branch (s : Side) {β E : ℝ} {z : Point} (hβ : 0 < β)
    (hx : 0 < position β E z.1) (hy : 0 < Coordinates.sq z.1) :
    ContDiffAt ℝ ω (root s β E) (0, z) ∧
    ∀ᶠ p in 𝓝 ((0, z) : Params), regular β p (root s β E p) ∧ energy s β p (root s β E p) = E := by
  obtain ⟨X, hX, hsm, hE, _⟩ := exists_position s hβ hx hy
  have hr : regular β (0, z) (X (0, z)) := hX.symm ▸ regular_zero hβ z hx
  have hr' : ∀ᶠ p in 𝓝 ((0, z) : Params), regular β p (X p) := by
    have h0 := continuousAt_const.eventually_lt hsm.continuousAt hr.1
    have h1 : ContinuousAt (fun p : Params => (p.1 * p.2.2.2) ^ 2) (0, z) := by fun_prop
    have h2 : ContinuousAt (fun p : Params => β * (X p) ^ 4) (0, z) :=
      continuousAt_const.mul (hsm.continuousAt.pow 4)
    exact h0.and (h1.eventually_lt h2 hr.2)
  have hEq : root s β E =ᶠ[𝓝 ((0, z) : Params)] X := by
    filter_upwards [hr', hE] with p hp he using root_eq hβ hp he
  refine ⟨hsm.congr_of_eventuallyEq hEq, ?_⟩
  filter_upwards [hr', hE, hEq] with p hp he heq
  rw [heq]
  exact ⟨hp, he⟩

theorem root_zero_momentum (s : Side) {β E : ℝ} {p : Params} (hβ : 0 < β)
    (hx : 0 < position β E p.2.1) (hℓ : p.2.2.2 = 0) :
    root s β E p = position β E p.2.1 := by
  apply root_eq hβ
  · exact ⟨hx, by simpa [hℓ] using mul_pos hβ (pow_pos hx 4)⟩
  · rw [energy_eq, error_zero_momentum _ _ _ _ hℓ, mul_zero, add_zero, planar_position hβ hx]

def correction (s : Side) (β E : ℝ) (p : Params) : ℝ :=
  let x := root s β E p
  let a := position β E p.2.1
  (-error s β p x) / ((x + a) * meanStiffness β p.2.1 x a)

theorem root_change {s : Side} {β E : ℝ} {p : Params} (hβ : 0 < β)
    (ha : 0 < position β E p.2.1) (hx : 0 < root s β E p)
    (he : energy s β p (root s β E p) = E) :
    root s β E p = position β E p.2.1 + p.1 ^ 2 * correction s β E p := by
  let x := root s β E p
  let a := position β E p.2.1
  have hm := (mul_pos (add_pos hx ha) (mean_positive hβ p.2.1 x a)).ne'
  have hd := planar_difference β p.2.1 x a
  rw [show planar β p.2.1 a = E from planar_position hβ ha] at hd
  rw [energy_eq] at he
  rw [← sub_eq_iff_eq_add']
  simp only [correction]
  rw [← mul_div_assoc, eq_div_iff hm]
  change (x - a) * ((x + a) * meanStiffness β p.2.1 x a) = p.1 ^ 2 * -error s β p x
  rw [← mul_assoc, ← hd]
  change planar β p.2.1 x + p.1 ^ 2 * error s β p x = E at he
  linarith

theorem smooth_correction (s : Side) {β E : ℝ} {z : Point} (hβ : 0 < β)
    (hx : 0 < position β E z.1) (hy : 0 < Coordinates.sq z.1) :
    ContDiffAt ℝ ω (correction s β E) (0, z) := by
  have hr := (root_branch s hβ hx hy).1
  have hpos : 0 < root s β E (0, z) := by rw [root_zero s hβ hx]; exact hx
  have hm := (mul_pos (add_pos hpos hx)
    (mean_positive hβ z.1 (root s β E (0, z)) (position β E z.1))).ne'
  have ha : ContDiffAt ℝ ω (fun p : Params => position β E p.2.1) (0, z) :=
    (smooth_position hβ hx).comp (f := fun p : Params => p.2.1) (0, z) contDiffAt_snd.fst
  have he := (smooth_error s (p := (0, z)) β hpos hy).comp
    (f := fun p : Params => (p, root s β E p)) (0, z) (contDiffAt_id.prodMk hr)
  have hs : ContDiffAt ℝ ω (fun p : Params => meanStiffness β p.2.1
      (root s β E p) (position β E p.2.1)) (0, z) := by
    unfold meanStiffness
    exact (contDiffAt_const.add (contDiffAt_snd.fst.fst.pow 2)).add
      (((hr.pow 2).add (ha.pow 2)).div_const 2)
  exact he.neg.div ((hr.add ha).mul hs) hm

theorem eventual_root_change (s : Side) {β E : ℝ} {z : Point} (hβ : 0 < β)
    (hx : 0 < position β E z.1) (hy : 0 < Coordinates.sq z.1) :
    ∀ᶠ p in 𝓝 ((0, z) : Params), root s β E p = position β E p.2.1 + p.1 ^ 2 * correction s β E p := by
  have ha : ContinuousAt (fun p : Params => position β E p.2.1) (0, z) :=
    ((smooth_position hβ hx).comp (f := fun p : Params => p.2.1) (0, z) contDiffAt_snd.fst).continuousAt
  filter_upwards [continuousAt_const.eventually_lt ha hx, (root_branch s hβ hx hy).2] with p ha hp
  exact root_change hβ ha hp.1.1 hp.2

/-- The physical point is obtained by applying `Rotation.lift p.1` to this state. -/
def embed (s : Side) (β E : ℝ) (p : Params) : State :=
  state s p.2 (root s β E p)

theorem smooth_embed (s : Side) {β E : ℝ} {z : Point} (hβ : 0 < β)
    (hx : 0 < position β E z.1) (hy : 0 < Coordinates.sq z.1) :
    ContDiffAt ℝ ω (embed s β E) (0, z) :=
  (smooth_state s).contDiffAt.comp _ (contDiffAt_id.prodMk (root_branch s hβ hx hy).1)

theorem embed_zero (s : Side) {β E : ℝ} {z : Point} (hβ : 0 < β)
    (hx : 0 < position β E z.1) :
    embed s β E (0, z) = state s z (position β E z.1) := by
  rw [embed, root_zero s hβ hx]

theorem gap_positive (s : Side) {β E : ℝ} {z : Point} (hβ : 0 < β)
    (hx : 0 < position β E z.1) (hy : 0 < Coordinates.sq z.1) :
    ∀ᶠ p in 𝓝 ((0, z) : Params), 0 < gap p.1 (embed s β E p) := by
  have hq : 0 < Coordinates.sq (embed s β E (0, z)).1.1 := by
    rw [embed_zero s hβ hx]
    exact state_nonzero s hx hy
  have hs := smooth_gap contDiffAt_fst (smooth_embed s hβ hx hy) hq.ne'
  exact continuousAt_const.eventually_lt hs.continuousAt (by simpa using hq)

structure Valid (s : Side) (β E : ℝ) (p : Params) : Prop where
  positive : 0 < root s β E p
  fixed : physicalEnergy β (lift p.1 (embed s β E p)) = E
  separated : 0 < gap p.1 (embed s β E p)
  smooth : ContDiffAt ℝ ω (embed s β E) p
  smoothCorrection : ContDiffAt ℝ ω (correction s β E) p
  expansion : root s β E p = position β E p.2.1 + p.1 ^ 2 * correction s β E p

theorem valid_near (s : Side) {β E : ℝ} {z : Point} (hβ : 0 < β)
    (hx : 0 < position β E z.1) (hy : 0 < Coordinates.sq z.1) :
    ∀ᶠ p in 𝓝 ((0, z) : Params), Valid s β E p := by
  filter_upwards [(root_branch s hβ hx hy).2, gap_positive s hβ hx hy,
    (smooth_embed s hβ hx hy).eventually (by simp),
    (smooth_correction s hβ hx hy).eventually (by simp),
    eventual_root_change s hβ hx hy] with p hp hg hs hc he
  exact ⟨hp.1.1, hp.2, hg, hs, hc, he⟩

theorem valid_in_box (s : Side) {i : Fin 91} {full : Bool} {y v : ℝ}
    (hb : Certificate.Section.InBox i full y v) (η : Pair) :
    ∀ᶠ p in 𝓝 ((0, (y, v), η) : Params), Valid s (1 / 2000) (1001 / 2000) p := by
  apply valid_near s (by norm_num)
  · rw [position_fixed]
    exact hb.x_pos
  · exact lt_trans (by norm_num : (0 : ℝ) < (1 / 10) ^ 2) hb.high_pair

theorem valid_compact (s : Side) {β E : ℝ} {K : Set Point} (hβ : 0 < β)
    (hK : IsCompact K) (hx : ∀ z ∈ K, 0 < position β E z.1)
    (hy : ∀ z ∈ K, 0 < Coordinates.sq z.1) :
    ∃ δ > (0 : ℝ), ∀ ε : ℝ, |ε| ≤ δ → ∀ z ∈ K,
      ∀ᶠ p in 𝓝 ((ε, z) : Params), Valid s β E p := by
  obtain ⟨δ, hδ, hU⟩ := compact_tube (U := interior {p | Valid s β E p}) hK isOpen_interior
    (fun z hz => mem_interior_iff_mem_nhds.mpr (valid_near s hβ (hx z hz) (hy z hz)))
  exact ⟨δ, hδ, fun ε hε z hz => mem_interior_iff_mem_nhds.mp (hU ⟨abs_le.mp hε, hz⟩)⟩

theorem position_difference_le (s : Side) (β E ε : ℝ) (z : Point)
    (h : ∀ᶠ p in 𝓝 ((ε, z) : Params), Valid s β E p) (k : ℕ) :
    ‖iteratedFDeriv ℝ k (fun y : Point => root s β E (ε, y) - position β E y.1) z‖ ≤
      ε ^ 2 * ‖iteratedFDeriv ℝ k (correction s β E) (ε, z)‖ := by
  have hs := h.self_of_nhds.smoothCorrection
  have hc : ContDiffAt ℝ k (fun y : Point => correction s β E (ε, y)) z := by
    exact (hs.of_le le_top).comp (f := fun y : Point => (ε, y)) z
      (contDiffAt_const.prodMk contDiffAt_id)
  have hinc : ContinuousAt (fun y : Point => (ε, y)) z := by fun_prop
  have he : (fun y : Point => root s β E (ε, y) - position β E y.1) =ᶠ[𝓝 z]
      fun y => ε ^ 2 • correction s β E (ε, y) := by
    filter_upwards [hinc.eventually h] with y hy
    exact sub_eq_iff_eq_add'.mpr hy.expansion
  rw [(he.iteratedFDeriv ℝ k).eq_of_nhds, iteratedFDeriv_const_smul_apply' (a := ε ^ 2) hc,
    norm_smul, Real.norm_of_nonneg (sq_nonneg ε)]
  have hder := norm_iterated_slice (F := correction s β E)
    (U := interior {p | Valid s β E p}) k isOpen_interior
    (fun p hp => (show Valid s β E p from interior_subset hp).smoothCorrection.of_le le_top)
    (x := z) (ε := ε) (mem_interior_iff_mem_nhds.mpr h)
  exact mul_le_mul_of_nonneg_left hder (sq_nonneg ε)

/-- Uniform Cᵏ control on compact sets for each fixed k, with a single
detuning window for all the derivatives. The bound holds on either side
of ε = 0 and includes the two distinguished planes. -/
theorem uniform_section_change (s : Side) {β E : ℝ} {K : Set Point} (hβ : 0 < β)
    (hK : IsCompact K) (hx : ∀ z ∈ K, 0 < position β E z.1)
    (hy : ∀ z ∈ K, 0 < Coordinates.sq z.1) :
    ∃ δ > (0 : ℝ), (∀ ε : ℝ, |ε| ≤ δ → ∀ z ∈ K, Valid s β E (ε, z)) ∧
      ∀ k : ℕ, ∃ C > (0 : ℝ), ∀ ε : ℝ, |ε| ≤ δ → ∀ z ∈ K,
        ‖iteratedFDeriv ℝ k (fun y : Point => root s β E (ε, y) - position β E y.1) z‖ ≤ ε ^ 2 * C := by
  obtain ⟨δ, hδ, hnear⟩ := valid_compact s hβ hK hx hy
  have hv := fun ε hε z hz => (hnear ε hε z hz).self_of_nhds
  refine ⟨δ, hδ, hv, ?_⟩
  intro k
  have hc : ContinuousOn (iteratedFDeriv ℝ k (correction s β E)) (Set.Icc (-δ) δ ×ˢ K) := by
    rintro ⟨ε, z⟩ ⟨hε, hz⟩
    exact ((hv ε (abs_le.mpr hε) z hz).smoothCorrection.continuousAt_iteratedFDeriv
      (k := k) le_top).continuousWithinAt
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod hK).exists_bound_of_continuousOn hc
  refine ⟨max C 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), ?_⟩
  intro ε hε z hz
  apply (position_difference_le s β E ε z (hnear ε hε z hz) k).trans
  exact mul_le_mul_of_nonneg_left
    ((hC (ε, z) ⟨abs_le.mp hε, hz⟩).trans (le_max_left _ _)) (sq_nonneg ε)

/-- The high pair at every starting point of the interval calculation. -/
def boxes : Set Pair :=
  ⋃ i : Fin 91, Set.Icc (Certificate.Section.center i -
    (Certificate.Section.radius, Certificate.Section.radius))
    (Certificate.Section.center i + (Certificate.Section.radius, Certificate.Section.radius))

theorem compact_boxes : IsCompact boxes := isCompact_iUnion fun _ => isCompact_Icc

theorem in_box_of_mem {Y : Pair} (hy : Y ∈ boxes) :
    ∃ i : Fin 91, Certificate.Section.InBox i true Y.1 Y.2 := by
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hy
  obtain ⟨⟨h₁, h₂⟩, h₃, h₄⟩ := hi
  simp only [Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add] at h₁ h₂ h₃ h₄
  refine ⟨i, ?_, ?_⟩ <;> rw [Certificate.Section.widthReal, ite_eq_left rfl, abs_le] <;>
    constructor <;> linarith

/-- The only unbounded lifted coordinate is the angle. The energy equation
does not involve it. -/
def angleVector (θ : ℝ) : Point := (0, θ, 0)

theorem energy_angle (s : Side) (β ε : ℝ) (z : Point) (θ x : ℝ) :
    energy s β (ε, z + angleVector θ) x = energy s β (ε, z) x := by
  cases s <;> simp [energy_eq, error, state, energyError, angleVector]

theorem root_angle (s : Side) (β E ε : ℝ) (z : Point) (θ : ℝ) :
    root s β E (ε, z + angleVector θ) = root s β E (ε, z) := by
  have he : energy s β (ε, z + angleVector θ) = energy s β (ε, z) :=
    funext (energy_angle s β ε z θ)
  have hr : regular β (ε, z + angleVector θ) = regular β (ε, z) := by
    funext x
    simp [regular, angleVector]
  let pick (P : ℝ → Prop) : ℝ := by
    classical
    exact if h : ∃ x, P x then h.choose else 0
  exact congrArg pick (show (fun x => regular β (ε, z + angleVector θ) x ∧
    energy s β (ε, z + angleVector θ) x = E) = (fun x => regular β (ε, z) x ∧
    energy s β (ε, z) x = E) by rw [he, hr])

theorem correction_angle (s : Side) (β E ε : ℝ) (z : Point) (θ : ℝ) :
    correction s β E (ε, z + angleVector θ) = correction s β E (ε, z) := by
  simp only [correction, root_angle]
  cases s <;> simp [error, state, energyError, angleVector]

theorem gap_angle (s : Side) (β E ε : ℝ) (z : Point) (θ : ℝ) :
    gap ε (embed s β E (ε, z + angleVector θ)) = gap ε (embed s β E (ε, z)) := by
  simp only [gap, embed, root_angle]
  cases s <;> simp [state, angleVector]

theorem valid_angle (s : Side) (β E ε : ℝ) (z : Point) (θ : ℝ) (h : Valid s β E (ε, z)) :
    Valid s β E (ε, z + angleVector θ) := by
  let P : Params := (0, angleVector θ)
  have shift : (ε, z + angleVector θ) - P = ((ε, z) : Params) := by simp [P, Prod.mk_sub_mk]
  have hs : ContDiffAt ℝ ω (fun p : Params => p - P) (ε, z + angleVector θ) := by fun_prop
  have hprod : ContDiffAt ℝ ω (root s β E) (ε, z) := by
    have hmap : ContDiffAt ℝ ω (fun w => (lowPair s w).1) (embed s β E (ε, z)) := by
      cases s <;> simp only [lowPair] <;> fun_prop
    simpa only [Function.comp_def, embed, lowPair_state] using hmap.comp (ε, z) h.smooth
  have hsmooth {R : Params → ℝ} (hR : ∀ ε z θ, R (ε, z + angleVector θ) = R (ε, z))
      (h0 : ContDiffAt ℝ ω R (ε, z)) : ContDiffAt ℝ ω R (ε, z + angleVector θ) := by
    have he : R ∘ (fun p => p - P) = R := by
      funext p
      obtain ⟨ε', z'⟩ := p
      simpa [P, Prod.mk_sub_mk] using (hR ε' (z' - angleVector θ) θ).symm
    rw [← shift] at h0
    have hcomp := h0.comp (f := fun p => p - P) _ hs
    rwa [he] at hcomp

  refine ⟨by rw [root_angle]; exact h.positive, ?_, by rw [gap_angle]; exact h.separated,
    (smooth_state s).contDiffAt.comp _ (contDiffAt_id.prodMk (hsmooth (root_angle s β E) hprod)),
    hsmooth (correction_angle s β E) h.smoothCorrection, ?_⟩
  · change energy s β (ε, z + angleVector θ) (root s β E (ε, z + angleVector θ)) = E
    rw [energy_angle, root_angle]
    exact h.fixed
  · rw [root_angle, correction_angle]
    simpa [angleVector] using h.expansion

/-- Angular translations preserve the full derivative of the section displacement. -/
theorem derivative_angle (s : Side) (β E ε : ℝ) (k : ℕ) (z : Point) (θ : ℝ) :
    iteratedFDeriv ℝ k (fun y : Point => root s β E (ε, y) - position β E y.1)
      (z + angleVector θ) =
      iteratedFDeriv ℝ k (fun y : Point => root s β E (ε, y) - position β E y.1) z := by
  rw [← iteratedFDeriv_comp_add_right]
  simp only [root_angle, Prod.fst_add]
  simp [angleVector]

/-- Uniform in the 91 boxes, any real lift of the angle, and bounded momentum. -/
theorem uniform_boxes (s : Side) (M : ℝ) :
    ∃ δ > (0 : ℝ), (∀ ε : ℝ, |ε| ≤ δ → ∀ z : Point, z.1 ∈ boxes → |z.2.2| ≤ M →
      Valid s (1 / 2000) (1001 / 2000) (ε, z)) ∧
      ∀ k : ℕ, ∃ C > (0 : ℝ), ∀ ε : ℝ, |ε| ≤ δ → ∀ z : Point, z.1 ∈ boxes → |z.2.2| ≤ M →
        ‖iteratedFDeriv ℝ k (fun y : Point => root s (1 / 2000) (1001 / 2000) (ε, y) -
          Certificate.Section.x y.1.1 y.1.2) z‖ ≤ ε ^ 2 * C := by
  let K : Set Point := boxes ×ˢ ({0} : Set ℝ) ×ˢ Set.Icc (-M) M
  have hK : IsCompact K := compact_boxes.prod (isCompact_singleton.prod isCompact_Icc)
  have hx (z : Point) (hz : z ∈ K) : 0 < position (1 / 2000) (1001 / 2000) z.1 := by
    obtain ⟨i, hb⟩ := in_box_of_mem hz.1
    rw [position_fixed]
    exact hb.x_pos
  have hy (z : Point) (hz : z ∈ K) : 0 < Coordinates.sq z.1 := by
    obtain ⟨i, hb⟩ := in_box_of_mem hz.1
    exact lt_trans (by norm_num : (0 : ℝ) < (1 / 10) ^ 2) hb.high_pair
  obtain ⟨δ, hδ, hv, hd⟩ := uniform_section_change s (by norm_num) hK hx hy
  refine ⟨δ, hδ, ?_, ?_⟩
  · rintro ε hε ⟨Y, θ, ℓ⟩ hY hℓ
    have h := hv ε hε (Y, 0, ℓ) ⟨hY, rfl, abs_le.mp hℓ⟩
    simpa [angleVector, Prod.mk_add_mk] using valid_angle s _ _ ε _ θ h
  · intro k
    obtain ⟨C, hC, hc⟩ := hd k
    refine ⟨C, hC, ?_⟩
    rintro ε hε ⟨Y, θ, ℓ⟩ hY hℓ
    have h := hc ε hε (Y, 0, ℓ) ⟨hY, rfl, abs_le.mp hℓ⟩
    rw [← derivative_angle s _ _ ε k _ θ] at h
    simp only [position_fixed] at h
    simpa [angleVector, Prod.mk_add_mk] using h

end Kirchhoff.Slow.Section
