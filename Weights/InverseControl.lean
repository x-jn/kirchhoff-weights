module

public import Weights.InverseKernel

@[expose] public section

/-!
# Uniform estimates along a truncated connection

Near the two cuts, all weights with adjacent ratios bounded by L are
compared to the single envelope L^|i|. The kernel result therefore gives
one compactness estimate for the entire family. Outside that fixed
window the split coordinates give estimates independent of the weight.
-/

noncomputable section

namespace Kirchhoff.Weights.Inverse

open Cascade.UniformInverse Filter Set

variable {J : Type*} [Fintype J] {L q d : ℝ} {w : ℤ → ℝ}
    {A : ℤ → Operator J} {D : Operator J}

def envelope (L : ℝ) (i : ℤ) := L ^ i.natAbs

theorem envelope_admissible (hL : 1 ≤ L) : Admissible (envelope L) L := by
  have hp := zero_lt_one.trans_le hL
  constructor
  · intro i
    exact pow_pos hp _
  · intro i
    unfold envelope
    rw [← pow_succ']
    exact pow_le_pow_right₀ hL (by omega)
  · intro i
    unfold envelope
    rw [← pow_succ']
    exact pow_le_pow_right₀ hL (by omega)

theorem Admissible.enclosure (hw : Admissible w L) (hL : 1 ≤ L) (i : ℤ) :
    w i ≤ envelope L i * w 0 ∧ w 0 ≤ envelope L i * w i := by
  have hp := (zero_le_one.trans hL)
  have step (s t : ℤ) (ht : t.natAbs = s.natAbs + 1)
      (hf : w t ≤ L * w s) (hb : w s ≤ L * w t)
      (ih : w s ≤ envelope L s * w 0 ∧ w 0 ≤ envelope L s * w s) :
      w t ≤ envelope L t * w 0 ∧ w 0 ≤ envelope L t * w t := by
    have e : envelope L t = L * envelope L s := by rw [envelope, ht, pow_succ']; rfl
    rw [e]
    constructor
    · rw [mul_assoc]
      exact hf.trans (mul_le_mul_of_nonneg_left ih.1 hp)
    · rw [mul_comm L, mul_assoc]
      exact ih.2.trans (mul_le_mul_of_nonneg_left hb (pow_nonneg hp _))
  induction i using Int.inductionOn' (b := 0) with
  | zero => simp [envelope]
  | succ i hi ih => exact step _ _ (by omega) (hw.forward i) (hw.backward i) ih
  | pred i hi ih =>
    exact step i (i-1) (by omega) (by simpa using hw.backward (i-1))
      (by simpa using hw.forward (i-1)) ih

private def adjust (w : ℤ → ℝ) (L : ℝ) (i : ℤ) :=
  w i / (envelope L i * w 0)

private theorem adjust_pos (hw : Admissible w L) (hL : 1 ≤ L) (i : ℤ) :
    0 < adjust w L i :=
  div_pos (hw.pos _) (mul_pos ((envelope_admissible hL).pos _) (hw.pos _))

private theorem adjust_le (hw : Admissible w L) (hL : 1 ≤ L) (i : ℤ) :
    adjust w L i ≤ 1 :=
  (div_le_one (mul_pos ((envelope_admissible hL).pos _) (hw.pos _))).2
    (hw.enclosure hL i).1

private theorem adjust_lower (hw : Admissible w L) (hL : 1 ≤ L) {R : ℕ}
    {i : ℤ} (hi : i ∈ Icc (-(R:ℤ)) R) :
    1 ≤ (L^R)^2 * adjust w L i := by
  have hp := (envelope_admissible hL).pos i
  have hb : envelope L i ≤ L^R := pow_le_pow_right₀ hL (by
    simp only [mem_Icc] at hi
    omega)
  rw [adjust, ← mul_div_assoc, le_div_iff₀ (mul_pos hp (hw.pos 0)), one_mul, pow_two]
  calc
    _ ≤ envelope L i * (envelope L i * w i) :=
      mul_le_mul_of_nonneg_left (hw.enclosure hL i).2 hp.le
    _ = envelope L i * envelope L i * w i := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_self_le_mul_self hp.le hb) (hw.pos i).le

private theorem adjusted_residual (hw : Admissible w L) (hL : 1 ≤ L)
    (A : ℤ → Operator J) (i : ℤ) (x y : Space J) :
    adjust w L (i+1) • y - scaled A (envelope L) i (adjust w L i • x) =
    adjust w L (i+1) • (y - scaled A w i x) := by
  have hw₀ := hw.pos 0
  have hw₁ := hw.pos (i+1)
  have he₀ := (envelope_admissible hL).pos i
  have he₁ := (envelope_admissible hL).pos (i+1)
  rw [smul_sub, scaled_apply, scaled_apply, map_smul, smul_smul, smul_smul]
  congr 2
  unfold adjust
  field_simp

theorem Hyperbolic.cut (h : Hyperbolic A L) (hL : 1 ≤ L)
    (R : ℕ) {T : ℝ} (hT : 0 < T) :
    ∀ᶠ n : ℕ in atTop, ∀ w : ℤ → ℝ, Admissible w L →
    ∀ x : ℤ → Space J, (∀ i, ‖x i‖ ≤ 1) →
      (∀ i ∈ Icc (-(n:ℤ)) n, ‖x (i+1) - scaled A w i (x i)‖ ≤ tol n) →
      ∀ i ∈ Icc (-(R:ℤ)) R, ‖x i‖ ≤ T := by
  have henv := h.scaled_kernel hL (envelope_admissible hL)
  have hp : 0 < (L^R)^2 := pow_pos (pow_pos (zero_lt_one.trans_le hL) _) _
  filter_upwards [cut_estimate henv R (div_pos hT hp)] with n hn
  intro w hw x hx he i hi
  have hb (k : ℤ) (z : Space J) : ‖adjust w L k • z‖ ≤ ‖z‖ := by
    rw [norm_smul, Real.norm_of_nonneg (adjust_pos hw hL k).le]
    exact mul_le_of_le_one_left (norm_nonneg _) (adjust_le hw hL k)
  have hu := hn (fun k => adjust w L k • x k) (fun k => (hb _ _).trans (hx k))
    (fun k hk => by
      rw [adjusted_residual hw hL]
      exact (hb _ _).trans (he k hk)) i hi
  rw [norm_smul, Real.norm_of_nonneg (adjust_pos hw hL i).le, le_div_iff₀ hp] at hu
  calc
    _ ≤ (L^R)^2 * adjust w L i * ‖x i‖ :=
      le_mul_of_one_le_left (norm_nonneg _) (adjust_lower hw hL hi)
    _ = adjust w L i * ‖x i‖ * (L^R)^2 := by ring
    _ ≤ _ := hu

theorem Near.propagates (h : Near D q d) (hq : 0 ≤ q) (hq' : q < 1)
    (hd : 0 ≤ d) {T : ℝ} (hsmall : q*T + d + d ≤ T) :
    Propagates D T d := by
  intro x y hx hy j
  obtain ⟨hs,hu⟩ := h x j
  obtain ⟨h₁,h₂⟩ := coord_le (y-D x) j
  have he₂ : |(y j).2| - |(D x j).2| ≤ d :=
    (abs_sub_abs_le_abs_sub _ _).trans (h₂.trans hy)
  have he₁ : |(D x j).1| - |(y j).1| ≤ d := by
    apply (abs_sub_abs_le_abs_sub _ _).trans
    rw [abs_sub_comm]
    exact h₁.trans hy
  have hx' := mul_le_of_le_one_right hd hx
  constructor
  · intro hs'
    linarith [mul_le_mul_of_nonneg_left hs' hq]
  · intro hu'
    have he : |(D x j).1| ≤ T+d := by linarith
    have he' := mul_le_mul_of_nonneg_left he hq
    have hqd := mul_le_of_le_one_left hd hq'.le
    linarith

theorem Hyperbolic.tails_uniform (h : Hyperbolic A L) (hL : 1 ≤ L)
    {T : ℝ} (hT : 0 < T) :
    ∀ᶠ n : ℕ in atTop, ∀ w : ℤ → ℝ, Admissible w L →
      ∀ i : ℤ, i ≤ -(n:ℤ) ∨ (n:ℤ) ≤ i → Propagates (scaled A w i) T (tol n) := by
  obtain ⟨q,hq,hq',hnear⟩ := h.tails
  have hpos := zero_lt_one.trans_le hL
  let d := (1-q*L) * T / 2
  have hd : 0 < d := half_pos (mul_pos (sub_pos.mpr hq') hT)
  obtain ⟨N,hN⟩ := hnear _ (div_pos hd hpos)
  filter_upwards [eventually_ge_atTop N, small_tol hd] with n hn hn'
  intro w hw i hi
  have hscaled := (hN i (by omega)).scaled hL hq (div_pos hd hpos).le hw
  rw [div_mul_cancel₀ _ hpos.ne'] at hscaled
  exact (hscaled.propagates (mul_nonneg hq hpos.le) hq' hd.le
    (by unfold d; linarith)).mono hn'

private theorem forwards {a b : ℤ} {p : ℤ → Prop} (ha : p a)
    (h : ∀ i, a ≤ i → i < b → p i → p (i+1)) :
    ∀ i, a ≤ i → i ≤ b → p i := by
  intro i
  induction i using Int.inductionOn' (b := a) with
  | zero => exact fun _ _ => ha
  | succ i hi ih =>
    intro _ hb
    exact h i hi (by omega) (ih hi (by omega))
  | pred i hi _ => intro _ _; omega

private theorem backwards {a b : ℤ} {p : ℤ → Prop} (hb : p b)
    (h : ∀ i, a ≤ i → i < b → p (i+1) → p i) :
    ∀ i, a ≤ i → i ≤ b → p i := by
  intro i
  induction i using Int.inductionOn' (b := b) with
  | zero => exact fun _ _ => hb
  | succ i hi _ => intro _ _; omega
  | pred i hi ih =>
    intro ha _
    apply h (i-1) ha (by omega)
    simpa only [sub_add_cancel] using ih (by omega) hi

/-- Uniform version of the two passes in
`Kirchhoff.Cascade.UniformInverse.Regular.control`. Neither adjacent
weight quotients nor half-length ratios need to have limits. -/
theorem Hyperbolic.control (h : Hyperbolic A L) (hL : 1 ≤ L)
    {T : ℝ} (hT : 0 < T) (hT' : T ≤ 1/2) :
    ∀ᶠ n : ℕ in atTop, ∀ w : ℤ → ℝ, Admissible w L → Controls (scaled A w) T n := by
  obtain ⟨R,hR,hR'⟩ := ((h.tails_uniform hL hT).and
    (h.tails_uniform hL (by norm_num : (0:ℝ) < 1/2))).exists
  filter_upwards [h.cut hL R hT, eventually_ge_atTop R] with n hn hn'
  intro w hw l r hl hr x hx he
  have near : ∀ i ∈ Icc (-(R:ℤ)) R, ‖x i‖ ≤ T := by
    apply hn w hw x hx
    rintro i ⟨hi,hi'⟩
    exact he i (by omega) (by omega)
  have hu (i : ℤ) (hi : l ≤ i) (hi' : i < r) (j : J) :
      (|(x (i+1) j).1| ≤ T → |(x i j).1| ≤ T) ∧
      (|(x (i+1) j).1| ≤ 1/2 → |(x i j).1| ≤ 1/2) := by
    by_cases hfar : i ≤ -(R:ℤ) ∨ (R:ℤ) ≤ i
    · have hs := (he i hi hi').trans (tol_anti hn')
      exact ⟨(hR w hw i hfar _ _ (hx i) hs j).2, (hR' w hw i hfar _ _ (hx i) hs j).2⟩
    · have hb := (coord_le (x i) j).1.trans (near i ⟨by omega, by omega⟩)
      exact ⟨fun _ => hb, fun _ => hb.trans hT'⟩
  have hs (i : ℤ) (hi : l ≤ i) (hi' : i < r) (j : J) :
      (|(x i j).2| ≤ T → |(x (i+1) j).2| ≤ T) ∧
      (|(x i j).2| ≤ 1/2 → |(x (i+1) j).2| ≤ 1/2) := by
    by_cases hfar : i ≤ -(R:ℤ) ∨ (R:ℤ) ≤ i
    · have hs := (he i hi hi').trans (tol_anti hn')
      exact ⟨(hR w hw i hfar _ _ (hx i) hs j).1, (hR' w hw i hfar _ _ (hx i) hs j).1⟩
    · have hb := (coord_le (x (i+1)) j).2.trans (near (i+1) ⟨by omega, by omega⟩)
      exact ⟨fun _ => hb, fun _ => hb.trans hT'⟩
  constructor
  · intro j
    have h₀ := near 0 ⟨by omega, by omega⟩
    exact ⟨backwards (a := l) (b := 0) (p := fun i => |(x i j).1| ≤ T)
        ((coord_le _ j).1.trans h₀)
        (fun i hi _ => (hu i hi (by omega) j).1) l le_rfl (by omega),
      forwards (a := 0) (b := r) (p := fun i => |(x i j).2| ≤ T)
        ((coord_le _ j).2.trans h₀)
        (fun i _ hi' => (hs i (by omega) hi' j).1) r (by omega) le_rfl⟩
  · rintro hin i ⟨hi,hi'⟩
    apply (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)).2
    intro j
    rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
    exact max_le
      (backwards (a := l) (b := r) (p := fun i => |(x i j).1| ≤ 1/2)
        (hin j).2 (fun k hk hk' => (hu k hk hk' j).2) i hi hi')
      (forwards (a := l) (b := r) (p := fun i => |(x i j).2| ≤ 1/2)
        (hin j).1 (fun k hk hk' => (hs k hk hk' j).2) i hi hi')

end Kirchhoff.Weights.Inverse
