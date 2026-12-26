module

public import Kirchhoff.Cascade.ShortArcs
public import Mathlib.Analysis.Calculus.MeanValue

@[expose] public section

/-!
# Comparison of two actual and two ideal section crossings

A common transverse tangent controls the difference of the two time shifts.
Only the ideal trajectory difference needs a derivative bound at common times.
The estimates work when the size D of the data difference is zero.
-/

noncomputable section

namespace Kirchhoff.Gevrey.EventDiff

open Set Kirchhoff.Modal Kirchhoff.Cascade.ShortArcs

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f g df dg F G dF dG : ℝ → V} {l r s t S T m K ε D : ℝ}
    {v : V} {ℓ : V →L[ℝ] ℝ}

/-- A time increment differs from its affine approximation by at most
the length of the increment times the slope error. -/
theorem increment_affine
    (hf : ∀ u ∈ Icc l r, HasDerivAt f (df u) u)
    (hv : ∀ u ∈ Icc l r, ‖df u - v‖ ≤ ε) (hs : s ∈ Icc l r) (ht : t ∈ Icc l r) :
    ‖f s - f t - (s - t) • v‖ ≤ ε * |s - t| := by
  have hd (u) (hu : u ∈ Icc l r) :
      HasDerivWithinAt (fun x => f x - x • v) (df u - v) (Icc l r) u := by
    have h : HasDerivAt (fun x : ℝ => x • v) v u := by
      simpa only [one_smul] using (hasDerivAt_id' u).smul_const v
    exact ((hf u hu).sub h).hasDerivWithinAt
  have h := (convex_Icc l r).norm_image_sub_le_of_norm_hasDerivWithin_le hd hv ht hs
  rw [sub_smul, sub_sub_sub_comm, ← Real.norm_eq_abs]
  exact h

private theorem normal_bound {w : V} {x : ℝ}
    (hℓ : ∀ z, |ℓ z| ≤ ‖z‖) (hm : 0 < m) (hv : m ≤ ℓ v) (hw : ℓ w = 0) :
    |x| * m ≤ ‖w - x • v‖ := by
  have h := hℓ (w - x • v)
  rw [map_sub, hw, zero_sub, abs_neg, map_smul, smul_eq_mul, abs_mul,
    abs_of_nonneg (hm.le.trans hv)] at h
  exact (mul_le_mul_of_nonneg_left hv (abs_nonneg _)).trans h

def timeFactor (K m : ℝ) : ℝ := 2 * K / m

def linearFactor (K m : ℝ) : ℝ := 2 * timeFactor K m + 1 + K

def timeError (K m : ℝ) : ℝ := linearFactor K m / m

def outputError (K m : ℝ) : ℝ := linearFactor K m + timeError K m * K

theorem timeFactor_nonneg (hK : 0 ≤ K) (hm : 0 < m) : 0 ≤ timeFactor K m := by
  unfold timeFactor
  positivity

theorem linearFactor_nonneg (hK : 0 ≤ K) (hm : 0 < m) : 0 ≤ linearFactor K m := by
  unfold linearFactor timeFactor
  positivity

theorem timeError_nonneg (hK : 0 ≤ K) (hm : 0 < m) : 0 ≤ timeError K m :=
  div_nonneg (linearFactor_nonneg hK hm) hm.le

theorem outputError_nonneg (hK : 0 ≤ K) (hm : 0 < m) : 0 ≤ outputError K m :=
  add_nonneg (linearFactor_nonneg hK hm) (mul_nonneg (timeError_nonneg hK hm) hK)

/-- One pair of crossings, both on the same section. -/
structure Crosses (f g df : ℝ → V) (s t : ℝ) (I : Set ℝ) (ℓ : V →L[ℝ] ℝ) (v : V)
    (K ε D : ℝ) : Prop where
  left : s ∈ I
  right : t ∈ I
  zero_left : ℓ (f s) = 0
  zero_right : ℓ (g t) = 0
  deriv : ∀ u ∈ I, HasDerivAt f (df u) u
  tangent : ∀ u ∈ I, ‖df u - v‖ ≤ ε
  diff : ‖f t - g t‖ ≤ K * D

namespace Crosses

theorem time (h : Crosses f g df s t (Icc l r) ℓ v K ε D)
    (hℓ : ∀ z, |ℓ z| ≤ ‖z‖) (hm : 0 < m) (hv : m ≤ ℓ v) (hε : ε ≤ m / 2) :
    |s - t| ≤ timeFactor K m * D := by
  have hz : ℓ (f s - g t) = 0 := by rw [map_sub, h.zero_left, h.zero_right, sub_zero]
  have hb := normal_bound (x := s-t) hℓ hm hv hz
  have he := increment_affine h.deriv h.tangent h.left h.right
  have hid : f s - g t - (s - t) • v =
      (f s - f t - (s - t) • v) + (f t - g t) := by abel
  rw [hid] at hb
  have hx := hb.trans ((norm_add_le ..).trans (add_le_add he h.diff))
  have hs := mul_le_mul_of_nonneg_right hε (abs_nonneg (s-t))
  rw [timeFactor, div_mul_eq_mul_div, le_div_iff₀ hm]
  linarith only [hx, hs]

theorem linear (h : Crosses f g df s t (Icc l r) ℓ v K ε D)
    (hℓ : ∀ z, |ℓ z| ≤ ‖z‖) (hm : 0 < m) (hv : m ≤ ℓ v)
    (he : 0 ≤ ε) (hε : ε ≤ m / 2) :
    ‖(f s - g t) - (f t - g t) - (s - t) • v‖ ≤ ε * (timeFactor K m * D) := by
  rw [sub_sub_sub_cancel_right]
  exact (increment_affine h.deriv h.tangent h.left h.right).trans
    (mul_le_mul_of_nonneg_left (h.time hℓ hm hv hε) he)

end Crosses

/-- Quantitative comparison of stopped states and stopping times. The
crossing points may lie on either side of their respective ideal stops. -/
theorem stopped
    (h : Crosses f g df s t (Icc l r) ℓ v K ε D)
    (h₀ : Crosses F G dF S T (Icc l r) ℓ v K ε D)
    (hℓ : ∀ z, |ℓ z| ≤ ‖z‖) (hm : 0 < m) (hv : m ≤ ℓ v) (hV : ‖v‖ ≤ K)
    (hD : 0 ≤ D) (hε : ε ≤ m / 2)
    (ht : |t - T| ≤ ε)
    (hclose : ‖(f t - g t) - (F t - G t)‖ ≤ ε * D)
    (hg : ∀ u ∈ Icc l r, HasDerivAt G (dG u) u)
    (hd : ∀ u ∈ Icc l r, ‖dF u - dG u‖ ≤ K * D) :
    |s - t| ≤ timeFactor K m * D ∧
    |s - t - (S - T)| ≤ timeError K m * ε * D ∧
    ‖(f s - g t) - (F S - G T)‖ ≤ outputError K m * ε * D := by
  have hK := (norm_nonneg _).trans hV
  have he := (abs_nonneg _).trans ht
  have hder (u) (hu : u ∈ Icc l r) :
      HasDerivWithinAt (fun x => F x - G x) (dF u - dG u) (Icc l r) u :=
    ((h₀.deriv u hu).sub (hg u hu)).hasDerivWithinAt
  have heq : ‖(f t - g t) - (F T - G T)‖ ≤ ε * D + K * D * ε := by
    have hmv := (convex_Icc l r).norm_image_sub_le_of_norm_hasDerivWithin_le
      hder hd h₀.right h.right
    rw [Real.norm_eq_abs] at hmv
    exact (norm_sub_le_norm_sub_add_norm_sub _ (F t - G t) _).trans
      (add_le_add hclose (hmv.trans (mul_le_mul_of_nonneg_left ht (mul_nonneg hK hD))))
  have hlin :
      ‖((f s - g t) - (F S - G T)) - ((s - t) - (S - T)) • v‖ ≤ linearFactor K m * ε * D := by
    have hlin₁ := h.linear hℓ hm hv he hε
    have hlin₂ := h₀.linear hℓ hm hv he hε
    have hid : ((f s - g t) - (F S - G T)) - ((s - t) - (S - T)) • v =
        ((f s - g t) - (f t - g t) - (s - t) • v -
        ((F S - G T) - (F T - G T) - (S - T) • v)) + ((f t - g t) - (F T - G T)) := by
      rw [sub_smul]
      abel
    rw [hid]
    exact (norm_add_le ..).trans ((add_le_add ((norm_sub_le ..).trans
      (add_le_add hlin₁ hlin₂)) heq).trans_eq (by unfold linearFactor; ring))
  have hz : ℓ ((f s - g t) - (F S - G T)) = 0 := by
    simp only [map_sub, h.zero_left, h.zero_right, h₀.zero_left, h₀.zero_right, sub_zero]
  have hstop : |s - t - (S - T)| ≤ timeError K m * ε * D := by
    rw [timeError, div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hm]
    exact (normal_bound hℓ hm hv hz).trans hlin
  refine ⟨h.time hℓ hm hv hε, hstop, ?_⟩
  have hl : ‖((s-t)-(S-T)) • v‖ ≤ timeError K m * ε * D * K := by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul hstop hV (norm_nonneg _) ((abs_nonneg _).trans hstop)
  have hz₁ := (norm_add_le ..).trans (add_le_add hlin hl)
  rw [sub_add_cancel] at hz₁
  exact hz₁.trans_eq (by unfold outputError; ring)

section Modal

variable {ι : Type*} [Fintype ι]

/-- Position functional for a receiving chart. -/
def coordinate (j : ι) : State ι →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj j).comp (ContinuousLinearMap.fst ℝ (ι → ℝ) (ι → ℝ))

omit [Fintype ι] in
@[simp] theorem coordinate_apply (j : ι) (z : State ι) : coordinate j z = z.1 j := rfl

theorem coordinate_le (j : ι) (z : State ι) : |coordinate j z| ≤ ‖z‖ := (coords_le z j).1

end Modal
#print axioms stopped

end Kirchhoff.Gevrey.EventDiff
