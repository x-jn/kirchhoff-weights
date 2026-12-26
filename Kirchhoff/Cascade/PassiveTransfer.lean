module

public import Kirchhoff.Cascade.BoundStates
public import Kirchhoff.Cascade.Resonance
public import Kirchhoff.Cascade.Products
public import Kirchhoff.Cascade.Directions
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.GCongr

@[expose] public section

/-!
# The passive propagator in physical coordinates

The two columns of the finite time Hill solution define a continuous linear
map for each pair of times. Negative durations use the reflected coefficient
and the opposite frequency. The resulting full real trajectory gives a
single transfer law for central flights, either half of a stay, and their
inverses.
-/

noncomputable section

open Set Filter MeasureTheory Topology Module
open scoped NNReal
namespace Kirchhoff.Cascade.PassiveTransfer

open BoundStates

abbrev Pair := ℝ × ℝ
abbrev Op := Pair →L[ℝ] Pair

variable {c d : ℝ → ℝ} {ρ σ s t T : ℝ}

/-- The forward transfer, evaluated at a nonnegative duration. -/
def forward (c : ℝ → ℝ) (ρ T : ℝ) : Op :=
  (Matrix.toLin (Basis.finTwoProd ℝ) (Basis.finTwoProd ℝ)
    (Hill.transfer c T ρ)).toContinuousLinearMap

theorem forward_apply (hc : ContinuousOn c (Icc 0 T)) (hT : 0 ≤ T) (ρ : ℝ) (z : Pair) :
    forward c ρ T z = Hill.column c ρ z T := by
  have h := (Hill.column_solves hc hT ρ z).represent hc (right_mem_Icc.mpr hT)
  rw [Hill.column_zero] at h
  refine Eq.trans ?_ h.symm
  change Matrix.toLin (Basis.finTwoProd ℝ) (Basis.finTwoProd ℝ)
    (Hill.transfer c T ρ) z = _
  rw [Hill.transfer, Matrix.toLin_finTwoProd_apply]
  ext <;> simp [mul_comm]

theorem det_forward (hc : ContinuousOn c (Icc 0 T)) (hT : 0 ≤ T) (ρ : ℝ) :
    (forward c ρ T).det = 1 := by
  change LinearMap.det (Matrix.toLin (Basis.finTwoProd ℝ) (Basis.finTwoProd ℝ)
    (Hill.transfer c T ρ)) = 1
  rw [LinearMap.det_toLin, Hill.det_transfer hc hT]

theorem trace_forward (hc : ContinuousOn c (Icc 0 T)) (hT : 0 ≤ T) (ρ : ℝ) :
    Elliptic.tr (forward c ρ T) = Hill.trace c T ρ := by
  change LinearMap.trace ℝ Pair (Matrix.toLin (Basis.finTwoProd ℝ) (Basis.finTwoProd ℝ)
    (Hill.transfer c T ρ)) = _
  rw [Matrix.trace_toLin_eq, Hill.trace_transfer hc hT]

/-- Transfer from zero, with a signed duration. -/
def fundamental (c : ℝ → ℝ) (ρ t : ℝ) : Op :=
  if 0 ≤ t then forward c ρ t else forward (fun u => c (-u)) (-ρ) (-t)

theorem fundamental_pos (hc : Continuous c) (ρ : ℝ) (z : Pair) (ht : 0 ≤ t) :
    fundamental c ρ t z = Hill.column c ρ z t := by
  rw [fundamental, ite_eq_left ht, forward_apply hc.continuousOn ht]

theorem fundamental_neg (hc : Continuous c) (ρ : ℝ) (z : Pair) (ht : t ≤ 0) :
    fundamental c ρ t z = Hill.column (fun u => c (-u)) (-ρ) z (-t) := by
  rcases ht.eq_or_lt with rfl | h
  · simp [fundamental_pos hc ρ z le_rfl]
  · rw [fundamental, ite_eq_right h.not_ge]
    exact forward_apply (hc.comp continuous_neg).continuousOn (neg_nonneg.mpr h.le) _ _

theorem det_fundamental (hc : Continuous c) (ρ t : ℝ) :
    (fundamental c ρ t).det = 1 := by
  rw [fundamental]
  split_ifs with ht
  · exact det_forward hc.continuousOn ht _
  · exact det_forward (hc.comp continuous_neg).continuousOn (neg_nonneg.mpr (le_of_not_ge ht)) _

private theorem paste {f g : ℝ → ℝ}
    (hp : ∀ T : ℝ, 0 < T → ∀ t ∈ Icc 0 T, HasDerivWithinAt f (g t) (Icc 0 T) t)
    (hm : ∀ T : ℝ, 0 < T → ∀ t ∈ Icc (-T) 0, HasDerivWithinAt f (g t) (Icc (-T) 0) t) :
    ∀ t, HasDerivAt f (g t) t := by
  intro t
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · exact (hm (1 - t) (by linarith) t ⟨by linarith, ht.le⟩).hasDerivAt
      (Icc_mem_nhds (by linarith) ht)
  · have hh := (hm 1 one_pos 0 (by simp)).union (hp 1 one_pos 0 (by simp))
    rw [Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)] at hh
    exact hh.hasDerivAt (Icc_mem_nhds (by norm_num) one_pos)
  · exact (hp (t + 1) (by linarith) t ⟨ht.le, by linarith⟩).hasDerivAt
      (Icc_mem_nhds ht (by linarith))

/-- The derivative at the shared initial point is obtained from both sides. -/
theorem fundamental_solves (hc : Continuous c) (ρ : ℝ) (z : Pair) :
    Solves c ρ (fun t => (fundamental c ρ t z).1) (fun t => (fundamental c ρ t z).2) := by
  let X (t : ℝ) := (fundamental c ρ t z).1
  let V (t : ℝ) := (fundamental c ρ t z).2
  have hp (T : ℝ) (hT : 0 < T) (t : ℝ) (ht : t ∈ Icc 0 T) :
      HasDerivWithinAt X (ρ * V t) (Icc 0 T) t ∧
      HasDerivWithinAt V (-ρ * c t * X t) (Icc 0 T) t := by
    obtain ⟨h₁, h₂⟩ := (Hill.column_solves hc.continuousOn hT.le ρ z).on_closed
      hc.continuousOn hT ht
    unfold X V
    rw [fundamental_pos hc ρ z ht.1]
    exact ⟨h₁.congr_of_mem (fun u hu => congrArg Prod.fst (fundamental_pos hc ρ z hu.1)) ht,
      h₂.congr_of_mem (fun u hu => congrArg Prod.snd (fundamental_pos hc ρ z hu.1)) ht⟩
  have hm (T : ℝ) (hT : 0 < T) (t : ℝ) (ht : t ∈ Icc (-T) 0) :
      HasDerivWithinAt X (ρ * V t) (Icc (-T) 0) t ∧
      HasDerivWithinAt V (-ρ * c t * X t) (Icc (-T) 0) t := by
    have hc' : Continuous (fun u => c (-u)) := hc.comp continuous_neg
    have hmaps : MapsTo (fun u : ℝ => -u) (Icc (-T) 0) (Icc 0 T) :=
      fun _ hu => ⟨neg_nonneg.mpr hu.2, neg_le.mp hu.1⟩
    have hn : HasDerivWithinAt (fun u : ℝ => -u) (-1) (Icc (-T) 0) t :=
      (hasDerivAt_id' t).neg.hasDerivWithinAt
    obtain ⟨h₁, h₂⟩ := (Hill.column_solves hc'.continuousOn hT.le (-ρ) z).on_closed
      hc'.continuousOn hT (hmaps ht)
    have h₁' := (h₁.comp t hn hmaps).congr_of_mem (f₁ := X)
      (fun u hu => congrArg Prod.fst (fundamental_neg hc ρ z hu.2)) ht
    have h₂' := (h₂.comp t hn hmaps).congr_of_mem (f₁ := V)
      (fun u hu => congrArg Prod.snd (fundamental_neg hc ρ z hu.2)) ht
    exact ⟨h₁'.congr_deriv (by unfold V; rw [fundamental_neg hc ρ z ht.2]; ring),
      h₂'.congr_deriv (by unfold X; rw [fundamental_neg hc ρ z ht.2, neg_neg t]; ring)⟩
  intro t
  exact ⟨paste (f := X) (g := fun u => ρ * V u) (fun T hT u hu => (hp T hT u hu).1)
      (fun T hT u hu => (hm T hT u hu).1) t,
    paste (f := V) (g := fun u => -ρ * c u * X u) (fun T hT u hu => (hp T hT u hu).2)
      (fun T hT u hu => (hm T hT u hu).2) t⟩

/-- Transfer between two arbitrary physical times in the same coefficient. -/
def transfer (c : ℝ → ℝ) (ρ s t : ℝ) : Op :=
  fundamental (fun u => c (s + u)) ρ (t - s)

theorem det_transfer (hc : Continuous c) (ρ s t : ℝ) :
    (transfer c ρ s t).det = 1 :=
  det_fundamental (hc.comp (continuous_const.add continuous_id)) _ _

theorem trace_transfer (hc : Continuous c) (hT : 0 ≤ T) (ρ : ℝ) :
    Elliptic.tr (transfer c ρ 0 T) = Hill.trace c T ρ := by
  simpa [transfer, fundamental, hT] using trace_forward hc.continuousOn hT ρ

theorem transfer_self (hc : Continuous c) (ρ s : ℝ) : transfer c ρ s s = 1 := by
  apply ContinuousLinearMap.ext
  intro z
  have hd : Continuous (fun u => c (s + u)) := hc.comp (continuous_const.add continuous_id)
  rw [transfer, sub_self, fundamental_pos hd ρ z le_rfl, Hill.column_zero]
  rfl

theorem solves (hc : Continuous c) (ρ s : ℝ) (z : Pair) :
    Solves c ρ (fun t => (transfer c ρ s t z).1) (fun t => (transfer c ρ s t z).2) := by
  have hd : Continuous (fun u => c (s + u)) := hc.comp (continuous_const.add continuous_id)
  intro t
  have h := fundamental_solves hd ρ z (t - s)
  have h₁ := h.1.comp t ((hasDerivAt_id' t).sub_const s)
  have h₂ := h.2.comp t ((hasDerivAt_id' t).sub_const s)
  rw [mul_one] at h₁
  rw [mul_one, add_sub_cancel] at h₂
  exact ⟨h₁, h₂⟩

theorem area {X V Y W : ℝ → ℝ} (h₁ : Solves c ρ X V) (h₂ : Solves c ρ Y W)
    (s t : ℝ) : Hill.wedge (X t, V t) (Y t, W t) = Hill.wedge (X s, V s) (Y s, W s) := by
  let a (u : ℝ) := Hill.wedge (X u, V u) (Y u, W u)
  have h (u : ℝ) : HasDerivAt a 0 u := by
    refine (((h₁ u).1.mul (h₂ u).2).sub ((h₁ u).2.mul (h₂ u).1)).congr_deriv ?_
    ring
  exact is_const_of_deriv_eq_zero (fun u => (h u).differentiableAt)
    (fun u => (h u).deriv) t s

private theorem expand (a b z : Pair) :
    Hill.wedge a b • z = Hill.wedge z b • a + Hill.wedge a z • b := by
  ext <;> simp [Hill.wedge] <;> ring

/-- Every global column is obtained from its value at any one cut. -/
theorem apply_solution (hc : Continuous c) {x v : ℝ → ℝ}
    (h : Solves c ρ x v) (s t : ℝ) :
    transfer c ρ s t (x s, v s) = (x t, v t) := by
  let A (u : ℝ) := transfer c ρ s u (1, 0)
  let B (u : ℝ) := transfer c ρ s u (0, 1)
  have ha : Solves c ρ (fun u => (A u).1) (fun u => (A u).2) := solves hc _ _ _
  have hb : Solves c ρ (fun u => (B u).1) (fun u => (B u).2) := solves hc _ _ _
  have h₀ : Hill.wedge (A t) (B t) = Hill.wedge (A s) (B s) := area ha hb s t
  have h₁ : Hill.wedge (x t, v t) (B t) = Hill.wedge (x s, v s) (B s) := area h hb s t
  have h₂ : Hill.wedge (A t) (x t, v t) = Hill.wedge (A s) (x s, v s) := area ha h s t
  have he := expand (A t) (B t) (x t, v t)
  rw [h₀, h₁, h₂] at he
  simp [A, B, transfer_self hc, Hill.wedge] at he
  rw [← map_smul, ← map_smul, ← map_add] at he
  simpa using he.symm

/-- Exact composition for arbitrary time order. -/
theorem cocycle (hc : Continuous c) (ρ s t u : ℝ) :
    transfer c ρ t u * transfer c ρ s t = transfer c ρ s u :=
  ContinuousLinearMap.ext fun z => apply_solution hc (solves hc ρ s z) t u

theorem inverse (hc : Continuous c) (ρ s t : ℝ) :
    transfer c ρ t s * transfer c ρ s t = 1 := by
  rw [cocycle hc, transfer_self hc]

/-- Simultaneous rescaling of frequency and time, including time reversal. -/
theorem rescale (hc : Continuous c) (ρ s b t : ℝ) :
    transfer (fun u => c (s + b * u)) (b * ρ) 0 t = transfer c ρ s (s + b * t) := by
  apply ContinuousLinearMap.ext
  intro z
  let p (u : ℝ) := s + b * u
  let Y (u : ℝ) := transfer c ρ s (p u) z
  have hd : Continuous (fun u => c (p u)) :=
    hc.comp (continuous_const.add (continuous_const.mul continuous_id))
  have he : Solves (fun u => c (p u)) (b * ρ) (fun u => (Y u).1) (fun u => (Y u).2) := by
    intro u
    have hp : HasDerivAt p b u := by
      simpa [p] using (((hasDerivAt_id' u).const_mul b).const_add s)
    obtain ⟨h₁, h₂⟩ := solves hc ρ s z (p u)
    constructor
    · refine (h₁.comp u hp).congr_deriv ?_
      unfold Y
      ring
    · refine (h₂.comp u hp).congr_deriv ?_
      unfold Y
      ring
  have h := apply_solution hd he 0 t
  have h0 : Y 0 = z := by simp [Y, p, transfer_self hc]
  change transfer (fun u => c (p u)) (b * ρ) 0 t (Y 0) = Y t at h
  rw [h0] at h
  exact h

/-- Rescale an arbitrary flight to the unit interval. -/
theorem unit_interval (hc : Continuous c) (ρ s t : ℝ) :
    transfer (fun u => c (s + (t - s) * u)) ((t - s) * ρ) 0 1 = transfer c ρ s t := by
  rw [rescale hc, mul_one, add_sub_cancel]

/-- The same physical period advanced from the same mark, in any time unit. -/
theorem change_units (hc : Continuous c) (ρ s b t : ℝ) (hb : b ≠ 0) :
    transfer (fun u => c (s + u / b)) (ρ / b) 0 (b * t) = transfer c ρ s (s + t) := by
  have h := rescale hc ρ s b⁻¹ (b * t)
  rw [inv_mul_cancel_left₀ hb] at h
  simpa only [div_eq_inv_mul] using h

/-! ## Variation of the coefficient and the length of a flight -/

private def field (c : ℝ → ℝ) (ρ u : ℝ) (z : Pair) : Pair :=
  (ρ * z.2, -ρ * c u * z.1)

private theorem field_norm {K : ℝ} (hK : 0 ≤ K) (hr : |ρ| ≤ K)
    (hc : |ρ * c t| ≤ K) (z : Pair) : ‖field c ρ t z‖ ≤ K * ‖z‖ := by
  rw [field, Prod.norm_mk, norm_mul, norm_mul, neg_mul, norm_neg,
    Real.norm_eq_abs ρ, Real.norm_eq_abs (ρ * c t)]
  exact max_le (mul_le_mul hr (norm_snd_le _) (norm_nonneg _) hK)
    (mul_le_mul hc (norm_fst_le _) (norm_nonneg _) hK)

private theorem field_difference {K η : ℝ} (hK : 0 ≤ K) (hη : 0 ≤ η)
    (hρ : |ρ| ≤ K) (hc : |ρ * c t| ≤ K)
    (hr : |ρ - σ| ≤ η) (he : |ρ * c t - σ * d t| ≤ η) (z w : Pair) :
    ‖field c ρ t z - field d σ t w‖ ≤ K * ‖z - w‖ + η * ‖w‖ := by
  have heq : field c ρ t z - field d σ t w =
      field c ρ t (z - w) +
      ((ρ - σ) * w.2, -(ρ * c t - σ * d t) * w.1) := by
    ext <;> simp [field] <;> ring
  rw [heq]
  refine (norm_add_le _ _).trans (add_le_add (field_norm hK hρ hc _) ?_)
  rw [Prod.norm_mk, norm_mul, norm_mul, norm_neg,
    Real.norm_eq_abs (ρ - σ), Real.norm_eq_abs (ρ * c t - σ * d t)]
  exact max_le (mul_le_mul hr (norm_snd_le _) (norm_nonneg _) hη)
    (mul_le_mul he (norm_fst_le _) (norm_nonneg _) hη)

private theorem hasDerivAt_transfer (hc : Continuous c) (ρ s : ℝ) (z : Pair) (t : ℝ) :
    HasDerivAt (fun u => transfer c ρ s u z) (field c ρ t (transfer c ρ s t z)) t :=
  ((solves hc ρ s z t).1).prodMk ((solves hc ρ s z t).2)

theorem norm_unit_le (hc : Continuous c) {K : ℝ} (hK : 0 ≤ K) (hρ : |ρ| ≤ K)
    (hcK : ∀ u ∈ Icc (0 : ℝ) 1, |ρ * c u| ≤ K) (z : Pair) (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖transfer c ρ 0 t z‖ ≤ Real.exp K * ‖z‖ := by
  have hd := hasDerivAt_transfer hc ρ 0 z
  have hg := norm_le_gronwallBound_of_norm_deriv_right_le (K := K) (ε := 0)
    (continuous_iff_continuousAt.mpr (fun u => (hd u).continuousAt)).continuousOn
    (fun u _ => (hd u).hasDerivWithinAt) (le_refl _)
    (fun u hu => by
      rw [add_zero]
      exact field_norm hK hρ (hcK u (Ico_subset_Icc_self hu)) _) t ht
  rw [gronwallBound_ε0, transfer_self hc, sub_zero] at hg
  exact hg.trans (by
    change ‖z‖ * Real.exp (K * t) ≤ _
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
      (mul_le_of_le_one_right hK ht.2)) (norm_nonneg _))

/-- Operator error after both flights have been parametrized by the unit
interval. The two generator entries may change independently. -/
theorem perturbation (hc : Continuous c) (hd : Continuous d)
    {K η : ℝ} (hK : 1 ≤ K) (hη : 0 ≤ η)
    (hρ : |ρ| ≤ K) (hσ : |σ| ≤ K)
    (hcK : ∀ u ∈ Icc (0 : ℝ) 1, |ρ * c u| ≤ K)
    (hdK : ∀ u ∈ Icc (0 : ℝ) 1, |σ * d u| ≤ K)
    (hr : |ρ - σ| ≤ η) (he : ∀ u ∈ Icc (0 : ℝ) 1, |ρ * c u - σ * d u| ≤ η) :
    ‖transfer c ρ 0 1 - transfer d σ 0 1‖ ≤ η * Real.exp K ^ 2 := by
  have hK' : 0 < K := zero_lt_one.trans_le hK
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro z
  let X (u : ℝ) := transfer c ρ 0 u z
  let Y (u : ℝ) := transfer d σ 0 u z
  have hh (u : ℝ) : HasDerivAt (fun t => X t - Y t)
      (field c ρ u (X u) - field d σ u (Y u)) u :=
    (hasDerivAt_transfer hc ρ 0 z u).sub (hasDerivAt_transfer hd σ 0 z u)
  have hg := norm_le_gronwallBound_of_norm_deriv_right_le
    (a := 0) (b := 1) (δ := 0) (K := K) (ε := η * (Real.exp K * ‖z‖))
    (continuous_iff_continuousAt.mpr (fun u => (hh u).continuousAt)).continuousOn
    (fun u _ => (hh u).hasDerivWithinAt)
    (by simp [X, Y, transfer_self hc, transfer_self hd])
    (fun u hu => by
      have hu' := Ico_subset_Icc_self hu
      exact (field_difference hK'.le hη hρ (hcK u hu') hr (he u hu') (X u) (Y u)).trans
        (add_le_add le_rfl (mul_le_mul_of_nonneg_left
          (norm_unit_le hd hK'.le hσ hdK z hu') hη))) 1 (by simp)
  simp only [gronwallBound_of_K_ne_0 hK'.ne', sub_zero, mul_one, zero_mul, zero_add] at hg
  refine hg.trans ?_
  calc
    _ ≤ η * (Real.exp K * ‖z‖) * Real.exp K :=
      mul_le_mul (div_le_self (by positivity) hK) (sub_le_self _ zero_le_one)
        (sub_nonneg.mpr (Real.one_le_exp hK'.le)) (by positivity)
    _ = _ := by ring

/-- Generator entries on a common unit interval. -/
def data (c : ℝ → ℝ) (hc : Continuous c) (ρ : ℝ) :
    ℝ × C(↥(Icc (0 : ℝ) 1), ℝ) :=
  (ρ, ⟨fun u => ρ * c u, continuous_const.mul (hc.comp continuous_subtypeVal)⟩)

theorem norm_entries (hc : Continuous c) (ρ : ℝ) :
    |ρ| ≤ ‖data c hc ρ‖ ∧ ∀ t ∈ Icc (0 : ℝ) 1, |ρ * c t| ≤ ‖data c hc ρ‖ := by
  refine ⟨?_, fun t ht => ?_⟩
  · rw [← Real.norm_eq_abs]
    exact norm_fst_le (data c hc ρ)
  · rw [← Real.norm_eq_abs]
    exact ((data c hc ρ).2.norm_coe_le_norm ⟨t, ht⟩).trans (norm_snd_le _)

theorem continuity_estimate (hc : Continuous c) (hd : Continuous d) (ρ σ : ℝ) :
    ‖transfer c ρ 0 1 - transfer d σ 0 1‖ ≤ ‖data c hc ρ - data d hd σ‖ *
      Real.exp (max 1 (max ‖data c hc ρ‖ ‖data d hd σ‖)) ^ 2 := by
  have h₁ := (le_max_left ‖data c hc ρ‖ ‖data d hd σ‖).trans
    (le_max_right (1 : ℝ) _)
  have h₂ := (le_max_right ‖data c hc ρ‖ ‖data d hd σ‖).trans
    (le_max_right (1 : ℝ) _)
  refine perturbation hc hd (le_max_left _ _) (norm_nonneg _)
    ((norm_entries hc ρ).1.trans h₁) ((norm_entries hd σ).1.trans h₂)
    (fun t ht => ((norm_entries hc ρ).2 t ht).trans h₁)
    (fun t ht => ((norm_entries hd σ).2 t ht).trans h₂) ?_ ?_
  · rw [← Real.norm_eq_abs]
    exact norm_fst_le (data c hc ρ - data d hd σ)
  · intro t ht
    rw [← Real.norm_eq_abs]
    exact ((data c hc ρ - data d hd σ).2.norm_coe_le_norm ⟨t, ht⟩).trans (norm_snd_le _)

variable {A : Type*} [TopologicalSpace A]

theorem continuous_unit {C : A → ℝ → ℝ} {r : A → ℝ}
    (hc : Continuous (Function.uncurry C)) (hr : Continuous r) :
    Continuous (fun a => transfer (C a) (r a) 0 1) := by
  let F := fun a => data (C a) (hc.uncurry_left a) (r a)
  have hf : Continuous F := by
    apply hr.prodMk
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact (hr.comp continuous_fst).mul (hc.comp
      (continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd)))
  refine continuous_iff_continuousAt.mpr fun a => ?_
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  have hcont : Continuous (fun b => ‖F b - F a‖ *
      Real.exp (max 1 (max ‖F b‖ ‖F a‖)) ^ 2) := by fun_prop
  apply squeeze_zero (fun b => dist_nonneg)
    (fun b => (dist_eq_norm _ _).le.trans
      (continuity_estimate (hc.uncurry_left b) (hc.uncurry_left a) _ _))
  simpa only [sub_self, norm_zero, zero_mul] using hcont.tendsto a

/-- Joint continuity only needs continuity of the unscaled coefficient
on parameter-time space. The flights may have either orientation. -/
theorem continuous_transfer {C : A → ℝ → ℝ} {r a b : A → ℝ}
    (hc : Continuous (Function.uncurry C)) (hr : Continuous r)
    (ha : Continuous a) (hb : Continuous b) :
    Continuous (fun y => transfer (C y) (r y) (a y) (b y)) := by
  let D := fun y u => C y (a y + (b y - a y) * u)
  have hd : Continuous (Function.uncurry D) := hc.comp
    (continuous_fst.prodMk ((ha.comp continuous_fst).add
      (((hb.sub ha).comp continuous_fst).mul continuous_snd)))
  refine (continuous_unit hd ((hb.sub ha).mul hr)).congr ?_
  intro y
  exact unit_interval (hc.uncurry_left y) _ _ _

/-! ## Excluding a common decaying vector at a central flight -/

open Products

/-- The marked returns in the chosen orientation. -/
def steps (c : ℝ → ℝ) (ρ : ℝ) (τ : ℕ → ℝ) (j : ℕ) : Op :=
  transfer c ρ (τ j) (τ (j+1))

theorem segment_steps (hc : Continuous c) (ρ : ℝ) (τ : ℕ → ℝ) (i n : ℕ) :
    segment (steps c ρ τ) i n = transfer c ρ (τ i) (τ (i+n)) := by
  induction n with
  | zero => rw [segment_zero, Nat.add_zero, transfer_self hc]
  | succ n ih =>
    rw [segment_succ, ih, steps, cocycle hc]
    rfl

theorem segment_on_solution (hc : Continuous c) (ρ : ℝ) (τ : ℕ → ℝ)
    (s : ℝ) (z : Pair) (n : ℕ) :
    segment (steps c ρ τ) 0 n (transfer c ρ s (τ 0) z) =
      transfer c ρ s (τ n) z := by
  rw [segment_steps hc, Nat.zero_add]
  exact DFunLike.congr_fun (cocycle hc ρ s (τ 0) (τ n)) z

theorem return_decay_iff (hc : Continuous c) (ρ : ℝ) (τ : ℕ → ℝ)
    (s : ℝ) (z : Pair) :
    ReturnDecay (fun t => (transfer c ρ s t z).1) (fun t => (transfer c ρ s t z).2) τ ↔
      ∃ C q : ℝ, 0 ≤ C ∧ 0 ≤ q ∧ q < 1 ∧ ∀ n : ℕ,
        ‖segment (steps c ρ τ) 0 n (transfer c ρ s (τ 0) z)‖ ≤ C * q ^ n := by
  simp only [ReturnDecay, segment_on_solution hc]

variable {L R : ℕ → ℝ}

/-- A left return is taken toward negative physical time and a right return
toward positive time. The middle transfer links the two initial cuts. -/
theorem no_common_decay (hc : Continuous c) (hb : ∃ C, ∀ t, |c t| ≤ C)
    (hρ : 0 < ρ) (hne : ρ ∉ exceptional c)
    (hL : Tendsto L atTop atBot) (hR : Tendsto R atTop atTop)
    (bL : ∃ B, ∀ n, |L (n+1) - L n| ≤ B) (bR : ∃ B, ∀ n, |R (n+1) - R n| ≤ B) :
    ∀ z : Pair,
      (∃ C q : ℝ, 0 ≤ C ∧ 0 ≤ q ∧ q < 1 ∧ ∀ n : ℕ,
        ‖segment (steps c ρ L) 0 n z‖ ≤ C * q ^ n) →
      (∃ C q : ℝ, 0 ≤ C ∧ 0 ≤ q ∧ q < 1 ∧ ∀ n : ℕ,
        ‖segment (steps c ρ R) 0 n (transfer c ρ (L 0) (R 0) z)‖ ≤ C * q ^ n) → z = 0 := by
  intro z hl hr
  by_contra hz
  have dl := (return_decay_iff hc ρ L (L 0) z).mpr (by simpa [transfer_self hc] using hl)
  have dr := (return_decay_iff hc ρ R (L 0) z).mpr hr
  apply hne
  refine mem_exceptional_of_return_decay hρ (solves hc ρ (L 0) z)
    hb hL hR bL bR dl dr ⟨L 0, ?_⟩
  rw [transfer_self hc]
  change z.1 ≠ 0 ∨ z.2 ≠ 0
  by_contra! h
  exact hz (Prod.ext h.1 h.2)

/-- The same physical trajectory in Euclidean phase coordinates. -/
def euclidean (c : ℝ → ℝ) (ρ s t : ℝ) : Directions.Op :=
  Directions.ofPairOp (transfer c ρ s t)

def euclideanSteps (c : ℝ → ℝ) (ρ : ℝ) (τ : ℕ → ℝ) (j : ℕ) : Directions.Op :=
  euclidean c ρ (τ j) (τ (j+1))

theorem euclidean_det (hc : Continuous c) (ρ s t : ℝ) :
    (euclidean c ρ s t).det = 1 := by
  rw [euclidean, Directions.ofPairOp_det, det_transfer hc]

theorem euclidean_cocycle (hc : Continuous c) (ρ s t u : ℝ) :
    euclidean c ρ t u * euclidean c ρ s t = euclidean c ρ s u := by
  simp only [euclidean, ← map_mul, cocycle hc]

theorem segment_euclidean (hc : Continuous c) (ρ : ℝ) (τ : ℕ → ℝ) (i n : ℕ) :
    segment (euclideanSteps c ρ τ) i n = euclidean c ρ (τ i) (τ (i+n)) := by
  induction n with
  | zero => rw [segment_zero, Nat.add_zero, euclidean, transfer_self hc, map_one]
  | succ n ih =>
    rw [segment_succ, ih, euclideanSteps, euclidean_cocycle hc]
    rfl

theorem euclidean_apply (c : ℝ → ℝ) (ρ s t : ℝ) (z : Directions.Plane) :
    Directions.asPair (euclidean c ρ s t z) =
      transfer c ρ s t (Directions.asPair z) := by
  rw [euclidean, Directions.ofPairOp_apply, ContinuousLinearEquiv.apply_symm_apply]

private theorem decay_to_pair (hc : Continuous c) {τ : ℕ → ℝ} {z : Directions.Plane}
    (h : ∃ C q : ℝ, 0 ≤ C ∧ 0 ≤ q ∧ q < 1 ∧ ∀ n : ℕ,
        ‖segment (euclideanSteps c ρ τ) 0 n z‖ ≤ C * q ^ n) :
    ∃ C q : ℝ, 0 ≤ C ∧ 0 ≤ q ∧ q < 1 ∧ ∀ n : ℕ,
        ‖segment (steps c ρ τ) 0 n (Directions.asPair z)‖ ≤ C * q ^ n := by
  obtain ⟨C, q, hC, hq, hq', hb⟩ := h
  refine ⟨C, q, hC, hq, hq', fun n => ?_⟩
  rw [segment_steps hc, ← euclidean_apply]
  exact (Directions.asPair_bound _).trans (by simpa only [segment_euclidean hc] using hb n)

theorem no_common_decay_euclidean (hc : Continuous c) (hb : ∃ C, ∀ t, |c t| ≤ C)
    (hρ : 0 < ρ) (hne : ρ ∉ exceptional c)
    (hL : Tendsto L atTop atBot) (hR : Tendsto R atTop atTop)
    (bL : ∃ B, ∀ n, |L (n+1) - L n| ≤ B) (bR : ∃ B, ∀ n, |R (n+1) - R n| ≤ B) :
    ∀ z : Directions.Plane,
      (∃ C q : ℝ, 0 ≤ C ∧ 0 ≤ q ∧ q < 1 ∧ ∀ n : ℕ,
        ‖segment (euclideanSteps c ρ L) 0 n z‖ ≤ C * q ^ n) →
      (∃ C q : ℝ, 0 ≤ C ∧ 0 ≤ q ∧ q < 1 ∧ ∀ n : ℕ,
        ‖segment (euclideanSteps c ρ R) 0 n (euclidean c ρ (L 0) (R 0) z)‖ ≤ C * q ^ n) →
      z = 0 := by
  intro z hl hr
  apply Directions.asPair.injective
  rw [map_zero]
  have hh := decay_to_pair hc hr
  rw [euclidean_apply] at hh
  exact no_common_decay hc hb hρ hne hL hR bL bR _ (decay_to_pair hc hl) hh

theorem euclidean_trace (hc : Continuous c) (hT : 0 ≤ T) (ρ : ℝ) :
    Elliptic.tr (euclidean c ρ 0 T) = Hill.trace c T ρ := by
  rw [← trace_transfer hc hT]
  exact LinearMap.trace_conj' (transfer c ρ 0 T).toLinearMap Directions.asPair.symm.toLinearEquiv

theorem euclidean_self (hc : Continuous c) (ρ t : ℝ) : euclidean c ρ t t = 1 := by
  rw [euclidean, transfer_self hc, map_one]

theorem euclidean_adjugate (hc : Continuous c) (ρ s t : ℝ) :
    Directions.adjugate (euclidean c ρ s t) = euclidean c ρ t s := by
  have h := Directions.adjugate_mul (euclidean_det hc ρ s t)
  calc
    _ = Directions.adjugate (euclidean c ρ s t) *
        (euclidean c ρ s t * euclidean c ρ t s) := by
          rw [euclidean_cocycle hc, euclidean_self hc, mul_one]
    _ = _ := by rw [← mul_assoc, h, one_mul]

theorem backwards_euclidean (hc : Continuous c) (ρ : ℝ) (τ : ℕ → ℝ) (i n : ℕ) :
    Directions.backwards (euclideanSteps c ρ τ) i n =
      euclidean c ρ (τ (i+n)) (τ i) := by
  rw [Directions.backwards, segment_euclidean hc, euclidean_adjugate hc]

theorem continuous_euclidean {C : A → ℝ → ℝ} {r a b : A → ℝ}
    (hc : Continuous (Function.uncurry C)) (hr : Continuous r)
    (ha : Continuous a) (hb : Continuous b) :
    Continuous (fun y => euclidean (C y) (r y) (a y) (b y)) :=
  Directions.ofPairOp.toLinearMap.continuous_of_finiteDimensional.comp
    (continuous_transfer hc hr ha hb)

/-! ## Geometric approach to a marked period -/

/-- Both durations and frequencies may vary. After conversion to unit
time, the signed frequencies and the coefficients are compared separately. -/
theorem compare_flights (hc : Continuous c) (hd : Continuous d)
    {r w B ε : ℝ} (hB : 1 ≤ B) (hε : 0 ≤ ε)
    (hρ : |(t - s) * ρ| ≤ B) (hσ : |(w - r) * σ| ≤ B)
    (hcB : ∀ u ∈ Icc (0 : ℝ) 1, |c (s + (t - s) * u)| ≤ B)
    (hdB : ∀ u ∈ Icc (0 : ℝ) 1, |d (r + (w - r) * u)| ≤ B)
    (hr : |(t - s) * ρ - (w - r) * σ| ≤ ε)
    (he : ∀ u ∈ Icc (0 : ℝ) 1,
      |c (s + (t - s) * u) - d (r + (w - r) * u)| ≤ ε) :
    ‖euclidean c ρ s t - euclidean d σ r w‖ ≤ 4 * B * Real.exp (B^2)^2 * ε := by
  let α := (t - s) * ρ
  let β := (w - r) * σ
  let X := fun u => c (s + (t - s) * u)
  let Y := fun u => d (r + (w - r) * u)
  have hx : Continuous X := by unfold X; fun_prop
  have hy : Continuous Y := by unfold Y; fun_prop
  have hb : 0 < B := zero_lt_one.trans_le hB
  have hb' : B ≤ B^2 := by rw [sq]; exact le_mul_of_one_le_right hb.le hB
  have hα (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) : |α * X u| ≤ B^2 := by
    rw [abs_mul, sq]
    exact mul_le_mul hρ (hcB u hu) (abs_nonneg _) hb.le
  have hβ (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) : |β * Y u| ≤ B^2 := by
    rw [abs_mul, sq]
    exact mul_le_mul hσ (hdB u hu) (abs_nonneg _) hb.le
  have hδ (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) :
      |α * X u - β * Y u| ≤ 2 * B * ε := by
    calc
      _ = |(α - β) * X u + β * (X u - Y u)| := by congr 1; ring
      _ ≤ |(α - β) * X u| + |β * (X u - Y u)| := abs_add_le _ _
      _ ≤ ε * B + B * ε := by
        rw [abs_mul, abs_mul]
        exact add_le_add (mul_le_mul hr (hcB u hu) (abs_nonneg _) hε)
          (mul_le_mul hσ (he u hu) (abs_nonneg _) hb.le)
      _ = _ := by ring
  have hη : |α - β| ≤ 2 * B * ε :=
    hr.trans (le_mul_of_one_le_left hε (by linarith))
  have h := perturbation hx hy (hB.trans hb') (by positivity : 0 ≤ 2 * B * ε)
    (hρ.trans hb') (hσ.trans hb') hα hβ hη hδ
  rw [euclidean, euclidean, ← map_sub, ← unit_interval hc, ← unit_interval hd]
  exact (Directions.ofPairOp_bound _).trans
    ((mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℝ) ≤ 2)).trans_eq (by ring))

private theorem abs_le_of_error {x y e : ℝ} (h : |x-y| ≤ e) : |x| ≤ |y| + e := by
  calc
    _ = |y + (x - y)| := by rw [add_sub_cancel]
    _ ≤ |y| + |x-y| := abs_add_le _ _
    _ ≤ _ := add_le_add le_rfl h

/-- A sequence of actual returns approaches a marked interval in signed
duration and in the coefficient on a common unit parametrization. Taking
`s = T, t = 0` describes a tail traversed back from the cut. -/
def Approaches (c : ℝ → ℝ) (τ : ℕ → ℝ) (d : ℝ → ℝ) (s t : ℝ) : Prop :=
  ∃ E q : ℝ, 0 ≤ E ∧ 0 ≤ q ∧ q < 1 ∧
    (∀ n : ℕ, |τ (n+1) - τ n - (t-s)| ≤ E * q^n) ∧
    (∀ (n : ℕ) (u : ℝ), u ∈ Icc (0 : ℝ) 1 →
      |c (τ n + (τ (n+1) - τ n) * u) - d (s + (t - s) * u)| ≤ E * q^n)

variable {τ : ℕ → ℝ}

theorem Approaches.gaps (h : Approaches c τ d s t) :
    ∃ B, ∀ n, |τ (n+1) - τ n| ≤ B := by
  obtain ⟨E, q, hE, hq, hq', ht, -⟩ := h
  exact ⟨|t-s| + E, fun n => (abs_le_of_error (ht n)).trans
    (add_le_add le_rfl (mul_le_of_le_one_right hE (pow_le_one₀ hq hq'.le)))⟩

/-- The cumulative timing error from the marked period stays bounded,
uniformly in the number of returns. -/
theorem Approaches.phase (h : Approaches c τ d s t) :
    ∃ B, ∀ n, |τ n - (τ 0 + (t - s) * n)| ≤ B := by
  obtain ⟨E, q, hE, hq, hq', ht, -⟩ := h
  let B := E / (1-q)
  have hB : 0 ≤ B := div_nonneg hE (sub_nonneg.mpr hq'.le)
  have hb : B * (1-q) = E := div_mul_cancel₀ E (sub_pos.mpr hq').ne'
  have hh (n : ℕ) : |τ n - (τ 0 + (t-s) * n)| + B * q^n ≤ B := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ, pow_succ]
      have he : τ (n+1) - (τ 0 + (t-s) * ((n:ℝ)+1)) =
          (τ n - (τ 0 + (t-s) * n)) + (τ (n+1) - τ n - (t-s)) := by ring
      rw [he]
      refine (add_le_add (abs_add_le _ _) le_rfl).trans ?_
      have he' := ht n
      rw [← hb] at he'
      linarith
  exact ⟨B, fun n => (le_add_of_nonneg_right (mul_nonneg hB (pow_nonneg hq n))).trans (hh n)⟩

theorem Approaches.atTop (h : Approaches c τ d s t) (hst : s < t) :
    Tendsto τ Filter.atTop Filter.atTop := by
  obtain ⟨B, hb⟩ := h.phase
  refine tendsto_atTop_mono (fun n => ?_)
    (tendsto_atTop_add_const_left _ (τ 0 - B)
      (tendsto_natCast_atTop_atTop.const_mul_atTop (sub_pos.mpr hst)))
  linarith [(abs_le.mp (hb n)).1]

theorem Approaches.atBot (h : Approaches c τ d s t) (hst : t < s) :
    Tendsto τ Filter.atTop Filter.atBot := by
  obtain ⟨B, hb⟩ := h.phase
  refine tendsto_atBot_mono (fun n => ?_)
    (tendsto_atBot_add_const_left _ (τ 0 + B)
      (tendsto_natCast_atTop_atTop.const_mul_atTop_of_neg (sub_neg.mpr hst)))
  linarith [(abs_le.mp (hb n)).2]

/-- Geometric approach of physical flights gives geometric approach in
operator norm without any restriction on the sign of the durations. -/
theorem Approaches.geometric_steps (h : Approaches c τ d s t)
    (hc : Continuous c) (hd : Continuous d) (hb : ∃ K, ∀ x, |c x| ≤ K) (ρ : ℝ) :
    ∃ C q : ℝ, 0 ≤ C ∧ 0 ≤ q ∧ q < 1 ∧ ∀ n : ℕ,
      ‖euclideanSteps c ρ τ n - euclidean d ρ s t‖ ≤ C * q^n := by
  obtain ⟨K, hK⟩ := hb
  obtain ⟨E, q, hE, hq, hq', ht, hd'⟩ := h
  let B := max 1 (max (K + E) ((|t-s| + E) * |ρ|))
  let F := max 1 |ρ| * E
  have hB : 1 ≤ B := le_max_left _ _
  have hB' : 0 < B := zero_lt_one.trans_le hB
  have hK' : K + E ≤ B := (le_max_left _ _).trans (le_max_right _ _)
  have hT : (|t-s| + E) * |ρ| ≤ B := (le_max_right _ _).trans (le_max_right _ _)
  have hF : E ≤ F := le_mul_of_one_le_left hE (le_max_left _ _)
  have hF' : 0 ≤ F := hE.trans hF
  refine ⟨4 * B * Real.exp (B^2)^2 * F, q, by positivity, hq, hq', fun n => ?_⟩
  have hqE : E * q^n ≤ E := mul_le_of_le_one_right hE (pow_le_one₀ hq hq'.le)
  rw [euclideanSteps, mul_assoc _ F]
  refine compare_flights hc hd hB (mul_nonneg hF' (pow_nonneg hq _)) ?_ ?_ ?_ ?_ ?_ ?_
  · rw [abs_mul]
    exact (mul_le_mul_of_nonneg_right (abs_le_of_error ((ht n).trans hqE))
      (abs_nonneg _)).trans hT
  · rw [abs_mul]
    exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hE) (abs_nonneg _)).trans hT
  · exact fun _ _ => (hK _).trans ((le_add_of_nonneg_right hE).trans hK')
  · intro u hu
    have hx := (hd' n u hu).trans hqE
    rw [abs_sub_comm] at hx
    exact (abs_le_of_error hx).trans ((add_le_add (hK _) le_rfl).trans hK')
  · rw [← sub_mul, abs_mul, mul_comm _ |ρ|, show F = max 1 |ρ| * E from rfl, mul_assoc (max 1 |ρ|)]
    exact mul_le_mul (le_max_right _ _) (ht n) (abs_nonneg _)
      (zero_le_one.trans (le_max_left _ _))
  · exact fun u hu => (hd' n u hu).trans (mul_le_mul_of_nonneg_right hF (pow_nonneg hq _))

/-- Equality on one closed marked period suffices. No equality between
extensions of the two coefficients outside that interval is needed. -/
theorem euclidean_same_period (hc : Continuous c) (hd : Continuous d)
    {S : ℝ} (hρ : T * ρ = S * σ)
    (he : ∀ u ∈ Icc (0 : ℝ) 1, c (T * u) = d (S * u)) :
    euclidean c ρ 0 T = euclidean d σ 0 S := by
  let X := fun u => c (T * u)
  let Y := fun u => d (S * u)
  have hx : Continuous X := hc.comp (continuous_const.mul continuous_id)
  have hy : Continuous Y := hd.comp (continuous_const.mul continuous_id)
  have h : data X hx (T * ρ) = data Y hy (S * σ) := by
    apply Prod.ext hρ
    apply ContinuousMap.ext
    intro u
    exact congrArg₂ (· * ·) hρ (he u u.property)
  have hh := continuity_estimate hx hy (T * ρ) (S * σ)
  rw [h, sub_self, norm_zero, zero_mul] at hh
  have heq := sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hh (norm_nonneg _)))
  unfold euclidean
  rw [← unit_interval hc, ← unit_interval hd]
  simpa only [sub_zero, zero_add, X, Y] using congrArg Directions.ofPairOp heq

end Kirchhoff.Cascade.PassiveTransfer
