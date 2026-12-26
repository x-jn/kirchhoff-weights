module

public import Weights.ClusterTransfer
public import Mathlib.Topology.MetricSpace.ProperSpace
public import Mathlib.Topology.ContinuousMap.Compact

@[expose] public section

/-!
# Narrow spectral intervals

For fixed `C ≥ 1`, the threshold `r ≥ 14 C` for the frequency scale absorbs
the transfer growth and constants from both initial and path bounds.
The estimate uses a total kernel cost of at most one.
-/

noncomputable section

namespace Kirchhoff.Weights.Cluster

open Set Real Finset

/-- A centre can be any point in the original interval of radius
`exp (-r²)`. The extra factor two accounts for recentering and for
twice the rescaled damping. -/
def radius (r : ℝ) : ℝ := 2 * exp (-(r^2))

def tolerance (r : ℝ) : ℝ := exp (-(r^2)/2)

def interval (σ : Param) (r : ℝ) : Set Param := Metric.closedBall σ (radius r)

theorem radius_pos (r : ℝ) : 0 < radius r := mul_pos zero_lt_two (exp_pos _)

theorem tolerance_pos (r : ℝ) : 0 < tolerance r := exp_pos _

theorem radius_le_two (r : ℝ) : radius r ≤ 2 :=
  mul_le_of_le_one_right zero_le_two (exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg r)))

variable {C r A J : ℝ} {σ ω : Param}

theorem mem_interval_iff : ω ∈ interval σ r ↔ ‖ω-σ‖ ≤ radius r := by
  rw [interval, Metric.mem_closedBall, dist_eq_norm]

theorem centre_mem_interval (σ : Param) (r : ℝ) : σ ∈ interval σ r := by
  rw [mem_interval_iff, sub_self, norm_zero]
  exact (radius_pos _).le

theorem norm_le_of_mem_interval (hω : ω ∈ interval σ r) (hσ : ‖σ‖ + 2 ≤ C * r) :
    ‖ω‖ ≤ C * r := by
  have hh := (mem_interval_iff.mp hω).trans (radius_le_two _)
  linarith [norm_le_norm_sub_add ω σ]

theorem absorb_growth (hC : 1 ≤ C) (hr : 14*C ≤ r) (hA : A ≤ 1) :
    radius r * C^2 * exp (5 * (C*r*A)) ≤ tolerance r := by
  have hc : 0 ≤ C := by linarith
  have hr' : 2 ≤ r := by linarith
  have hr0 : 0 ≤ r := by linarith
  have hC' : C ≤ exp C := by linarith [add_one_le_exp C]
  have h2 : (2:ℝ) ≤ exp 1 := by linarith [add_one_le_exp 1]
  have hm : 5 * (C*r*A) ≤ 5 * (C*r) := by
    linarith [mul_le_mul_of_nonneg_left (show A ≤ 1 from hA) (mul_nonneg hc hr0)]
  have hs := mul_le_mul_of_nonneg_right hr hr0
  have ht := mul_le_mul_of_nonneg_left hr' hc
  calc
    _ ≤ (exp 1 * exp (-(r^2))) * (exp C * exp C) * exp (5 * (C*r*A)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul
        (mul_le_mul_of_nonneg_right h2 (exp_pos _).le)
        (by rw [sq]; exact mul_le_mul hC' hC' hc (exp_pos _).le)
        (sq_nonneg _) (by positivity)) (exp_pos _).le
    _ ≤ _ := by
      unfold tolerance
      rw [← exp_add 1, ← exp_add C, ← exp_add, ← exp_add, exp_le_exp]
      linarith

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {K L : Kernel E} {z w : E} {n : ℕ} {a d : ℕ → ℝ}

/-- Equation hsmall at every point of the closed interval. -/
theorem hsmall (hK : Regular K) (ha : Controls n K a)
    (hA : cost n a ≤ 1) (hC : 1 ≤ C) (hr : 14*C ≤ r)
    (hσ : ‖σ‖ + 2 ≤ C * r) (hz : ‖z‖ ≤ C) (hω : ω ∈ interval σ r) :
    ‖deviation hK ω σ z n‖ ≤ tolerance r := by
  have hω' := norm_le_of_mem_interval hω hσ
  have hσ' : ‖σ‖ ≤ C * r := by linarith
  have hc := (norm_nonneg _).trans hz
  have htr := mul_nonneg ((norm_nonneg σ).trans hσ') ha.cost_nonneg
  refine (deviation_bound hK ha hω' hσ' (mem_interval_iff.mp hω) hz).trans ?_
  refine le_trans ?_ (absorb_growth hC hr hA)
  have h1 : radius r * cost n a * C ≤ radius r * C^2 := by
    rw [sq, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hA.trans hC) (radius_pos _).le) hc
  apply mul_le_mul h1 _ (sq_nonneg _) (mul_nonneg (radius_pos _).le (sq_nonneg C))
  rw [sq, ← exp_add, exp_le_exp]
  linarith

/-- Equation hdiff. The factor `J` bounds the accumulated discrepancy
of the two paths before this node, before multiplication by `C`. -/
theorem hdiff_cost (hK : Regular K) (hL : Regular L)
    (ha : Controls n K a) (ha' : Controls n L a) (hd : Controls n (K-L) d)
    (hA : cost n a ≤ 1) (hC : 1 ≤ C) (hr : 14*C ≤ r)
    (hσ : ‖σ‖ + 2 ≤ C * r) (hw : ‖w‖ ≤ C) (hJ : 0 ≤ J)
    (hD : cost n d ≤ C * J) (hω : ω ∈ interval σ r) :
    ‖deviation hK ω σ z n - deviation hL ω σ w n‖ ≤
      tolerance r * (‖z-w‖ + J) := by
  have hω' := norm_le_of_mem_interval hω hσ
  have hσ' : ‖σ‖ ≤ C * r := by linarith
  have hc := (norm_nonneg _).trans hw
  refine (deviation_sub_bound hK hL ha ha' hd hω' hσ'
    (mem_interval_iff.mp hω) hw le_rfl).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (absorb_growth hC hr hA)
    (add_nonneg (norm_nonneg _) hJ))
  have hq : cost n a ≤ C^2 := hA.trans (one_le_pow₀ hC)
  have haux : cost n a * ‖z-w‖ + C * cost n d ≤ C^2 * (‖z-w‖ + J) := by
    rw [mul_add, sq, mul_assoc C C J]
    exact add_le_add (mul_le_mul_of_nonneg_right (by simpa only [sq] using hq) (norm_nonneg _))
      (mul_le_mul_of_nonneg_left hD hc)
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left haux (radius_pos _).le)
    (exp_pos (5 * (C*r*cost n a))).le).trans (le_of_eq (by ring))

theorem hdiff (hK : Regular K) (hL : Regular L)
    (ha : Controls n K a) (ha' : Controls n L a)
    (ρ Δ : ℕ → ℝ) (hd : Controls n (K-L) (fun i => C * ρ i * Δ i))
    (hρ : ∀ i < n, 0 ≤ ρ i) (hΔ : ∀ i < n, 0 ≤ Δ i)
    (hA : cost n a ≤ 1) (hC : 1 ≤ C) (hr : 14*C ≤ r)
    (hσ : ‖σ‖ + 2 ≤ C * r) (hw : ‖w‖ ≤ C) (hω : ω ∈ interval σ r) :
    ‖deviation hK ω σ z n - deviation hL ω σ w n‖ ≤
      tolerance r * (‖z-w‖ + ∑ i ∈ range n, ρ i * Δ i) := by
  refine hdiff_cost hK hL ha ha' hd hA hC hr hσ hw ?_ ?_ hω
  · exact sum_nonneg fun i hi =>
      mul_nonneg (hρ i (mem_range.mp hi)) (hΔ i (mem_range.mp hi))
  · simp only [cost, mul_sum, mul_assoc, le_refl]


/-- A sample includes frequencies with zero mass in the given vector's
spectral measure. -/
abbrev Band (σ : Param) (r : ℝ) := ↥(Metric.closedBall σ (radius r))

variable {K' : Kernel E} {p : ℕ → ℝ}

/-- The full cluster deviation as a continuous function, in the supremum norm. -/
def deviations (hK : Regular K) (σ : Param) (r : ℝ) (z : E) (n : ℕ) : C(Band σ r, E) :=
  ⟨fun ω => deviation hK ω σ z n, (continuous_deviation hK σ z n).comp continuous_subtypeVal⟩

theorem hsmall_sup (hK : Regular K) (ha : Controls n K p)
    (hA : cost n p ≤ 1) (hC : 1 ≤ C) (hr : 14*C ≤ r)
    (hσ : ‖σ‖ + 2 ≤ C * r) (hz : ‖z‖ ≤ C) :
    ‖deviations hK σ r z n‖ ≤ tolerance r :=
  (ContinuousMap.norm_le _ (tolerance_pos _).le).mpr
    fun ω => hsmall hK ha hA hC hr hσ hz ω.property

theorem hdiff_sup (hK : Regular K) (hL : Regular K')
    (ha : Controls n K p) (ha' : Controls n K' p)
    (ρ Δ : ℕ → ℝ) (hd : Controls n (K-K') (fun i => C * ρ i * Δ i))
    (hρ : ∀ i < n, 0 ≤ ρ i) (hΔ : ∀ i < n, 0 ≤ Δ i)
    (hA : cost n p ≤ 1) (hC : 1 ≤ C) (hr : 14*C ≤ r)
    (hσ : ‖σ‖ + 2 ≤ C * r) (hw : ‖w‖ ≤ C) :
    ‖deviations hK σ r z n - deviations hL σ r w n‖ ≤
      tolerance r * (‖z-w‖ + ∑ i ∈ range n, ρ i * Δ i) := by
  have hsum : 0 ≤ ∑ i ∈ range n, ρ i * Δ i :=
    sum_nonneg fun i hi => mul_nonneg (hρ i (mem_range.mp hi)) (hΔ i (mem_range.mp hi))
  refine (ContinuousMap.norm_le _
    (mul_nonneg (tolerance_pos _).le (add_nonneg (norm_nonneg _) hsum))).mpr ?_
  intro ω
  exact hdiff hK hL ha ha' ρ Δ hd hρ hΔ hA hC hr hσ hw ω.property


end Kirchhoff.Weights.Cluster
