module

public import Weights.ClusterOscillator
public import Weights.ClusterNarrow
public import Damping.ClustersSelection

@[expose] public section

/-!
# Full spectral windows at the manuscript radius

The interval of radius exp(-r²) simultaneously controls the frequency
and the damping. The larger multiplicative constant is absorbed in the
Gaussian estimate. The construction can therefore also use the full
frequency interval of the revised argument.
-/

noncomputable section

namespace Kirchhoff.Weights.Cluster

open Set Real

theorem full_window {γ : ℝ → ℝ} {β θ c x r : ℝ}
    (hγ : ∀ x ≥ 1, 0 ≤ γ x) (hm : MonotoneOn γ (Ici 1)) (hθ : θ ≤ 1)
    (hr : MonotoneOn (fun x : ℝ => x ^ θ / (1 + γ x)) (Ici 1))
    (hβ : β ≤ 1) (hc : 2 ≤ c) (hx : |x-c| ≤ exp (-(r^2))) :
    ‖spectralParam β γ x - spectralParam β γ c‖ ≤ radius r * (1+γ 1) := by
  have h1 : 1 ≤ 1+γ 1 := le_add_of_nonneg_right (hγ 1 le_rfl)
  have hx1 : 1 ≤ x := by
    have h := hx.trans (exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg r)))
    linarith [(abs_le.mp h).1]
  have hh := Damping.Clusters.damping_lipschitz hγ hm hθ hr hx1 (show 1 ≤ c by linarith)
  have hf := mul_le_mul_of_nonneg_left hx (zero_le_one.trans h1)
  have hg := hx.trans (le_mul_of_one_le_left (exp_pos _).le h1)
  exact (spectral_close hβ hg (by rw [sub_self,abs_zero]; exact (abs_nonneg _).trans hg)
    (hh.trans hf)).trans_eq (by unfold radius; ring)

variable {C D r A J : ℝ} {σ ω : Param}

theorem expanded_radius_le (hr : 1 ≤ r) (hD : D ≤ r) :
    radius r * D ≤ 2 := by
  have hd : D ≤ exp r := by linarith [add_one_le_exp r]
  rw [radius, mul_assoc]
  refine (mul_le_of_le_one_right zero_le_two ?_)
  refine (mul_le_mul_of_nonneg_left hd (exp_pos _).le).trans ?_
  rw [← exp_add,exp_le_one_iff]
  linarith [show r ≤ r^2 by rw [sq]; exact le_mul_of_one_le_right (zero_le_one.trans hr) hr]

theorem absorb_expanded (hC : 1 ≤ C) (hr : 28*C ≤ r) (hD : D ≤ r) (hA : A ≤ 1) :
    radius r * D * C^2 * exp (5 * (C*r*A)) ≤ tolerance r := by
  have hc := zero_le_one.trans hC
  have hr0 : 0 ≤ r := by linarith
  have hd : D ≤ exp r := by linarith [add_one_le_exp r]
  have he : D * exp (5*(C*r*A)) ≤ exp (5*(2*C*r*1)) := by
    refine (mul_le_mul_of_nonneg_right hd (exp_pos _).le).trans ?_
    rw [← exp_add,exp_le_exp]
    linarith [mul_le_mul_of_nonneg_left hA (mul_nonneg hc hr0),
      mul_le_mul_of_nonneg_right hC hr0]
  have hrad := (radius_pos r).le
  refine le_trans ?_ (absorb_growth (C := 2*C) (A := 1) (by linarith) (by linarith) le_rfl)
  rw [show radius r * D * C^2 * exp (5*(C*r*A)) =
    radius r * C^2 * (D*exp (5*(C*r*A))) by ring]
  exact (mul_le_mul_of_nonneg_left he (by positivity)).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (by linarith [sq_nonneg C]) hrad) (exp_pos _).le)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {K L : Kernel E} {z w : E} {n : ℕ} {a d : ℕ → ℝ}

theorem hdiff_expanded (hK : Regular K) (hL : Regular L)
    (ha : Controls n K a) (ha' : Controls n L a) (hd : Controls n (K-L) d)
    (hA : cost n a ≤ 1) (hC : 1 ≤ C) (hr : 28*C ≤ r) (hm : D ≤ r)
    (hσ : ‖σ‖ + 2 ≤ C * r) (hw : ‖w‖ ≤ C) (hJ : 0 ≤ J)
    (hD : cost n d ≤ C * J) (hω : ‖ω-σ‖ ≤ radius r * D) :
    ‖deviation hK ω σ z n - deviation hL ω σ w n‖ ≤
      tolerance r * (‖z-w‖ + J) := by
  have hh := hω.trans (expanded_radius_le (show 1 ≤ r by linarith) hm)
  have hω' : ‖ω‖ ≤ C*r := by linarith [norm_le_norm_sub_add ω σ]
  have hσ' : ‖σ‖ ≤ C * r := by linarith
  have hc := (norm_nonneg _).trans hw
  refine (deviation_sub_bound hK hL ha ha' hd hω' hσ'
    hω hw le_rfl).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (absorb_expanded hC hr hm hA)
    (add_nonneg (norm_nonneg _) hJ))
  have hq : cost n a ≤ C^2 := hA.trans (one_le_pow₀ hC)
  have haux : cost n a * ‖z-w‖ + C * cost n d ≤ C^2 * (‖z-w‖ + J) := by
    rw [mul_add, sq, mul_assoc C C J]
    exact add_le_add (mul_le_mul_of_nonneg_right (by simpa only [sq] using hq) (norm_nonneg _))
      (mul_le_mul_of_nonneg_left hD hc)
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left haux ((norm_nonneg _).trans hω))
    (exp_pos (5 * (C*r*cost n a))).le).trans (le_of_eq (by ring))

theorem hsmall_expanded (hK : Regular K) (ha : Controls n K a)
    (hA : cost n a ≤ 1) (hC : 1 ≤ C) (hr : 28*C ≤ r) (hm : D ≤ r)
    (hσ : ‖σ‖ + 2 ≤ C * r) (hz : ‖z‖ ≤ C) (hω : ‖ω-σ‖ ≤ radius r * D) :
    ‖deviation hK ω σ z n‖ ≤ tolerance r := by
  have hh := hω.trans (expanded_radius_le (show 1 ≤ r by linarith) hm)
  have hω' : ‖ω‖ ≤ C*r := by linarith [norm_le_norm_sub_add ω σ]
  have hσ' : ‖σ‖ ≤ C*r := by linarith
  have hc := (norm_nonneg _).trans hz
  have hd := (norm_nonneg _).trans hω
  have htr := mul_nonneg ((norm_nonneg σ).trans hσ') ha.cost_nonneg
  refine (deviation_bound hK ha hω' hσ' hω hz).trans ?_
  refine le_trans ?_ (absorb_expanded hC hr hm hA)
  have h1 : radius r * D * cost n a * C ≤ radius r * D * C^2 := by
    rw [sq, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hA.trans hC) hd) hc
  apply mul_le_mul h1 _ (sq_nonneg _) (mul_nonneg hd (sq_nonneg C))
  rw [sq, ← exp_add, exp_le_exp]
  linarith

end Kirchhoff.Weights.Cluster
