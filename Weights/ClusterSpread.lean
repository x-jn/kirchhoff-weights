module

public import Weights.ClusterSignal
public import Weights.ClusterPackets
public import Weights.ClusterFlux

@[expose] public section

/-!
# Active and passive packet errors inside a flight

The full operator estimate is used only at the marked point and
almost everywhere on the actual spectrum. Points off the damping
graph need no positivity. The diameter controls the new forcing,
while the discrepancy already present is propagated linearly.
-/

noncomputable section

namespace Kirchhoff.Weights.Cluster

open Set MeasureTheory Finset
open Damping.Arcs (Control factor factor_nonneg amp residual)

variable {ι : Type*} [Fintype ι] {σ : ι → Param} {r : ι → ℝ}
  {ν : ∀ j, Measure (Band (σ j) (r j))} [∀ j, IsProbabilityMeasure (ν j)]
  {β H T b t : ℝ} {p : Packets σ r} {Z : ℝ → Packets σ r}

/-- Amplification of the initial correction and of the frequency error. -/
def spreadCost (H T b a κ : ℝ) :=
  factor H T * (κ + (b*H + b) * (factor H T * a) * T)

def peak (H T a κ : ℝ) := factor H T * (a + κ)

def fluxCost (H T b R a κ : ℝ) :=
  2*b*(peak H T a κ)^2 + 4*R*peak H T a κ*spreadCost H T b a κ

theorem OnArc.peak (h : OnArc ν β p Z (Icc 0 T))
    (hc : Control H T (rigidity ν β Z)) {j : ι} {q : Band (σ j) (r j)}
    (hp : 0 ≤ (p j q).2) (ht : t ∈ Icc 0 T) :
    ‖Z t j q‖ ≤ peak H T ‖central (Z 0) j‖ ‖oscillation (Z 0) j‖ := by
  refine (h.amplitude hc hp ht).trans (mul_le_mul_of_nonneg_left ?_ (factor_nonneg hc.pos.le T))
  have hh : Z 0 j q = central (Z 0) j + oscillation (Z 0) j q := by
    rw [← assemble_apply,assemble_central]
  rw [hh]
  exact (norm_add_le _ _).trans (add_le_add le_rfl ((oscillation (Z 0) j).norm_coe_le_norm q))

theorem OnArc.spread (h : OnArc ν β p Z (Icc 0 T))
    (hc : Control H T (rigidity ν β Z)) {j : ι} {q : Band (σ j) (r j)}
    (hp : 0 ≤ (p j q).2) (hσ : 0 ≤ (central p j).2)
    (hb : ‖p j q - central p j‖ ≤ b) (ht : t ∈ Icc 0 T) :
    ‖Z t j q - central (Z t) j‖ ≤
      spreadCost H T b ‖central (Z 0) j‖ ‖oscillation (Z 0) j‖ := by
  have hF := factor_nonneg hc.pos.le T
  have hv := hc.integrated hc (div_nonneg hp zero_le_two) (div_nonneg hσ zero_le_two)
    (h.damped j q) (h.damped j (centre σ r j)) (P₀ := ‖central (Z 0) j‖) le_rfl
    (G := fun _ => 0) rfl (fun _ _ _ _ _ => le_rfl)
    (fun u _ => by simpa using (hasDerivWithinAt_const u (Icc 0 T) (0:ℝ))) ht
  rw [mul_zero,add_zero] at hv
  refine hv.trans (mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) hF)
  · exact (oscillation (Z 0) j).norm_coe_le_norm q
  have hf : |(p j q).1 - (central p j).1| ≤ b := by
    rw [← Real.norm_eq_abs]
    exact (norm_fst_le (p j q - central p j)).trans hb
  have hd : |(p j q).2 - (central p j).2| ≤ b := by
    rw [← Real.norm_eq_abs]
    exact (norm_snd_le (p j q - central p j)).trans hb
  have he : 2 * |(p j q).2 / 2 - (central p j).2 / 2| ≤ b := by
    rw [← sub_div,abs_div,abs_of_pos (show (0:ℝ) < 2 by norm_num)]
    linarith
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right
      (add_le_add (mul_le_mul_of_nonneg_right hf hc.pos.le) he)
      (mul_nonneg hF (norm_nonneg _))) hc.time

theorem scalar_flux_error {a A P Q : ℝ} {x y : Pair}
    (ha : |a-A| ≤ b) (hx : ‖x‖ ≤ P) (hy : ‖y‖ ≤ P) (hd : ‖x-y‖ ≤ Q) :
    |2*x.1*(a*x.2) - 2*y.1*(A*y.2)| ≤ 2*b*P^2 + 4 * |A| * P * Q := by
  have hb := (abs_nonneg _).trans ha
  have hp := (norm_nonneg _).trans hx
  have hq := (norm_nonneg _).trans hd
  have hx1 : |x.1| ≤ P := (Damping.Arcs.le_amp_fst _ _).trans hx
  have hx2 : |x.2| ≤ P := (Damping.Arcs.le_amp_snd _ _).trans hx
  have hy1 : |y.1| ≤ P := (Damping.Arcs.le_amp_fst _ _).trans hy
  have hd1 : |x.1 - y.1| ≤ Q := (Damping.Arcs.le_amp_fst _ _).trans hd
  have hd2 : |x.2 - y.2| ≤ Q := (Damping.Arcs.le_amp_snd _ _).trans hd
  have hm : |(x.1-y.1)*x.2 + y.1*(x.2-y.2)| ≤ Q*P + P*Q := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul]
    exact add_le_add (mul_le_mul hd1 hx2 (abs_nonneg _) hq) (mul_le_mul hy1 hd2 (abs_nonneg _) hp)
  rw [show 2*x.1*(a*x.2) - 2*y.1*(A*y.2) =
    2*(a-A)*(x.1*x.2) + 2*A*((x.1-y.1)*x.2 + y.1*(x.2-y.2)) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul (2:ℝ), abs_mul x.1, abs_mul (2*A), abs_mul (2:ℝ),abs_of_pos zero_lt_two]
  exact (add_le_add
    (mul_le_mul (mul_le_mul_of_nonneg_left ha zero_le_two)
      (mul_le_mul hx1 hx2 (abs_nonneg _) hp) (by positivity) (by positivity))
    (mul_le_mul_of_nonneg_left hm (show 0 ≤ 2*|A| by positivity))).trans_eq (by ring)

theorem OnArc.flux_error (h : OnArc ν β p Z (Icc 0 T))
    (hc : Control H T (rigidity ν β Z)) {j : ι}
    (hp : ∀ᵐ q ∂ν j, 0 ≤ (p j q).2) (hσ : 0 ≤ (central p j).2)
    (hb : ∀ᵐ q ∂ν j, ‖p j q - central p j‖ ≤ b) (ht : t ∈ Icc 0 T) :
    |fluxAt ν p (Z t) j -
      2 * (central (Z t) j).1 * ((central p j).1 * (central (Z t) j).2)| ≤
      fluxCost H T b |(central p j).1| ‖central (Z 0) j‖ ‖oscillation (Z 0) j‖ := by
  let a := 2 * (central (Z t) j).1 * ((central p j).1 * (central (Z t) j).2)
  have ha : average (ν j) (ContinuousMap.const _ a) = a := by
    rw [average_apply]
    simp
  change |fluxAt ν p (Z t) j - a| ≤ _
  rw [fluxAt,slope,← ha,← map_sub]
  apply average_ae_bound
  filter_upwards [hp,hb] with q hq hq'
  have h1 : |(p j q).1 - (central p j).1| ≤ b := by
    rw [← Real.norm_eq_abs]
    exact (norm_fst_le (p j q - central p j)).trans hq'
  have hh := scalar_flux_error h1 (h.peak hc hq ht)
    (h.peak hc (q := centre σ r j) hσ ht) (h.spread hc hq hσ hq' ht)
  change |(p j q).1 * (Z t j q).2 * (Z t j q).1 +
    (Z t j q).1 * ((p j q).1 * (Z t j q).2) - a| ≤ _
  rw [show (p j q).1 * (Z t j q).2 * (Z t j q).1 +
    (Z t j q).1 * ((p j q).1 * (Z t j q).2) =
    2 * (Z t j q).1 * ((p j q).1 * (Z t j q).2) by ring]
  exact hh

end Kirchhoff.Weights.Cluster
