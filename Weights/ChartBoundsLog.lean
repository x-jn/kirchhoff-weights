module

public import Weights.ChartRadialDefs
public import Mathlib.Analysis.Calculus.ContDiff.RCLike

@[expose] public section

/-!
# A uniform local bi-Lipschitz estimate for the logarithm in each fibre

The same closed ball is used for the base point and the two targets.
The inverse estimate follows from local Lipschitz continuity of the
exponential at the zero covector.
-/

noncomputable section

open Set Metric Filter
open scoped ContDiff Topology

namespace Kirchhoff.Weights.Domains.Chart.Radial

variable {d : ℕ} {G : Space d → Space d →L[ℝ] Space d} {V : Set (Space d)}
  {a : Space d} (R : Radial G V a)

theorem base_mem_nhds {z : Space d × Space d} (hz : z ∈ R.D) : V ∈ 𝓝 z.1 := by
  have he : ∀ᶠ x in 𝓝 z.1, (x,z.2) ∈ R.D :=
    (continuousAt_id.prodMk continuousAt_const).preimage_mem_nhds (R.open_D.mem_nhds hz)
  exact he.mono fun _ hx => (R.sub_D hx).1

theorem log_bounds :
    ∃ ε K L : ℝ, 0 < ε ∧ 1 ≤ K ∧ 1 ≤ L ∧
      (closedBall a ε ×ˢ closedBall a ε ⊆ R.D) ∧
      ∀ x ∈ closedBall a ε, ∀ y ∈ closedBall a ε, ∀ z ∈ closedBall a ε,
        ‖y-z‖ ≤ K * ‖R.log (x,y) - R.log (x,z)‖ ∧
        ‖R.log (x,y) - R.log (x,z)‖ ≤ L * ‖y-z‖ := by
  have hD := R.open_D.mem_nhds R.mem_D
  have hl : ContDiffAt ℝ 1 R.log (a,a) := (R.smooth_log.contDiffAt hD).of_le (by decide)
  have he : ContDiffAt ℝ 1 R.exp (a,0) :=
    (R.smooth_exp.contDiffAt (R.open_T.mem_nhds R.mem_T)).of_le (by decide)
  obtain ⟨L,U,hU,hL⟩ := hl.exists_lipschitzOnWith
  obtain ⟨K,W,hW,hK⟩ := he.exists_lipschitzOnWith
  have hc : ContinuousAt (fun p : Space d × Space d => (p.1,R.log p)) (a,a) :=
    continuousAt_fst.prodMk hl.continuousAt
  have ht : {p : Space d × Space d | (p.1,R.log p) ∈ W} ∈ 𝓝 (a,a) := by
    apply hc.preimage_mem_nhds
    simpa only [R.log_diag a R.mem_D] using hW
  obtain ⟨ε,hε,hball⟩ := nhds_basis_closedBall.mem_iff.mp
    (inter_mem hD (inter_mem hU ht))
  have hb {x y : Space d} (hx : x ∈ closedBall a ε) (hy : y ∈ closedBall a ε) :
      (x,y) ∈ R.D ∧ (x,y) ∈ U ∧ (x,R.log (x,y)) ∈ W := by
    apply hball
    rw [mem_closedBall,Prod.dist_eq]
    exact max_le hx hy
  refine ⟨ε,max 1 (K:ℝ),max 1 (L:ℝ),hε,le_max_left ..,le_max_left ..,
    fun _ h => (hb h.1 h.2).1,?_⟩
  intro x hx y hy z hz
  obtain ⟨hdy,huy,hwy⟩ := hb hx hy
  obtain ⟨hdz,huz,hwz⟩ := hb hx hz
  have h₁ := hK.dist_le_mul _ hwy _ hwz
  have h₂ := hL.dist_le_mul _ huy _ huz
  rw [R.exp_log _ hdy,R.exp_log _ hdz,Prod.dist_eq,dist_self,max_eq_right dist_nonneg,
    dist_eq_norm,dist_eq_norm] at h₁
  rw [Prod.dist_eq,dist_self,max_eq_right dist_nonneg,dist_eq_norm,dist_eq_norm] at h₂
  exact ⟨h₁.trans (mul_le_mul_of_nonneg_right (le_max_right ..) (norm_nonneg _)),
    h₂.trans (mul_le_mul_of_nonneg_right (le_max_right ..) (norm_nonneg _))⟩

end Kirchhoff.Weights.Domains.Chart.Radial
