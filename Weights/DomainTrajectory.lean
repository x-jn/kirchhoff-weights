module

public import Weights.DomainManifoldInterior
public import Weights.DomainGraphTime

/-!
# Spacetime representatives of smooth graph towers

Commuting each derivative through the regularizer gives all time
derivatives pointwise, with no argument using interior times alone.
-/

@[expose] public section

noncomputable section

namespace Kirchhoff.Weights.Domains.Chart

open MeasureTheory Filter Set Function Topology
open scoped ContDiff Manifold RealInnerProductSpace

namespace LocalSmooth

variable {d : ℕ} {M : Type*} [TopologicalSpace M] [MeasurableSpace M]
  [ChartedSpace (Space d) M] {ν : Measure M} {A : Lp ℝ 2 ν →ₗ.[ℝ] Lp ℝ 2 ν}
  (L : LocalSmooth d A univ) {J : Set ℝ} {X : ℕ → ℝ → Lp ℝ 2 ν} {t : ℝ}

def trajectory (X : ℕ → ℝ → Lp ℝ 2 ν) (p : ℝ × M) : ℝ :=
  L.value (fun j => X j p.1) p.2

theorem trajectory_smooth (h : Tower A J X) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Space d)) 𝓘(ℝ, ℝ) ∞ (L.trajectory X) (J ×ˢ univ) :=
  L.smooth X (fun t ht j => h.1 j t ht) h.2

theorem trajectory_ae (h : Tower A J X) (ht : t ∈ J) :
    (fun x => L.trajectory X (t,x)) =ᵐ[ν] X 0 t :=
  L.value_ae (u := fun j => X j t) (fun j => h.1 j t ht)

theorem trajectory_space (h : Tower A J X) (ht : t ∈ J) :
    ContMDiff 𝓘(ℝ, Space d) 𝓘(ℝ, ℝ) ∞ (fun x => L.trajectory X (t,x)) :=
  L.smooth_value (u := fun j => X j t) (fun j => h.1 j t ht)

theorem trajectory_time (h : Tower A J X) (ht : t ∈ J) (p : M) :
    HasDerivWithinAt (fun s => L.trajectory X (s,p)) (L.trajectory (timeDerivative J X) (t,p)) J t :=
  L.deriv (u := X) (v := fun j => timeDerivative J X j t) (h.hasDerivWithinAt ht) p

theorem trajectory_equation [BorelSpace M] [ν.IsOpenPosMeasure]
    {Z W : ℕ → ℝ → Lp ℝ 2 ν} (hX : Tower A J X) (hZ : Tower A J Z) (hW : Tower A J W)
    (ht : t ∈ J) {c : ℝ} (heq : Z 0 t + (2 : ℝ) • W 0 t + c • X 0 t = 0) (p : M) :
    L.trajectory Z (t,p) + 2 * L.trajectory W (t,p) + c * L.trajectory X (t,p) = 0 := by
  have he : (Z 0 t + (2 : ℝ) • W 0 t + c • X 0 t : Lp ℝ 2 ν) =ᵐ[ν] (fun _ => 0) := by
    rw [heq]
    exact Lp.coeFn_zero _ _ _
  let f := fun y => L.trajectory Z (t,y) + 2 * L.trajectory W (t,y) + c * L.trajectory X (t,y)
  have hf : Continuous f :=
    ((L.trajectory_space hZ ht).continuous.add (continuous_const.mul
      (L.trajectory_space hW ht).continuous)).add (continuous_const.mul
      (L.trajectory_space hX ht).continuous)
  have hz : f =ᵐ[ν] (fun _ => 0) := by
    filter_upwards [L.trajectory_ae hZ ht,L.trajectory_ae hW ht,L.trajectory_ae hX ht,
      Lp.coeFn_add (Z 0 t + (2:ℝ) • W 0 t) (c • X 0 t),
      Lp.coeFn_add (Z 0 t) ((2:ℝ) • W 0 t),Lp.coeFn_smul (2:ℝ) (W 0 t),
      Lp.coeFn_smul c (X 0 t),he] with y h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈
    simpa only [f,h₁,h₂,h₃,h₄,h₅,h₆,h₇,Pi.add_apply,Pi.smul_apply,smul_eq_mul] using h₈
  exact congrFun (Measure.eq_of_ae_eq hz hf continuous_const) p

end LocalSmooth

end Kirchhoff.Weights.Domains.Chart
