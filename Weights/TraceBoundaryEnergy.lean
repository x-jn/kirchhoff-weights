module

public import Weights.TraceBoundaryFlux
public import Weights.ConeTrace
public import Weights.BoundaryRegularGradient

/-!
# The two variational sources of the weak flux identity

For Dirichlet data we test the value times an arbitrary coordinate
vector, with source minus the weak derivative in that direction. For
Neumann data the vector is the full gradient and the source is the
variational image under the positive Laplacian.
-/

@[expose] public section
noncomputable section
namespace Kirchhoff.Weights.Domains.TraceBoundary

open Set MeasureTheory Filter
open scoped RealInnerProductSpace ContDiff Topology

variable {d : ℕ} {Ω : Set (Space d)} {f : Space d → ℝ}

def aligned (n : Fin d) (f : Space d → ℝ) (i : Fin d) : Space d → ℝ :=
  if i = n then f else 0

theorem aligned_continuous (hf : ContinuousOn f (closure Ω)) (n i : Fin d) :
    ContinuousOn (aligned n f i) (closure Ω) := by
  unfold aligned
  split
  · exact hf
  · exact continuous_zero.continuousOn

theorem aligned_flux (n : Fin d) (f ρ : Space d → ℝ) (x : Space d) :
    flux (aligned n f) ρ x = f x * partialD n ρ x := by
  unfold flux
  rw [Finset.sum_eq_single n]
  · simp [aligned]
  · intro i _ hi
    simp [aligned,hi]
  · simp

theorem dirichlet_balanced (u : EnergySpace Ω .dirichlet)
    (he : f =ᵐ[μ Ω] embedding Ω .dirichlet u) (n : Fin d) :
    Balanced Ω (aligned n f) (⇑(-gradient Ω .dirichlet u n)) := by
  let v : Fin d → H Ω := fun i => if i = n then embedding Ω .dirichlet u else 0
  refine balanced_of_pairing (v := v) ?_ ?_
  · intro i
    by_cases hi : i = n
    · simpa only [aligned,v,ite_eq_left hi] using he
    · simp only [aligned,v,ite_eq_right hi]
      exact (Lp.coeFn_zero ℝ 2 (μ Ω)).symm
  · intro φ
    rw [Finset.sum_eq_single n]
    · simp only [v,ite_eq_left rfl,inner_neg_left]
      exact dirichlet u φ n
    · intro i _ hi
      simp [v,hi]
    · simp

theorem neumann_balanced (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    {u w : H Ω} (h : (u,w) ∈ (laplacian Ω .neumann).graph)
    (he : f =ᵐ[μ Ω] u) (hf : ContDiffOn ℝ ∞ f (closure Ω)) :
    Balanced Ω (fun i => partialDWithin (closure Ω) i f) w := by
  obtain ⟨z,rfl,hz⟩ := (laplacian_graph ho .neumann u w).mp h
  refine balanced_of_pairing (v := fun i => gradient Ω .neumann z i) ?_ ?_
  · intro i
    have hg := gradient_ae_partialD ho hb (gradient_weak z) he (hf.mono subset_closure) i
    filter_upwards [hg,ae_restrict_mem ho.measurableSet] with x hx hm
    exact (partialDWithin_eq ho subset_closure hm i).trans hx
  · intro φ
    have hv := hz (neumann Ω φ)
    rw [PiLp.inner_apply] at hv
    exact hv

end Kirchhoff.Weights.Domains.TraceBoundary
