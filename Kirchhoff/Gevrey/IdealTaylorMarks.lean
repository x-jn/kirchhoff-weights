module

public import Kirchhoff.Gevrey.Pattern

@[expose] public section

/-!
# True limiting derivatives in the two marked sections

The ideal profile has a smooth source, middle and target branch. Here
we identify the derivative at each marked orbit with the limit of the
physical active Jacobians, and transfer the two hyperbolic frames to
these precise derivatives by uniqueness of limits.
-/

noncomputable section

open Filter Set Metric
open scoped Topology ContDiff

namespace Kirchhoff.Gevrey.Pattern

open Cascade Cascade.UniformInverse Cascade.MarkedFrames Cascade.EdgeSampling

variable {B : Box} {K : ℕ} (p : Pattern B K)

abbrev idealTime (k : EdgeTypes.K p.p Bool) (i : ℤ) (x : Space (EdgeTypes.S k)) :=
  (p.cuts k).time (Cut.tag i) (base B.β B.E B.a B.f B.g p.b k, x)

def leftJac (k : EdgeTypes.K p.p Bool) : Operator (EdgeTypes.S k) :=
  fderiv ℝ (fun q => (p.cuts k).map 0 (base B.β B.E B.a B.f B.g p.b k,q)) (p.z k)

def rightJac (k : EdgeTypes.K p.p Bool) : Operator (EdgeTypes.S k) :=
  fderiv ℝ (fun q => (p.cuts k).map 2 (base B.β B.E B.a B.f B.g p.b k,q)) (p.z' k)

private theorem exp_limit {V : Type*} [NormedAddCommGroup V] {z : ℤ → V} {v : V}
    {l : Filter ℤ} {C μ : ℝ} (hμ : 0 < μ) (hd : Tendsto Profile.distance l atTop)
    (he : ∀ᶠ i in l, ‖z i - v‖ ≤ C * Real.exp (-μ * Profile.distance i)) :
    Tendsto z l (𝓝 v) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hx : Tendsto (fun i => Real.exp (-μ * Profile.distance i)) l (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (hd.const_mul_atTop_of_neg (neg_neg_of_pos hμ))
  exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) he
    (by simpa using hx.const_mul C)

theorem ideal_left_limit (k : EdgeTypes.K p.p Bool) :
    Tendsto (p.x k) atBot (𝓝 (p.z k)) := by
  apply exp_limit (C := p.C₀ k) B.hμ Profile.distance_left
  filter_upwards [eventually_le_atBot (0 : ℤ)] with i hi
  exact (p.family.continued k).geometric.left_profile_bound (p.family.rate k) hi

theorem ideal_right_limit (k : EdgeTypes.K p.p Bool) :
    Tendsto (p.x k) atTop (𝓝 (p.z' k)) := by
  apply exp_limit (C := p.C₀ k) B.hμ Profile.distance_right
  filter_upwards [eventually_gt_atTop (0 : ℤ)] with i hi
  exact (p.family.continued k).geometric.right_profile_bound (p.family.rate k) hi


theorem leftJac_limit (k : EdgeTypes.K p.p Bool) :
    Tendsto (p.jac k) atBot (𝓝 (p.leftJac k)) := by
  have hf := ((p.family.continued k).first.map_smooth.fderiv_right
    (m := 1) (by simp)).continuousAt
  apply (hf.tendsto.comp (p.ideal_left_limit k)).congr'
  filter_upwards [eventually_lt_atBot (0 : ℤ)] with i hi
  change _ = fderiv ℝ (fun q => (p.cuts k).map (Cut.tag i)
    (base B.β B.E B.a B.f B.g p.b k,q)) (p.x k i)
  rw [Cut.tag_left hi]
  rfl

theorem rightJac_limit (k : EdgeTypes.K p.p Bool) :
    Tendsto (p.jac k) atTop (𝓝 (p.rightJac k)) := by
  have hf := ((p.family.continued k).last.map_smooth.fderiv_right
    (m := 1) (by simp)).continuousAt
  apply (hf.tendsto.comp (p.ideal_right_limit k)).congr'
  filter_upwards [eventually_gt_atTop (0 : ℤ)] with i hi
  change _ = fderiv ℝ (fun q => (p.cuts k).map (Cut.tag i)
    (base B.β B.E B.a B.f B.g p.b k,q)) (p.x k i)
  rw [Cut.tag_right hi]
  rfl

private theorem limit_diagonal {J : Type*} [Fintype J]
    {A : ℤ → Operator J} {E : Space J ≃L[ℝ] Space J}
    {D : Operator J} {μ : ℝ} {l : Filter ℤ} [l.NeBot]
    (hμ : 0 < μ) (hd : Tendsto Profile.distance l atTop)
    (h : Profile.AtMark A E l μ) (ht : Tendsto A l (𝓝 D)) :
    ∃ u s, Profile.Gap μ u s ∧ ∀ x, D (E x) = E (Profile.diagonal u s x) := by
  obtain ⟨F,z,_,_,u,s,_,hf,hgap,hD,he,ha⟩ := h
  obtain ⟨M,hM⟩ := Profile.derivative_decay hμ hd hf he ha
  have hlim := exp_limit (z := A) (v := fderiv ℝ F z) (C := M) hμ hd hM
  rw [tendsto_nhds_unique ht hlim]
  exact ⟨u,s,hgap,hD⟩

theorem leftJac_diagonal (k : EdgeTypes.K p.p Bool) :
    ∃ u s, Profile.Gap B.μ u s ∧ ∀ x,
      p.leftJac k (Wiring.block (frames p.P k) x) =
        Wiring.block (frames p.P k) (Profile.diagonal u s x) :=
  limit_diagonal B.hμ Profile.distance_left (p.family.profiles.left k) (p.leftJac_limit k)

theorem rightJac_diagonal (k : EdgeTypes.K p.p Bool) :
    ∃ u s, Profile.Gap B.μ u s ∧ ∀ x,
      p.rightJac k (Wiring.block (frames p.Q k) x) =
        Wiring.block (frames p.Q k) (Profile.diagonal u s x) :=
  limit_diagonal B.hμ Profile.distance_right (p.family.profiles.right k) (p.rightJac_limit k)

end Kirchhoff.Gevrey.Pattern
