module

public import Kirchhoff.Gevrey.OrbitLocalIdeal
public import Kirchhoff.Gevrey.OrbitLocalActual

@[expose] public section

/-!
# Strict estimates for the internal increment

At each marked return the two-arc comparison and the ideal Taylor
estimate use the same active cost. Each uses half of the permitted
tolerance. The depth threshold is chosen before passing to large orbits.
-/

noncomputable section
namespace Kirchhoff.Gevrey.Stationary

open Filter

variable {B : Box} {K : ℕ}

/-- The constants controlling time and the coefficient can depend on
the finite pattern. Only the small remainder enters the Green estimate. -/
theorem local_of_adjacent (p : Pattern B K)
    (ha : ∀ L : ℝ, ∃ C : ℝ, 0 < C ∧ ∀ δ : ℝ, 0 < δ →
      ∀ᶠ J : ℕ in atTop, ArcStability.Adjacent p L C δ J) : Local p := by
  obtain ⟨L,hL,hT⟩ := p.idealTaylor
  obtain ⟨C,_,hA⟩ := ha L
  intro θ hθ
  obtain ⟨r,hr,hest⟩ := hT (θ/2) (half_pos hθ)
  filter_upwards [eventually_retained p hr, eventually_gt_atTop 0] with D hdeep hD
  filter_upwards [hdeep, (Orbit.tendsto_J p).eventually (hA (θ/2) (half_pos hθ))]
    with o ho hadj s t u hst htu h₁ h₂ hs ht _
  have hnom := ideal_internal o hL.le (half_pos hθ).le hest hst h₁
    (hD.trans_le hs) (hD.trans_le ht) (ho s hs) (ho t ht)
  have hreal := adjacent_internal o hadj hst htu h₁ h₂ hnom.1
  refine (norm_sub_le_norm_sub_add_norm_sub _ (nominalCore o t - nominalCore o s) _).trans
    ((add_le_add hreal hnom.2).trans_eq ?_)
  rw [← add_mul, add_halves]

#print axioms local_of_adjacent

end Kirchhoff.Gevrey.Stationary
