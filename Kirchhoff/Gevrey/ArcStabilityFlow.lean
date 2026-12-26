module

public import Kirchhoff.Gevrey.ArcStability
public import Kirchhoff.Cascade.ReturnStops

@[expose] public section

/-!
# Active arcs inside the full Kirchhoff flow

Active components are selected from a full trajectory, using the true
coefficient and the complementary position-square sum. A permutation of
the active labels puts trajectories from different truncations in the
same fixed two- or three-mode space.
-/

noncomputable section

namespace Kirchhoff.Gevrey.ArcStability

open Set Modal Cascade.ShortArcs Cascade.ReturnResidual

variable {ι κ : Type*} [Fintype ι] [Fintype κ] {β E H T t : ℝ}
  {ρ : ι → ℝ} {η : κ → ℝ} {z : State ι}
  {f : ℝ → State ι} {c X : ℝ → ℝ}

/-- Reading a state in another order does not increase its maximum norm. -/
theorem norm_reorder_le (e : κ ≃ ι) (z : State ι) :
    ‖reorder e z‖ ≤ ‖z‖ :=
  state_le (norm_nonneg _) (fun i => coords_le z (e i))

theorem norm_reorder_sub_le (e : κ ≃ ι) (z w : State ι) :
    ‖reorder e z - reorder e w‖ ≤ ‖z - w‖ :=
  norm_reorder_le e (z - w)

theorem Arc.reindex (h : Arc β H T ρ f c X) (e : κ ≃ ι)
    (he : ∀ i, ρ (e i) = η i) :
    Arc β H T η (fun t => reorder e (f t)) c X := by
  refine ⟨?_, ?_, ?_, ?_, h.coeff_le⟩
  · intro t
    have hx := hasDerivAt_pi.mp (h.derives t).fst
    have hv := hasDerivAt_pi.mp (h.derives t).snd
    refine (hasDerivAt_pi.mpr ?_).prodMk (hasDerivAt_pi.mpr ?_)
    · intro i
      simp only [← he i]
      exact hx (e i)
    · intro i
      simp only [← he i]
      exact hv (e i)
  · intro t ht
    rw [coeff_reorder]
    exact h.coefficient t ht
  · intro i
    rw [← he]
    exact h.rates _
  · intro t ht
    exact (norm_reorder_le e (f t)).trans (h.state_le t ht)

/-- Energy bounds for an ideal autonomous active trajectory. -/
theorem Arc.of_ideal (hb : 0 ≤ β) (hz : energy β z ≤ E)
    (hρ : ∀ i, |ρ i| ≤ H) (hv : E + 2 ≤ H) (hc : β + E + 1 ≤ H) (T : ℝ) :
    Arc β H T ρ (flow β ρ z) (fun t => Modal.coeff β (flow β ρ z t)) 0 := by
  have he (t : ℝ) : energy β (flow β ρ z t) ≤ E := by rwa [energy_flow]
  refine ⟨hasDerivAt_flow β ρ z, fun _ _ => (add_zero _).symm, hρ, ?_, ?_⟩
  · exact fun t _ => (norm_energy_bound hb (he t)).trans hv
  · intro t _
    rw [abs_of_nonneg (hb.trans (coeff_lower ..))]
    exact (coeff_upper hb (he t)).trans hc

/-- Selecting active modes only requires a rate bound on those modes. -/
theorem Arc.of_restrict [DecidableEq ι] (A : Finset ι) (hb : 0 ≤ β)
    (hz : energy β z ≤ E) (hρ : ∀ i ∈ A, |ρ i| ≤ H)
    (hv : E + 2 ≤ H) (hc : β + E + 1 ≤ H) (T : ℝ) :
    Arc β H T (fun i : A => ρ i.val)
      (fun t => restrict A (flow β ρ z t)) (fun t => Modal.coeff β (flow β ρ z t))
      (fun t => ∑ i ∈ Aᶜ, (flow β ρ z t).1 i ^ 2) := by
  have he (t : ℝ) : energy β (flow β ρ z t) ≤ E := by rwa [energy_flow]
  refine ⟨restrict_deriv A β ρ z, ?_, fun i => hρ i.val i.property, ?_, ?_⟩
  · intro t _
    simpa only [sub_zero] using restrict_coeff A β 0 (flow β ρ z t)
  · intro t _
    exact (restrict_norm ..).trans ((norm_energy_bound hb (he t)).trans hv)
  · intro t _
    rw [abs_of_nonneg (hb.trans (coeff_lower ..))]
    exact (coeff_upper hb (he t)).trans hc

end Kirchhoff.Gevrey.ArcStability
