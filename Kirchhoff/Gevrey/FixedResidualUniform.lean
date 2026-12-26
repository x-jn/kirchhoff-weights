module

public import Kirchhoff.Gevrey.FixedResidualOrbit
public import Kirchhoff.Gevrey.ShortFixedPattern

@[expose] public section

/-!
# Realized forcing and the equations of the active displacement

The existence of short arcs supplies all local comparison hypotheses
for sufficiently large J. The outgoing values of the resulting residual
are independent of any choice in the continuous stopping rule. Every
active orbit, including a clipped orbit, therefore satisfies the same
uniformly small variational recurrence.
-/

noncomputable section
namespace Kirchhoff.Gevrey

open Cascade Cascade.Trial Cascade.EdgeTypes Filter
open Cascade.Gluing (Pair)
open FixedResidual (forcing forcing_step output)

variable {B : Box} {K J R N : ℕ} {w : ℕ → ℕ}

namespace Pattern

variable (p : Pattern B K)

/-- The stop is unique on every actual step. No time value is prescribed
for the last row of an edge. -/
theorem residual_eq_of_short {he : Frequencies.Admissible R p.freq}
    {x : Table N w Pair} {t₁ t₂ : Active.Stops N w}
    (h₁ : p.Short J he x (t₁ x)) (h₂ : p.Short J he x (t₂ x)) :
    p.residual J R (p.ω he) (σ B R) t₁ x = p.residual J R (p.ω he) (σ B R) t₂ x := by
  funext e j
  by_cases hj : j.val ≠ -(w e.val : ℤ)
  · let i := Active.preceding j hj
    have hij : j.val = i.val + 1 := Active.preceding_step j hj
    have st := Active.step_node hij
    have hf := h₁.flight _ _ st
    have hg := h₂.flight _ _ st
    have heq := hf.unique _ (Set.Ioo_subset_Icc_self hg.window) hg.zero
    unfold residual
    rw [forcing_step _ _ _ _ _ _ _ _ _ _ hij, forcing_step _ _ _ _ _ _ _ _ t₂ _ hij,
      output, output, heq]
  · simp only [residual, forcing, dite_eq_right hj]

/-- The required stopping rule, the continuity of the active update data
and the uniform quadratic estimate, with no local comparison hypotheses. -/
theorem eventually_short_quadratic :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ᶠ J : ℕ in atTop, ∀ {R N : ℕ} {w : ℕ → ℕ},
      Real.exp (4 * (J:ℝ)) ≤ (R:ℝ) → ∀ he : Frequencies.Admissible R p.freq,
      ∃ time : Active.Stops N w,
        (∀ s t, Step s t → ContinuousOn (fun x => time x s) (p.data J R N w).box) ∧
        ContinuousOn (p.residual J R (p.ω he) (σ B R) time) (p.data J R N w).box ∧
        ∀ x ∈ (p.data J R N w).box, p.Short J he x (time x) ∧
          Wiring.ResidualBound I B.α 0 0 (p.residual J R (p.ω he) (σ B R) time x)
            (D * Scale.eps J ^ 2) := by
  obtain ⟨D, hD, hq⟩ := p.eventually_quadratic_residual
  refine ⟨D, hD, ?_⟩
  filter_upwards [hq, p.eventually_short] with J hJ hs
  intro R N w hR he
  obtain ⟨time, hct, hshort⟩ := hs (N := N) (w := w) hR he
  refine ⟨time, hct, p.residual_continuousOn _ _ hct, fun x hx => ⟨hshort x hx, ?_⟩⟩
  exact hJ (nominal := p.nominal) (time := time) (fun _ _ _ _ => rfl)
    (fun y hy s => ((hshort y hy).bounds s).estimates) (fun y hy => (hshort y hy).flight) x hx

/-- The inverse consumes an absolute tolerance proportional to ε. -/
theorem eventually_short_residual {ρ : ℝ} (hρ : 0 < ρ) :
    ∀ᶠ J : ℕ in atTop, ∀ {R N : ℕ} {w : ℕ → ℕ},
      Real.exp (4 * (J:ℝ)) ≤ (R:ℝ) → ∀ he : Frequencies.Admissible R p.freq,
      ∃ time : Active.Stops N w,
        (∀ s t, Step s t → ContinuousOn (fun x => time x s) (p.data J R N w).box) ∧
        ContinuousOn (p.residual J R (p.ω he) (σ B R) time) (p.data J R N w).box ∧
        ∀ x ∈ (p.data J R N w).box, p.Short J he x (time x) ∧
          Wiring.ResidualBound I B.α 0 0 (p.residual J R (p.ω he) (σ B R) time x)
            (ρ * Scale.eps J) := by
  filter_upwards [p.eventually_residual_of_short hρ, p.eventually_short] with J hJ hs
  intro R N w hR he
  obtain ⟨time, hct, hshort⟩ := hs (N := N) (w := w) hR he
  exact ⟨time, hct, p.residual_continuousOn _ _ hct,
    fun x hx => ⟨hshort x hx, hJ hshort x hx⟩⟩

end Pattern

namespace Orbit

variable {p : Pattern B K} (o : Orbit p)

/-- The actual signed difference from the fixed profile. -/
def activeDeviation : Wiring.Table o.w (kind (N := o.N) p.p p.tag) EdgeTypes.S :=
  fun e i =>
    Active.input I (kind_card p.p p.tag) o.x (Wiring.node o.w e i) -
    Active.reference I (kind_card p.p p.tag) o.data (Wiring.node o.w e i)

def activeResidual :=
  p.residual o.J o.R o.ω o.σ (fun _ => o.time) o.x

theorem activeDeviation_bound (e : Wiring.Edge o.N) (i : Wiring.Times o.w e) :
    ‖o.activeDeviation e i‖ ≤ Scale.eps o.J :=
  FixedResidual.input_error I (kind_card p.p p.tag) o.mem B.hα.le rfl
    (Scale.eps_pos o.J).le (Wiring.node o.w e i)

theorem output_eq_input {s t : Node o.N o.w} (hst : Step s t) :
    output I (kind_card p.p p.tag) B.β B.E o.ω o.σ (fun _ => o.time) o.x s t =
      Active.input I (kind_card p.p p.tag) o.x t := by
  funext j
  apply o.active s t hst (Active.modeAt I (kind_card p.p p.tag) t j)
  · rw [hst.1]
    exact Active.modeAt_active _ _ _ _
  · exact fun he => profileSlot_ne_omitted _ _ _ (congrArg Subtype.val he)

theorem residual_recurrence :
    Wiring.Recurrence p.jac o.activeResidual o.activeDeviation := by
  intro e i j hij
  obtain ⟨_, hval, hder⟩ := p.residual_along o.J o.R o.N o.w e i j hij
  rw [activeResidual, Pattern.residual, forcing_step _ _ _ _ _ _ _ _ _ _ hij,
    o.output_eq_input (Active.step_node hij)]
  unfold Residual.residual
  rw [hval, ← hder]
  rfl

variable (p)

/-- The same constant applies to arbitrary clipped orbits. This uses only
uniqueness of the actual outgoing stops, regardless of a fixed-point rule. -/
theorem eventually_activeResidual :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ᶠ o in large p, Wiring.ResidualBound I B.α 0 0 o.activeResidual
      (D * Scale.eps o.J ^ 2) := by
  obtain ⟨D, hD, hq⟩ := p.eventually_short_quadratic
  refine ⟨D, hD, ?_⟩
  filter_upwards [(tendsto_J p).eventually hq] with o ho
  obtain ⟨time, _, _, h⟩ := ho (N := o.N) (w := o.w) o.hR o.he
  obtain ⟨hshort, hbound⟩ := h o.x o.mem
  rw [activeResidual, p.residual_eq_of_short (t₁ := fun _ => o.time) (t₂ := time)
    o.short hshort]
  exact hbound

/-- Direct weighted Taylor remainder for every row of every orbit. -/
theorem eventually_remainder :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ᶠ o in large p, ∀ (e : Wiring.Edge o.N)
      (i j : Wiring.Times o.w e), j.val = i.val + 1 →
      ∀ k : EdgeTypes.S (kind p.p p.tag e),
        ‖(o.activeDeviation e j - p.jac (kind p.p p.tag e) i.val (o.activeDeviation e i)) k‖ ≤
        Wiring.width I B.α 0 0 (kind p.p p.tag) e j.val k * (D * Scale.eps o.J ^ 2) := by
  obtain ⟨D, hD, hq⟩ := eventually_activeResidual p
  refine ⟨D, hD, ?_⟩
  filter_upwards [hq] with o ho
  intro e i j hij k
  rw [o.residual_recurrence e i j hij]
  have hi := i.property.1
  exact ho e j (by omega) k

end Orbit

#print axioms Pattern.eventually_short_quadratic
#print axioms Pattern.eventually_short_residual
#print axioms Orbit.residual_recurrence
#print axioms Orbit.eventually_remainder

end Kirchhoff.Gevrey
