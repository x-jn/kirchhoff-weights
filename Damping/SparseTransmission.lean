module

public import Unified.RestoreChain

@[expose] public section

/-!
# Equality of reduced transfers after stopping

The shooting construction extends the stiffness at the common end of
its comparison interval. The period estimates extend the very same
stiffness at the earlier stopping time. The reduced endpoint map is
independent of this choice.
-/

noncomputable section
namespace Damping.Sparse

open Damping.Arcs Kirchhoff.Cascade Kirchhoff.Cascade.Directions
open Kirchhoff.Unified.Stage.Restore
open Set Real

theorem reduced_on_interval {T : ℝ} {f g : ℝ → ℝ} (hf : Continuous f)
    (hg : Continuous g) (h : EqOn f g (Icc 0 T)) (ht : 0 ≤ T) (ρ k : ℝ) :
    Rop k f ρ T = Rop k g ρ T := by
  apply ContinuousLinearMap.ext
  intro z
  have hx : Damped T ρ (ρ*k) g (fun u => (Oop k f ρ u z).1) (fun u => (Oop k f ρ u z).2) := by
    intro u hu
    simpa only [Transfer.DampedAt,h hu] using Oop.solves hf (rfl : ρ*k = ρ*k) T z u hu
  have he := hx.identify hg (rfl : ρ*k = ρ*k) (right_mem_Icc.mpr ht)
  rw [Oop.zero hf] at he
  change Real.exp (-(ρ*k)*T) • Rop k f ρ T z = Real.exp (-(ρ*k)*T) • Rop k g ρ T z at he
  simpa only [inv_smul_smul₀ (Real.exp_ne_zero _)] using
    congrArg (fun w : ℝ × ℝ => (Real.exp (-(ρ*k)*T))⁻¹ • w) he

theorem stopped_extension {T D : ℝ} {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 T))
    (hD : D ∈ Icc 0 T) (ρ k : ℝ) :
    Rop k (Damping.Arcs.extend T f) ρ D = Rop k (Damping.Arcs.extend D f) ρ D := by
  have hc (t : ℝ) (ht : t ≤ T) : Continuous (Damping.Arcs.extend t f) :=
    hf.comp_continuous (f := fun u => max 0 (min u t)) (by fun_prop)
      (fun _ => ⟨le_max_left _ _, max_le (hD.1.trans hD.2) ((min_le_right _ _).trans ht)⟩)
  refine reduced_on_interval (hc _ le_rfl) (hc _ hD.2) ?_ hD.1 ρ k
  intro u hu
  rw [extend_eq f (show u ∈ Icc 0 T from ⟨hu.1,hu.2.trans hD.2⟩),extend_eq f hu]

variable {σ : Type} {p M : ℕ} [NeZero p] {cl : Clock σ p M}
    {a R β : ℝ} {ω δ : Label → ℝ} {sign : ℕ → ℝ} {r : Run} {x : cl.Path}

theorem reduced_at_stop (h : cl.Launched a R β ω δ sign x r) (ht : cl.Stopped a R ω sign r)
    (l : Label) {s : ℕ} (hs : s < cl.N) :
    cl.reduced a R β ω δ r l s = ofPairOp (Rop (δ l / ω l)
      (Damping.Arcs.extend (r.D s) (stiffness (support M) β (r.x s))) (ω l / cl.unit a R s)
      (r.D s)) := by
  have hc : ContinuousOn (stiffness (support M) β (r.x s)) (Icc 0 (r.T s)) :=
    fun _ hu => ((h s hs).1.stiffness_hasDerivWithinAt (Finset.Subset.refl _) hu).continuousWithinAt
  rw [Clock.reduced,ite_eq_left hs,Clock.coefficient,
    stopped_extension hc (show r.D s ∈ Icc 0 (r.T s) from
      ⟨(ht.duration hs).1.le,(ht.duration hs).2.le⟩)]

end Damping.Sparse
