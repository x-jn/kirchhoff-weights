module

public import Kirchhoff.Gevrey.PhysicalBandFamily
public import Kirchhoff.Gevrey.PhysicalBandFits

@[expose] public section

/-!
# Physical band estimates on the active-orbit filter

Neither lower bounds on full-band products nor matching conditions on
passive coordinates are assumptions of this result.
-/

noncomputable section

namespace Kirchhoff.Gevrey.PhysicalBand

open Cascade Cascade.Trial Cascade.Directions Filter
open Cascade.MarkedFrames (selected)
open Trial.ArcTable (ClippedProblem fixedTransfer)

variable {B : Box} {K N : ℕ} {w : ℕ → ℕ} {p : Pattern B K}
  {δ τ : ℝ} {o : Orbit p}

/-- The same nominal vector is used by the active solve and by the
normalization of the passive product, including at empty bands. -/
theorem directions (p : Pattern B K) (N : ℕ) (w : ℕ → ℕ) :
    SwitchDirections (N := N) (w := w) p.route (selected p.route) :=
  (p.family.geometry N w).directions p.family.profiles

theorem Regular.subproducts (h : Regular p) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ᶠ o in Orbit.large p,
      Subproducts K o.transfer (divisors (w := o.w) p.route K o.transfer) M := by
  obtain ⟨C,hC,hb⟩ := h.bounded
  exact ⟨C^BandLimit.Model.width K, one_le_pow₀ hC, hb.mono fun _ hc => hc.subproducts hC p.pos⟩

theorem Regular.defects (h : Regular p) (hδ : 0 < δ) :
    ∀ᶠ o in Orbit.large p, Clipping.DefectBounds K o.transfer
      (divisors (w := o.w) p.route K o.transfer) (selected p.route) δ := by
  obtain ⟨η,hη,hdef⟩ :=
    defect_tolerance p.pos p.prepared.returns p.prepared.realize.1 hδ
  filter_upwards [h.approx hη] with o ha
  exact hdef (directions p o.N o.w) ha

theorem transfer_eq {P : ClippedProblem o.N o.w} (ht : P.time o.x = o.time) :
    P.transfer o.he.embedding o.R B.a B.β B.E o.x = o.transfer := by
  funext k i
  unfold ClippedProblem.transfer Orbit.transfer fixedTransfer
  rw [ht]

/-- A single half-stay tolerance suffices for all real switch endpoints
of this orbit. The table may have been chosen nonuniquely. -/
theorem Approx.fitsOrbit (h : Approx p.route K o.w o.transfer τ)
    {P : ClippedProblem o.N o.w}
    (ht : P.time o.x = o.time)
    (hg : P.divisors o.x = divisors (w := o.w) p.route K o.transfer)
    (hv : P.direction = selected p.route)
    (hφ : P.phase o.x = phase p.route o.w o.transfer) :
    P.FitsModel p.route.model K o.he.embedding o.R B.a B.β B.E τ o.x := by
  rw [← transfer_eq ht] at h hg hφ
  exact h.fitsModel p.pos p.prepared.returns (by rw [hv]; exact directions p o.N o.w) hg hφ

/-- This version takes the defining equations of the physical problem,
so that `hg`, `hv` and `hφ` can be passed by reflexivity. -/
theorem Approx.fitsTime (h : Approx p.route K o.w o.transfer τ)
    {P : ClippedProblem o.N o.w}
    (ht : P.time o.x = o.time)
    (hg : P.divisors o.x = divisors (w := o.w) p.route K
      (P.transfer o.he.embedding o.R B.a B.β B.E o.x))
    (hv : P.direction = selected p.route)
    (hφ : P.phase o.x = phase p.route o.w (P.transfer o.he.embedding o.R B.a B.β B.E o.x)) :
    P.FitsModel p.route.model K o.he.embedding o.R B.a B.β B.E τ o.x := by
  rw [transfer_eq ht] at hg hφ
  exact h.fitsOrbit ht hg hv hφ

/-- First choose the uniform subproduct constant, then prescribe the
tolerances needed by the two distinct uses of the band estimate. -/
theorem Regular.uniform (h : Regular p) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ τ δ : ℝ, 0 < τ → 0 < δ → ∀ᶠ o in Orbit.large p,
      Subproducts K o.transfer (divisors (w := o.w) p.route K o.transfer) M ∧
      Clipping.DefectBounds K o.transfer (divisors (w := o.w) p.route K o.transfer)
        (selected p.route) δ ∧
      Approx p.route K o.w o.transfer τ := by
  obtain ⟨M,hM,hb⟩ := h.subproducts
  exact ⟨M,hM,fun _ _ hτ hδ => hb.and ((h.defects hδ).and (h.approx hτ))⟩

#print axioms divisors_continuousOn
#print axioms Regular.uniform
#print axioms Approx.fitsOrbit
#print axioms Approx.fitsTime

end Kirchhoff.Gevrey.PhysicalBand
