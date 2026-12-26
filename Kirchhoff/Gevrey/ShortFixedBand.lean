module

public import Kirchhoff.Gevrey.ShortFixedPattern
public import Kirchhoff.Gevrey.ShortFixedReference

@[expose] public section

/-!
# Passive transfer at one true crossing

The error at one cell is linear in the width of the active trial box.
The estimates are uniform over all trial inputs. There is no sum over
a half-stay and no restriction on which trial is selected.

Adapted from Jianuo Xu, Cascade/TrialBandReference,
4b330a2d82b80b1d2d35148af923ff28271aed96 (CC BY 4.0).
-/

noncomputable section

namespace Kirchhoff.Gevrey.ShortFixed

open Kirchhoff.Cascade

open Trial BandTransport Filter
open Trial.ArcTable (fixedInput fixedTransfer fixedTransfer_step)
open Directions (ofPairOp ofPairOp_bound)
open Gluing (Pair)

variable {b : Box} {k N S J : ℕ} {w : ℕ → ℕ} {p : Pattern b k}
  {s t : Node N w} {x : Table N w Pair} {time : Active.Stops N w}

/-- At a genuine step the transfer seen by the matching equations is
exactly the solution operator of the passive oscillator. -/
theorem cell_transfer (β E : ℝ) (ω : Mode N → ℝ) (σ : ℕ → ℝ)
    (time : Active.Stops N w) (x : Table N w Pair) (hst : Step s t) (i : Mode N) :
    (fixedTransfer β E ω σ time x (stamp s) i).toContinuousLinearMap =
      Modal.passiveTransfer β (rates ω σ s) (fixedInput β E x s)
        (rates ω σ s i) (time x s) := by
  rw [fixedTransfer_step β E ω σ time x hst i]
  exact Gluing.pushCLM_eq_passiveTransfer _ _ _ _ _

/-- Actual transfer versus the nominal connecting return or flight at
the same depth, expressed in the Euclidean operator norm. -/
theorem cellComparison (hS : Real.exp (4 * (J:ℝ)) ≤ (S:ℝ))
    (hΩ : Frequencies.Admissible S p.freq)
    (he : Scale.eps J ≤ b.d) (hm : MarginScale b.β b.E b.d (Scale.eps J))
    (hx : x ∈ (p.data J S N w).box) (hs : p.Short J hΩ x (time x))
    (st : Step s t) {i : Mode N} (hi : edge s ∈ bands k i.val) :
    ‖ofPairOp (fixedTransfer b.β b.E (p.ω hΩ) (Pattern.σ b S) time x
      (stamp s) i).toContinuousLinearMap - cell p.route w i.val (edge s) (index s)‖ ≤
      Far.cellFactor b.β b.E b.a b.L b.U b.D b.d b.d k * Scale.eps J := by
  have hbr := (pattern_reference p J S N w he).2 ⟨x,hx⟩
  have hf := hs.flight s t st
  obtain ⟨lo, hi', hwin, ht, ht₀, hvel⟩ := hbr.window x hx s t st _ hf.window
  obtain ⟨h₁,h₂⟩ := passive_rates hΩ b.ha.le b.hL b.hU p.bounds hi
  have hη := ideal_active_lower b.ha.le b.hL (fun i => (p.bounds i).1) s st.targetMark
  have hρ : |rates (p.ω hΩ) (Pattern.σ b S) s i -
      p.freq i.val / b.a ^ gen s| ≤ Scale.eps J ^ 2 := by
    unfold Pattern.ω Pattern.σ
    rw [rates_eq_rounded]
    exact (rate_fourth b.ha.le hS hΩ _ _).trans
      (pow_le_pow_of_le_one (Scale.eps_pos J).le (Scale.eps_le_one J) (by decide))
  have href := (show 0 ≤ 2*b.d^2 by positivity).trans (pattern_margin p J S s)
  have hh := (hs.bounds s).estimates.reference_transfer hx b.hα.le
    rfl hm href st.targetMark hwin ht ht₀ hf.zero (hbr.zero s t st) b.hd hη hvel h₁ h₂ hρ
  rw [cell_transfer _ _ _ _ _ _ st, pattern_cell p J S N w s t st i hi,
    ← map_sub, Far.cellFactor, mul_assoc]
  exact (ofPairOp_bound _).trans (mul_le_mul_of_nonneg_left hh (by norm_num))

#print axioms cellComparison

end Kirchhoff.Gevrey.ShortFixed

namespace Kirchhoff.Gevrey.Pattern

open Cascade Trial BandTransport Filter
open Trial.ArcTable (fixedTransfer)
open Gluing (Pair)

variable {B : Box} {K : ℕ} (p : Pattern B K)

/-- One threshold works for every step in a passive band, before
imposing any equations between trial nodes. -/
theorem eventually_cellComparison :
    ∀ᶠ J : ℕ in atTop, ∀ {S N : ℕ} {w : ℕ → ℕ}, Real.exp (4 * (J:ℝ)) ≤ (S:ℝ) →
      ∀ (hΩ : Frequencies.Admissible S p.freq) {x : Table N w Pair} {time : Active.Stops N w},
      x ∈ (p.data J S N w).box → p.Short J hΩ x (time x) →
      ∀ m < 4 * N, ∀ i : Mode N, m ∈ bands K i.val → ∀ j < Trial.length w m,
        ‖factors (fun q => fixedTransfer B.β B.E (p.ω hΩ) (σ B S) time x q i)
          (offset w m) j - cell p.route w i.val m j‖ ≤
          Far.cellFactor B.β B.E B.a B.L B.U B.D B.d B.d K * Scale.eps J := by
  filter_upwards [Scale.eps_tendsto.eventually_le_const B.hd,
    ShortFixed.eventually_margin B.hβ.1.le B.hE.1.le B.hd] with J he hm
  intro S N w hS hΩ x time hx hs m hmn i hi j hj
  exact ShortFixed.cellComparison (time := time) hS hΩ he hm hx hs
    (show Step (node hmn hj.le) (node hmn hj) from ⟨rfl,rfl⟩) hi

#print axioms eventually_cellComparison

end Kirchhoff.Gevrey.Pattern

namespace Kirchhoff.Gevrey.Orbit

open Cascade Trial BandTransport Filter

/-- The active-orbit form of the one-cell bound. -/
theorem eventually_cellComparison {B : Box} {K : ℕ} (p : Pattern B K) :
    ∀ᶠ o in large p, ∀ m < 4 * o.N, ∀ i : Mode o.N, m ∈ bands K i.val →
      ∀ j < Trial.length o.w m,
        ‖factors (fun q => o.transfer q i) (offset o.w m) j - cell p.route o.w i.val m j‖ ≤
          Far.cellFactor B.β B.E B.a B.L B.U B.D B.d B.d K * Scale.eps o.J := by
  filter_upwards [(tendsto_J p).eventually p.eventually_cellComparison] with o h
  exact h o.hR o.he (time := fun _ => o.time) o.mem o.short

#print axioms eventually_cellComparison

end Kirchhoff.Gevrey.Orbit
