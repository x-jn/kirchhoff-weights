module

public import Unified.ArcBox

@[expose] public section

/-!
# Passing from the signed reference gates to the parameter family

The continued arcs may initially be given point by point, with time
windows centered at their own marks. No smooth choice of extensions
of the trajectories is needed to invoke the finite arc estimates.
-/

noncomputable section

namespace Kirchhoff.Unified.Arc

open Damping.Arcs

variable {ι : Type*} [DecidableEq ι] {A : Finset ι} {i l : A}
  {β E H T m ν u K d₀ σ τ κ : ℝ} {η : ι → ℝ} {f g : ι → ℝ → ℝ}
  {b : Modal.Mark.Chart ↥A} {J : ℝ × ℝ → Modal.Mark.Chart ↥A} {D : ℝ × ℝ → ℝ}

theorem ReferencePoint.of_reference (hm : 0 < m) (hσ : |σ| = 1)
    (p : Reference A β H T E σ m τ u κ ν η f g i l b) :
    ReferencePoint A β E T m (3*ν) u (T-u) σ τ κ η f g i l b := by
  refine ⟨p.ideal.sol,p.initial,hσ,?_,⟨by linarith only [p.gate.left],
    by linarith only [p.gate.right]⟩,p.zero,p.gate.sign,p.speed⟩
  have he : g i.val 0 = σ * Real.sqrt (Modal.Mark.margin β E 0 0 i b) :=
    (congrArg (fun z : Modal.State ↥A => z.2 i) p.initial).trans (start_low _ _ _ _ _).2
  have hs : m^2 ≤ Modal.Mark.margin β E 0 0 i b := by
    linarith only [p.margin,sq_nonneg m]
  rw [he,abs_mul,hσ,one_mul,abs_of_nonneg (Real.sqrt_nonneg _)]
  exact (Real.le_sqrt hm.le ((sq_nonneg _).trans hs)).mpr hs

theorem Continued.of_reference (hm : 0 < m) (hσ : |σ| = 1)
    (p : ∀ q ∈ Metric.ball (β,E) d₀, ∃ f g,
      Reference A q.1 H T q.2 σ m (D q) u κ ν η f g i l (J q))
    (hc : ∀ q ∈ Metric.ball (β,E) d₀, ∀ q' ∈ Metric.ball (β,E) d₀,
      ∀ j, j ≠ i → ‖J q j - J q' j‖ ≤ K * ‖q - q'‖)
    (ht : ∀ q ∈ Metric.ball (β,E) d₀, |D q - D (β,E)| ≤ K * ‖q-(β,E)‖) :
    ∃ F G, Continued A β E T m (3*ν) u (T-u) K d₀ σ κ η i l J D F G := by
  choose! F G h using p
  exact ⟨F,G,fun q hq => ReferencePoint.of_reference hm hσ (h q hq),hc,ht⟩

theorem Continued.restrict {F G : ℝ × ℝ → ι → ℝ → ℝ} {V t₀ t₁ d : ℝ}
    (h : Continued A β E T m V t₀ t₁ K d₀ σ κ η i l J D F G) (hd : d ≤ d₀) :
    Continued A β E T m V t₀ t₁ K d σ κ η i l J D F G := by
  have hb := Metric.ball_subset_ball (x := (β,E)) hd
  exact ⟨fun q hq => h.point q (hb hq),
    fun q hq q' hq' => h.chart q (hb hq) q' (hb hq'),
    fun q hq => h.duration q (hb hq)⟩

end Kirchhoff.Unified.Arc
