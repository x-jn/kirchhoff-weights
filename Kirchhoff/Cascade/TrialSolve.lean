module

public import Kirchhoff.Cascade.TrialCriterion
public import Kirchhoff.Cascade.TrialLinear

@[expose] public section

set_option linter.concreteInstances false

/-!
# Simultaneous solution of the active equations

The constants controlling all corrected rows are chosen from the finite
family of complete variational problems. The derivative bound and the
projection tolerance are fixed before selecting a truncation or an input
table. For each actual family of stopped flights the same trial transfer
determines the exterior equations and the lines used in propagation.
-/

noncomputable section

namespace Kirchhoff.Cascade.Trial.Active

open Gluing Filter MarkedFrames

variable {K : Type*} {S : K → Type*} [∀ k, Fintype (S k)]
    {N J b : ℕ} {w : ℕ → ℕ} {kind : Wiring.Edge N → K}
    {α κ μ B C M D₀ η : ℝ}
    {I : ∀ k, S k} {hc : ∀ e, Fintype.card (S (kind e)) = slotCount e.val}
    {F : Maps S} {A : Derivatives S} {D : Data N w Pair}
    {β E a L U l u m v r : ℝ} {Ω : Label → ℝ} {ω : Mode N → ℝ} {σ : ℕ → ℝ}
    {τ time : Stops N w} {p : HalfStay.Route} {P Q : Periods S}

theorem assemble [Kirchhoff.Cascade.Growth] (h : Sections I hc F A P Q p α μ κ B C M β E a L U l u m v r J Ω ω σ D τ)
    (hJ : 3 ≤ J) (hκ : 0 ≤ κ) (hα : 0 ≤ α) (hsmall : ∀ j, 2 * R α J j ≤ 1)
    (hder : ∀ k i, ‖A k i‖ ≤ D₀)
    (href : D.EndpointBounds)
    (q : D.box → Wiring.Table w kind S) (hu : Continuous q)
    (hq : ∀ x : D.box, Wiring.Recurrence A (forcing I hc D F β E ω σ time x.val) (q x) ∧
      Joined I D (q x) ∧
      Projected I hc b (trialTransfer β E ω σ time x.val) (selected p) D (q x) ∧
      Small I D κ J (q x)) :
    ∃ c : Table N w Pair → Table N w Pair, ContinuousOn c D.box ∧
      ∀ x ∈ D.box, ActiveBounds D (c x) ∧
        Selected b (trialTransfer β E ω σ time x) (selected p) (c x) ∧
        ∀ s t, Step s t → TrialArc.BoundedCorrection D₀ s t x (c x)
          (localArc β E ω σ x s (time x s)) := by
  refine ⟨fun x => corrected I hc D (lift q x), corrected_lift_continuousOn I hc hu, ?_⟩
  intro x hx
  obtain ⟨hrec, hjoin, hproj, hsize⟩ := hq ⟨x,hx⟩
  simp only [lift_apply q hx]

  refine ⟨bounds hc hJ hκ (h.alpha.symm ▸ hα) h.delta (by rw [h.alpha, h.radius])
    (by rw [h.alpha]; exact hsmall) h.waits href hsize hjoin, hproj.selected hc, ?_⟩
  intro s t hst
  exact h.along.boundedCorrection hder hrec hst


/-- Uniform active matching, including the affine jumps between edges,
on both kinds of marked profiles. -/
theorem eventually_solve [Kirchhoff.Cascade.Growth] [Finite K] (I : ∀ k, S k) (F : Maps S)
    (hp : Profiles A P Q μ) (hκ : 0 < κ) (hα : 0 < α) (hμ : α < μ) :
    ∃ D₀ η : ℝ, 0 < D₀ ∧ 0 < η ∧
    ∀ B C M : ℝ, 0 ≤ B → 0 ≤ C → 0 ≤ M →
    ∀ᶠ J : ℕ in atTop, ∀ {N : ℕ} {w : ℕ → ℕ} (b : ℕ)
      {kind : Wiring.Edge N → K} {hc : ∀ e, Fintype.card (S (kind e)) = slotCount e.val}
      {p : HalfStay.Route} {β E a L U l u m v r : ℝ} {Ω : Label → ℝ}
      {ω : Mode N → ℝ} {σ : ℕ → ℝ} {D : Data N w Pair} {τ : Stops N w},
      Sections I hc F A P Q p α μ κ B C M β E a L U l u m v r J Ω ω σ D τ →
      D.EndpointBounds ∧ SwitchDirections (N := N) (w := w) p (selected p) ∧
      Far.ActiveSolve β E a κ L U l u m v r D₀ η b J Ω ω σ D τ (selected p) := by
  obtain ⟨D₀,hD₀,hder⟩ := hp.bound (hα.trans hμ)
  obtain ⟨η,hη,hl,hr⟩ := finite_margins hp.hyper_left hp.hyper_right
  obtain ⟨n,ρ,hρ,hsolve⟩ :=
    linear_solve (L := frames P) (R := frames Q) hp.kernel hp.left hp.right hα.le hμ hκ.le
      (show 0 < η/4 by positivity) I
  refine ⟨D₀,η/8,hD₀,by positivity,?_⟩
  intro B C M hB hC hM
  filter_upwards [eventually_threshold hκ hα hμ n B hρ,
    Residual.uniform_small hκ B zero_lt_one,
    eventually_residualBound I F hκ hα.le hμ.le hC hM hB hρ] with J hj hb hs
  obtain ⟨hJ,hn,hgap,hjump,hsmall⟩ := hj
  intro N w b kind hc p β E a L U l u m v r Ω ω σ D τ h
  have href : D.EndpointBounds :=
    Residual.endpoint_bounds hκ.le hB (by rw [h.alpha]; exact hα.le)
      (by rw [h.alpha]; exact hμ.le) (by rw [h.alpha]; exact hgap) hb h.delta h.waits h.endpoints
  have hdir := h.geometry.directions hp
  refine ⟨href, hdir, ?_⟩
  intro time ht hf hclose
  obtain ⟨q,hq,hq'⟩ := hsolve N J w kind hc D F β E ω σ time (selected p) b B hn h.waits
    (shared I h.geometry.shared) h.alpha h.delta hB hgap hjump h.endpoints ht hdir.1
    (fun x => h.geometry.projection hp hη hl hr (hclose _ x.property))
    (fun x => hs h.alpha h.delta h.tails x.property (h.comparison time hf x.val x.property))
  exact assemble h hJ hκ.le hα.le hsmall hder href q hq hq'

end Kirchhoff.Cascade.Trial.Active
