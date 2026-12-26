module

public import Unified.BootstrapScope
public import Damping.SparseFactory
public import Damping.SparseTame

@[expose] public section

/-!
# A modal trial for every point of the box

The uniform numerical conditions apply to all trial points. No matching
of the two ends of a physical shot is used to prove the tame bound.
-/

noncomputable section
namespace Kirchhoff.Unified.Stage.Bootstrap

open Cascade Restore Weights.Inverse Metric Damping.Sparse
open Damping.Transfer.Modal (Guide Trial)

variable {σ : Type} {p M W K : ℕ} [NeZero p] {c : Clock σ p (M+1)}
    {a R α μ β E η κ C L V J H : ℝ} {U : ℕ → ℝ}
    {X : Parameters c.m (Forecast.State Label)} {P : Reference c.m EdgeTypes.S (ℝ × ℝ)}
    {Y : c.State} {Z : c.SideValues} {E₀ : Energy c.N}
    {τ w speed sign : ℕ → ℝ} {ω : Label → ℝ} {γ : ℝ → ℝ}
    {B F D T A m N ε : ℝ}

theorem TrialScale.modal
    (h : TrialScale a R α μ β η C J H L V κ K W U c.short c.long)
    (hp : Allowed c.short c.long W c.out)
    (hx : Clock.Models (c := c) (c.trial a R α μ H J E U K Y Z E₀) X α K)
    (hm : Prefix (kind := c.m.kind) (S₀ := c.short) (H₀ := c.long) (p := c.out)
      EdgeTypes.I a R α C U Y P (Clock.forecast (c := c) β X))
    (hin : ∀ e i, Clock.forecast (c := c) β X e i ∈ closedBall (β,E) (η/2))
    (hd : EdgeDrift (Clock.forecast (c := c) β X)
      (pureWeight c.m a R U c.short c.long c.out) V)
    (hr : Regular P EdgeTypes.I α L (closedBall (β,E) η))
    (he : ExternalSize P EdgeTypes.I μ L (closedBall (β,E) η))
    (hsign : ∀ s ≤ c.N, |sign s| = 1)
    (hf : FrequencyBox a R β B F D ω γ U c.short c.long)
    (h₄ : FourthBound a R α ε c.short)
    (hε : ε ∈ Set.Icc 0 1) (hsmall : D*ε ≤ 1)
    (hmargin : Damping.Arcs.boost D T * (Damping.Arcs.ceiling D * ε) ≤ 1) :
    let box := c.trial a R α μ H J E U K Y Z E₀
    ∀ (runs : box.box → Restore.Run), c.Passage a R β ω (fun i => Real.sqrt β * γ (ω i))
      sign (fun _ => T) τ w speed (fun t : box.box => t.val) runs →
      (∀ j, box.E₀ j + box.energyRad j ≤ D) →
      ∀ (t : box.box) (Q : Set (ℝ × ℝ)) (G : Guide Label Q),
      (∀ s ≤ c.N, 0 ≤ c.margin β t.val s) →
      (∀ j < c.N, G.AtStep (runTrace c β ω γ (runs t)) a R D A T m U c.short c.long c.out c.N j) →
      (∀ j < c.N, N⁻¹ ≤ G.center j - G.width j) →
      (∀ (e : Fin (M+1)) (i k : c.Time e), k.val = i.val+1 →
        G.deviation (c.stamp e i) ≤ ‖t.val.1 e i - target c β sign t.val P e i‖ ∧
        G.targetError (c.stamp e i) ≤ ‖t.val.1 e k - target c β sign t.val P e k‖) →
      (∀ j, j+1 = c.N → G.arrive j = G.source j ∧ G.source (j+1) = G.source j) →
      Trial (runTrace c β ω γ (runs t)) G a R B F D T m A N ε κ U c.short c.long c.out c.N := by
  intro box runs hpass hE t Q G hv hg ht hdata hfinal
  have hv' := valid_of_passage (box := box) hpass hf h₄ c.trial_anchored
    (fun _ _ => rfl) (fun _ hj => hsign _ hj.le) hE hε hsmall hmargin t (fun _ hj => hv _ hj.le)
  refine trial_of_steps hv' hg ht ?_
  exact (tame_of_steps (Y := t.val.1) (Y₀ := target c β sign t.val P)
    (hpass.launch t) hg h.ready.toSchedule hdata hfinal).trans
    (h.all (t := t) hp hx hm hin hd hr he hsign hv).2.2

end Kirchhoff.Unified.Stage.Bootstrap
