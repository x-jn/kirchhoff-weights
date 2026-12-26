module

public import Kirchhoff.Gevrey.ArcStabilityPair

@[expose] public section

/-!
# Uniform stability across cutoffs and along consecutive returns

A single Lipschitz constant controls coefficient and time differences.
Given any target accuracy, sufficiently late initial generations guarantee
the corresponding small bound on the mixed differences of returned slots
and stopping times. Both estimates use the actual nonlinear flow.
-/

noncomputable section
namespace Kirchhoff.Gevrey.ArcStability

open Cascade Trial Filter Set

variable {B : Box} {K J : ℕ} {p : Pattern B K} {o o' : Orbit p}
  {s t : Node o.N o.w} {s' t' : Node o'.N o'.w}
  {ε ζ D δ L : ℝ}

theorem step_result (a : Accuracy B L δ ε ζ) (b : ScaleBounds B ε ζ J)
    (hJ : o.J = J) (hJ' : o'.J = J) (hR : o.R = o'.R)
    (h : Step s t) (h' : Step s' t')
    (he : edge s = edge s') (hc : chart s = chart s') (ht : chart t = chart t')
    (hD : 0 ≤ D) (hd : ActiveDiff o o' s s' D)
    (hf : Duhamel.Comparison B.β B.E B.D ζ D o.ω o'.ω o.σ o'.σ o.x o'.x s s')
    (hL : |p.nominal o.x s - p.nominal o'.x s'| ≤ L * D) :
    Result o o' s t s' t' (factor B L) δ D := by
  have b₁ : ScaleBounds B ε ζ o.J := hJ.symm ▸ b
  have b₂ : ScaleBounds B ε ζ o'.J := hJ'.symm ▸ b
  exact (joint a b₁ b₂ hR he hc hD hd hf).result a hD h h' ht
    (crossing o h b₁) (crossing o' h' b₂) hL

/-- The active coefficient comparison does not need a target section or
a comparison of the nominal times. -/
theorem coefficient_stability (p : Pattern B K) :
    ∃ C > 0, ∀ᶠ J : ℕ in atTop, ∀ o o' : Orbit p,
      o.J = J → o'.J = J → o.R = o'.R →
      ∀ (s : Node o.N o.w) (s' : Node o'.N o'.w),
      edge s = edge s' → chart s = chart s' → ∀ D : ℝ, 0 ≤ D →
      ActiveDiff o o' s s' D → Duhamel.PassiveDiff o o' s s' D →
      ∀ u ∈ Icc 0 B.D, |Modal.coeff B.β (o.arc s u) - Modal.coeff B.β (o'.arc s' u)| ≤
        C * D := by
  obtain ⟨ε,ζ,a⟩ := accuracy_exists B 0 zero_lt_one
  refine ⟨factor B 0, factor_pos B 0, ?_⟩
  filter_upwards [a.scales, Duhamel.eventually_paired p a.passive_pos] with J b hf
  intro o o' hJ hJ' hR s s' he hc D hD hd hp
  have b₁ : ScaleBounds B ε ζ o.J := hJ.symm ▸ b
  have b₂ : ScaleBounds B ε ζ o'.J := hJ'.symm ▸ b
  exact (joint a b₁ b₂ hR he hc hD hd (hf o o' hJ hJ' hR s s' he D hD hp)).coeff a hD


/-- The same constant applies to all trial pairs and to adjacent returns.
The choices of cutoff, steps, and the difference bound D come last. -/
theorem uniform_stability (p : Pattern B K) (L : ℝ) :
    ∃ C > 0, ∀ δ : ℝ, 0 < δ → ∀ᶠ J : ℕ in atTop,
      Stable p L C δ J ∧ Adjacent p L C δ J := by
  refine ⟨factor B L, factor_pos B L, ?_⟩
  intro δ hδ
  obtain ⟨ε,ζ,a⟩ := accuracy_exists B L hδ
  filter_upwards [a.scales, Duhamel.eventually_paired p a.passive_pos,
    Duhamel.eventually_consecutive p a.passive_pos] with J b hf hg
  constructor
  · intro o o' hJ hJ' hR s t s' t' h h' he hc ht D hD hd hp hL
    exact step_result a b hJ hJ' hR h h' he hc ht hD hd (hf o o' hJ hJ' hR s s' he D hD hp) hL
  · intro o hJ s t u h h' hc ht D hD hp hd hL
    have hd' : ActiveDiff o o s t D := by
      intro i i' hi ha
      rw [← Subtype.ext hi]
      exact hd i ha
    exact step_result a b hJ hJ rfl h h' h.1 hc ht hD hd'
      ((hg o hJ s t h).mono a.passive_pos.le hp) hL

theorem orbit_stability (p : Pattern B K) (L : ℝ) :
    ∃ C > 0, ∀ δ : ℝ, 0 < δ → ∀ᶠ J : ℕ in atTop, Stable p L C δ J := by
  obtain ⟨C,hC,h⟩ := uniform_stability p L
  exact ⟨C,hC,fun δ hδ => (h δ hδ).mono fun _ hj => hj.1⟩

theorem adjacent_stability (p : Pattern B K) (L : ℝ) :
    ∃ C > 0, ∀ δ : ℝ, 0 < δ → ∀ᶠ J : ℕ in atTop, Adjacent p L C δ J := by
  obtain ⟨C,hC,h⟩ := uniform_stability p L
  exact ⟨C,hC,fun δ hδ => (h δ hδ).mono fun _ hj => hj.2⟩

#print axioms coefficient_stability
#print axioms uniform_stability
#print axioms orbit_stability
#print axioms adjacent_stability

end Kirchhoff.Gevrey.ArcStability
