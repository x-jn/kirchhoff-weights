module

public import Kirchhoff.Cascade.FarSections
public import Kirchhoff.Analysis.BandBlowup

@[expose] public section

set_option linter.concreteInstances false

/-!
# From local sections on the signed itinerary to a classical wave

We first fix the width using only the original frequency box, the upper
duration and the energy. A common waiting rule then controls the physical
band products. The initial index may increase after all local constants
and the tolerance for each boundary row have been fixed.
-/

noncomputable section

namespace Kirchhoff.Cascade.Far

open Parameters Set Filter BandLimit.Model

variable {β E a α κ L U u : ℝ} {K : ℕ} {Ω : Label → ℝ} {p : HalfStay.Route}

/-- Every contribution to the propagation estimates and to the comparison
of the actual trial rows comes from a single prepared route. -/
theorem Width.strengthened [Kirchhoff.Cascade.Growth] [Speed a] (h : Width β E a α κ L U u K)
    (hβ : β ∈ Ioc 0 (1/2)) (hE : E ∈ Ioc 0 1)
    (ha : 1 < a) (hα : 0 < α) (hκ : 0 < κ) (hk : κ = Real.log a / 3)
    (hL : 0 < L) (hU : 0 < U)
    (hΩ : ∀ i, L * a ^ i.1 ≤ Ω i ∧ Ω i ≤ U * a ^ i.1)
    (hp : PassiveRoute.Prepared p K) (hw : WithWaits a α κ β E Ω K p.model.U)
    (hs : Sections β E a α κ L U u K p Ω) :
    GevreyStrengthened β E := by
  obtain ⟨hfin,hap,hb⟩ := hp.realize
  apply hw.strengthened_of_band hβ hE ha hα hL hU hΩ rfl hfin hap hb
  intro γ B hγ _
  have hpos : 0 < γ ^ (2 * width K) / 2 := by
    have := hγ.pos
    positivity
  have hsmall : γ ^ (2 * width K) / 2 ≤ 2 := by
    linarith [pow_le_one₀ hγ.pos.le hγ.one (n := 2 * width K)]
  obtain ⟨ξ,l,hξ,hl,hlu,hsolve⟩ :=
    h.solve_sections hβ.1 hE.1.le ha hα hκ hk hL hU hΩ hp hs hpos hsmall
  refine ⟨11,ξ,l,u,le_rfl,hξ,hl,hlu,?_⟩
  filter_upwards [hsolve] with J hj S w hS had _ hwaits _ _ hband
  exact hj S hS had w hwaits B hband

open Factors PassiveRoute Function

variable {f g lo hi : ℝ} {q : ℕ} [NeZero q] {σ : Type*} [Finite σ]
  {y : MarkTemplates.Key → MarkTemplates.Pair} {T : MarkTemplates.Key → ℝ}
  {v : σ → Bool → Fin 2 → ℝ} {z : σ → EdgeData → Modal.State (Fin 3)}
  {left right : σ → EdgeData → ℕ → ℝ}

/-- For any admissible periodic perturbation one may choose the signed
itinerary after fixing the perturbed factors. This condition does not
involve the choice of an infinite waiting sequence or a matched solution. -/
def SignedSections [Kirchhoff.Cascade.Growth] (β E a α κ f g lo hi u : ℝ) (K q : ℕ) [NeZero q]
    (F : Family σ) : Prop :=
  ∀ b : Values q, b ∈ box lo hi → Avoids F a f g b K →
    Injective (Factors.Ω a f g b) →
    (∀ i : Label, f * lo * a ^ i.1 ≤ Factors.Ω a f g b i ∧
      Factors.Ω a f g b i ≤ g * hi * a ^ i.1) →
    ∃ tag : ℕ → σ, Sections β E a α κ (f * lo) (g * hi) u K
      (route a f g b (sequence F a f g b tag)) (Factors.Ω a f g b)

/-- Choose the periodic factors and the signs, followed by one chronology
of waiting counts for every truncation of the route. -/
theorem Width.marked [Kirchhoff.Cascade.Growth] [Speed a] (h : Width β E a α κ (f * lo) (g * hi) u K)
    (hβ : β ∈ Ioc 0 (1/2)) (hE : E ∈ Ioc 0 1)
    (ha : 1 < a) (hα : 0 < α) (hκ : 0 < κ) (hk : κ = Real.log a / 3)
    (hf : 0 < f) (hfg : f < g) (hlo : 0 < lo) (hhi : lo < hi)
    (hq : 2 * K + 6 < q) (hv : ∀ s d j, v s d j ^ 2 = 1)
    (hc : Continuation (MarkTemplates.family a β y T v z left right) q a f g lo hi)
    (hs : SignedSections β E a α κ f g lo hi u K q
      (MarkTemplates.family a β y T v z left right)) :
    GevreyStrengthened β E := by
  obtain ⟨b,hb,havoid,hij,hΩ,_,hroute⟩ := MarkTemplates.select z left right hq ha hα hκ hk
    hβ.1 hE.1 hf hfg hlo hhi hv hc
  obtain ⟨tag,hsec⟩ := hs b hb havoid hij hΩ
  obtain ⟨_,hp,hw⟩ := hroute tag
  exact h.strengthened hβ hE ha hα hκ hk (mul_pos hf hlo)
    (mul_pos (hf.trans hfg) (hlo.trans hhi)) hΩ hp hw hsec

/-- The width and the period of the independent perturbations are chosen
inside this result, using the coarse bounds only. The allowed thresholds
on the local estimates may depend on both choices. -/
theorem marked_blowup [Kirchhoff.Cascade.Growth] [Speed a]
    (hβ : β ∈ Ioc 0 (1/2)) (hE : E ∈ Ioc 0 1) (hu : 0 < u)
    (ha : 1 < a) (hα : 0 < α) (hκ : 0 < κ) (hk : κ = Real.log a / 3)
    (hf : 0 < f) (hfg : f < g) (hlo : 0 < lo) (hhi : lo < hi)
    (hv : ∀ s d j, v s d j ^ 2 = 1)
    (hc : ∀ (q : ℕ) [NeZero q],
      Continuation (MarkTemplates.family a β y T v z left right) q a f g lo hi)
    (hs : ∀ᶠ K : ℕ in atTop, 0 < K → ∀ (q : ℕ) [NeZero q], 2 * K + 6 < q →
      SignedSections β E a α κ f g lo hi u K q (MarkTemplates.family a β y T v z left right)) :
    GevreyStrengthened β E := by
  obtain ⟨K,hK,hsec⟩ := ((eventually_width E hβ.1 hu ha hα hκ hk (mul_pos hf hlo)
    (mul_pos (hf.trans hfg) (hlo.trans hhi))).and hs).exists
  let : NeZero (2 * K + 7) := ⟨(Parameters.period K).2.ne'⟩
  exact hK.marked hβ hE ha hα hκ hk hf hfg hlo hhi (Parameters.period K).1 hv
    (hc _) (hsec hK.positive _ (Parameters.period K).1)

end Kirchhoff.Cascade.Far
