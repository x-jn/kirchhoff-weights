module

public import Kirchhoff.Analysis.FarBlowup
public import Kirchhoff.Cascade.FarRoute
public import Kirchhoff.Cascade.PhysicalSelection

@[expose] public section

set_option linter.concreteInstances false

/-!
# The blow-up criterion for a fixed family of physical cuts

The branch used for the exclusions is carried throughout the selection.
Its initial state in the three ambient modes and its two lists of crossing
times define the reference cells on the route. Changes of sign on the
marked states leave those scalar coefficients unchanged.
-/

noncomputable section

namespace Kirchhoff.Cascade.Far

open Set Filter Factors MarkTemplates PassiveRoute
open scoped Topology

variable {β E a α κ f g lo hi u : ℝ} {K q : ℕ} [NeZero q]
  {U : Set EdgeData} {V : Set Key} {y : Key → Pair} {T : Key → ℝ}
  {σ : Type*} {z : σ → EdgeData → Modal.State (Fin 3)} {left right : σ → EdgeData → ℕ → ℝ} {b : Values q}

/-- The prescribed cut on each of the four phases, padded by zero on a
planar connection when written in three-mode coordinates. -/
abbrev itinerary (a f g β : ℝ) (b : Values q) (y : Key → Pair) (T : Key → ℝ)
    (z : σ → EdgeData → Modal.State (Fin 3)) (left right : σ → EdgeData → ℕ → ℝ) (tag : ℕ → σ) :=
  route a f g b (sequence
    (pieces a β y T z left right)
    a f g b tag)

/-- Selection for the given cut, including the common signed marked
states on both sides of every middle. -/
abbrev Chosen [Kirchhoff.Cascade.Growth] (a f g α κ β E lo hi : ℝ) (K : ℕ) (b : Values q)
    (y : Key → Pair) (T : Key → ℝ) (z : σ → EdgeData → Modal.State (Fin 3))
    (left right : σ → EdgeData → ℕ → ℝ) :=
  MarkTemplates.Selected a f g α κ β E lo hi K b y T
    z left right

/-- No further global estimates are needed once the reference sections and
their active solve have been realized on the chosen physical profiles. -/
theorem Width.physical [Kirchhoff.Cascade.Growth] [Speed a] (h : Width β E a α κ (f * lo) (g * hi) u K)
    (hβ : β ∈ Ioc 0 (1/2)) (hE : E ∈ Ioc 0 1)
    (ha : 1 < a) (hα : 0 < α) (hκ : 0 < κ) (hk : κ = Real.log a / 3)
    (hL : 0 < f * lo) (hU : 0 < g * hi)
    (tag : ℕ → σ) (hb : Chosen a f g α κ β E lo hi K b y T z left right)
    (hs : RouteInput β E a α κ (f * lo) (g * hi) u K
      (itinerary a f g β b y T z left right tag) (Factors.Ω a f g b)) :
    GevreyStrengthened β E := by
  have hΩ := hb.2.2.2.1
  obtain ⟨_,hp,hw,_⟩ := hb.2.2.2.2.2 tag
  exact h.strengthened hβ hE ha hα hκ hk hL hU hΩ hp hw
    (hs.sections hβ.1.le hE.1.le ha.le hα.le hκ hk hL hU hΩ)

/-- The upper duration and two exponents are fixed on the original box.
The local constants internal to `RouteInput` can still depend on the
selected factors and width. -/
def PhysicalInputs [Kirchhoff.Cascade.Growth] (a f g β E : ℝ) (U : Set EdgeData) (V : Set Key)
    (y : Key → Pair) (T : Key → ℝ) (z : σ → EdgeData → Modal.State (Fin 3))
    (left right : σ → EdgeData → ℕ → ℝ) : Prop :=
  ∀ lo hi : ℝ, 0 < lo → lo < 1 → 1 < hi →
    ∀ S : Set EdgeData, IsCompact S → S ⊆ U → (∀ d, MapsTo (key a d) S V) →
      (∀ (q : ℕ) [NeZero q], ∀ b : Values q, b ∈ box lo hi →
        ∀ i, edgeData a f g b i ∈ S) →
      ∃ u α κ : ℝ, 0 < u ∧ 0 < α ∧ 0 < κ ∧ κ = Real.log a / 3 ∧
        ∀ᶠ K : ℕ in atTop, 0 < K → ∀ (q : ℕ) [NeZero q], 2 * K + 6 < q →
          ∀ b : Values q, Chosen a f g α κ β E lo hi K b y T z left right →
          ∃ tag : ℕ → σ, RouteInput β E a α κ (f * lo) (g * hi) u K
            (itinerary a f g β b y T z left right tag) (Factors.Ω a f g b)

/-- Choose the box, width and periodic factors on the given physical cuts.
The terminal limit and all estimates are taken on this same choice. -/
theorem physical_blowup [Kirchhoff.Cascade.Growth] [Speed a] [Finite σ]
    (hβ : β ∈ Ioc 0 (1/2)) (hE : E ∈ Ioc 0 1)
    (ha : 1 < a) (hf : 0 < f) (hfg : f < g)
    (hU : ∀ r : Fin 4, Profile.template a f g r ⁻¹' U ∈ 𝓝 (fun _ => 1))
    (hV : ∀ r : Fin 4, V ∈ 𝓝 (key a false (Profile.nominal a f g r)))
    (hy : ContinuousOn y V) (hT : ContinuousOn T V)
    (hpos : ∀ k ∈ V, 0 < T k) (hsec : ∀ k ∈ V, y k ∈ Modal.Mark.sectionSet β E 0)
    (hret : ∀ k ∈ V, Modal.flow β k.2 (y k) (T k) = y k)
    (hz : ∀ s, ContinuousOn (z s) U)
    (htails : ∀ s e, e ∈ U → HasTails a β y T e (z s e) (left s e) (right s e) ∧
      SignLifts.Oriented β e (z s e) (left s e) (right s e))
    (hin : PhysicalInputs a f g β E U V y T z left right) :
    GevreyStrengthened β E := by
  obtain ⟨lo,hi,hlo,hl,hh,S,hc,hs,hkeys,hbox⟩ :=
    compact_box (zero_lt_one.trans ha) f g hU hV
  obtain ⟨u,α,κ,hu,hα,hκ,hk,hinputs⟩ := hin lo hi hlo hl hh S hc hs hkeys hbox
  have hL := mul_pos hf hlo
  have hH := mul_pos (hf.trans hfg) (zero_lt_one.trans hh)
  obtain ⟨K,hK,hact⟩ := ((eventually_width E hβ.1 hu ha hα hκ hk hL hH).and hinputs).exists
  let : NeZero (2 * K + 7) := ⟨(Parameters.period K).2.ne'⟩
  obtain ⟨b,hb⟩ := select_box (w := z) (L := left) (R := right)
    (Parameters.period K).1 ha hα hκ hk hβ.1 hE.1 hf hfg hlo
    (hl.trans hh) (hbox _) hkeys hy hT hpos hsec hret (fun s => (hz s).mono hs)
    (fun s i b hb' => htails s _ (hs (hbox _ b hb' i)))
  obtain ⟨tag, hactive⟩ := hact hK.positive _ (Parameters.period K).1 b hb
  exact hK.physical hβ hE ha hα hκ hk hL hH tag hb hactive

end Kirchhoff.Cascade.Far
