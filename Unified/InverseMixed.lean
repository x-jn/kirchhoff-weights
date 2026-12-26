module

public import Unified.ArcLemma
public import Unified.ArcObserved

@[expose] public section

/-!
# The fixed-passive mixed difference on an old edge

The old actual output is rerun with the new active input only.
A second comparison varies the passive data and total energy at
fixed active input. The homogeneous estimate always uses the
operator on the retained pair, even at zero amplitude.
-/

noncomputable section
namespace Kirchhoff.Unified.Arc

open Cascade.UniformInverse Weights.Inverse Damping.Arcs Filter
open scoped Topology

variable {β E E' E'' H T m ν u a K C ψ ε r σ τ κ t s t' s' B₀ w₀ M₀ : ℝ}

/-- The two inequalities involve only the chosen chart radius. -/
structure Precision (β E H T m ν C ψ ε : ℝ) : Prop where
  ordinary : C * (3*ψ) ≤ ε
  exterior : |externalLip (ceiling H) T ν * referenceSize β E m H T| * (3*ψ) ≤ ε

theorem precision_small (β E H T m ν C : ℝ) (hε : 0 < ε) :
    ∀ᶠ ψ in 𝓝 (0:ℝ), Precision β E H T m ν C ψ ε := by
  have h (q : ℝ) : ∀ᶠ ψ in 𝓝 (0:ℝ), q * (3*ψ) ≤ ε := by
    have hc : Continuous (fun ψ : ℝ => q * (3*ψ)) := by fun_prop
    exact hc.continuousAt.eventually (ge_mem_nhds (by simpa using hε))
  filter_upwards [h C, h (|externalLip (ceiling H) T ν * referenceSize β E m H T|)]
    with ψ hp hq
  exact ⟨hp,hq⟩


variable {ι J : Type} [DecidableEq ι] [Fintype J] {A B : Finset ι}
    {i l : A} {α ω : J → A} {χ : Space J → Modal.Mark.Chart ↥A}
    {weights : J → ℝ} {z Z : Space J} {b : Modal.Mark.Chart ↥A}
    {W L ρ d η : ι → ℝ} {P Q P' Q' x v y w X V Y U f g f' g' : ι → ℝ → ℝ}
    {F : Space J → Space J} {M : J → Space J → Transfer}

theorem Uniform.observed (h : Uniform β E H T m ν u a K C ψ)
    (ho : Precision β E H T m ν C ψ ε)
    (hslots : Slots i α ω χ weights)
    (p : Input B A β E E' H T m ν u a ψ r σ τ κ W L ρ d η P Q f g i l (χ z) b)
    (p' : Input B A β E E' H T m ν u a ψ r σ τ κ W L ρ d η P Q f g i l (χ Z) b)
    (q : StoppedAt B A β H T r E E' σ τ u κ ν W ρ d η P Q x v y w i l (χ z) t s)

    (q' : StoppedAt B A β H T r E E' σ τ u κ ν W ρ d η P Q X V Y U i l (χ Z) t' s')
    (hf : F z = readSlots ω (sample A y w s))
    (hf' : F Z = readSlots ω (sample A Y U s'))
    (hm : ∀ j, weights j < 1 → M j z = Oop 0 (curve A β T y) (η (α j).val) s)
    (hm' : ∀ j, weights j < 1 → M j Z = Oop 0 (curve A β T Y) (η (α j).val) s') :
    Observed F M weights z Z (readSlots ω (sample A x v t)) (readSlots ω (sample A X V t')) ε := by
  have he := p.near.input p.band.lower p.band.window.scale h.radius.one
  refine hslots.observed p.band (p.slice h) q q' (p.margin h) (p'.margin h) hf hf' hm hm'
    (p.near.mixed p.band h.radius) ?_ ?_
  · exact (mul_le_mul h.bound.differential he.2 he.1 (zero_le_one.trans h.bound.one)).trans
      ho.ordinary
  · rw [← mul_assoc]
    exact (mul_le_mul (le_abs_self _) he.2 he.1 (abs_nonneg _)).trans ho.exterior


def moveCost (H T m ν : ℝ) :=
  max |outputLip H T m ν| |originalLip H T m ν * H|

theorem Uniform.pair (h : Uniform β E H T m ν u a K C ψ)
    (hslots : Slots i α ω χ weights)
    (p : Input B A β E E' H T m ν u a ψ r σ τ κ W L ρ d η P Q f g i l (χ Z) b)
    (p' : Input B A β E E'' H T m ν u a ψ r σ τ κ W L ρ d η P' Q' f' g' i l (χ Z) b)
    (q : StoppedAt B A β H T r E E' σ τ u κ ν W ρ d η P Q x v y w i l (χ Z) t s)
    (q' : StoppedAt B A β H T r E E'' σ τ u κ ν W ρ d η P' Q' X V Y U i l (χ Z) t' s')
    (hw : 0 ≤ w₀)
    (hc : |E'-E''| ≤ M₀ * w₀)
    (hd : distance B L P Q P' Q' ≤ w₀)
    (hb : moveCost H T m ν * (M₀+1) ≤ B₀) :
    ObservedPair weights Z (readSlots ω (sample A x v t))
      (readSlots ω (sample A X V t')) (w₀ * B₀) := by
  have he : 0 ≤ |E'-E''| + distance B L P Q P' Q' :=
    add_nonneg (abs_nonneg _) (distance_nonneg
      (fun j hj => p.band.weight.nonneg j (Finset.subset_union_left hj)) _ _ _ _)

  have h₀ : 0 ≤ moveCost H T m ν := (abs_nonneg _).trans (le_max_left ..)
  have h₁ : |E'-E''| + distance B L P Q P' Q' ≤ (M₀+1) * w₀ :=
    (add_le_add hc hd).trans_eq (by ring)
  have h₂ (x : ℝ) (hx : x ≤ moveCost H T m ν) :
      x * (|E'-E''| + distance B L P Q P' Q') ≤ w₀ * B₀ := by
    rw [mul_comm w₀]
    exact (mul_le_mul hx h₁ he h₀).trans ((mul_assoc ..).symm.trans_le
      (mul_le_mul_of_nonneg_right hb hw))
  exact hslots.actual_pair p.band (p.slice h) (p'.slice h) q q' (p.margin h)
    (h₂ _ ((le_abs_self _).trans (le_max_left ..)))
    (h₂ _ ((le_abs_self _).trans (le_max_right ..)))

end Kirchhoff.Unified.Arc
