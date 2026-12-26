module

public import Unified.InverseMixed

@[expose] public section

/-!
# Rerunning the old passive configuration with only the active variables changed

The new trial and the old solution are already stopped at their own
gates. The old solution is rerun only once, using the trial active data.
Both readings at the fixed reference parameter are identified at their
own hitting times.
-/

noncomputable section
namespace Kirchhoff.Unified.Arc

open Cascade.UniformInverse Weights.Inverse Damping.Arcs

variable {β E E' E'' H T m ν u a K C ψ ε r σ τ κ t s t' s' B₀ w₀ M₀ : ℝ}
    {ι J : Type} [DecidableEq ι] [Fintype J] {A B : Finset ι}
    {i l : A} {α ω : J → A} {χ : Space J → Modal.Mark.Chart ↥A}
    {weights : J → ℝ} {z Z : Space J} {b : Modal.Mark.Chart ↥A}
    {W L ρ d η : ι → ℝ} {P Q P' Q' x v y w X V Y U f g : ι → ℝ → ℝ}
    {F : Space J → Space J} {M : J → Space J → Transfer}

theorem Uniform.rerun (h : Uniform β E H T m ν u a K C ψ)
    (ho : Precision β E H T m ν C ψ ε)
    (hslots : Slots i α ω χ weights)
    (p : Input B A β E E' H T m ν u a ψ r σ τ κ W L ρ d η P Q f g i l (χ Z) b)
    (p' : Input B A β E E'' H T m ν u a ψ r σ τ κ W L ρ d η P' Q' f g i l (χ z) b)
    (p'' : Input B A β E E'' H T m ν u a ψ r σ τ κ W L ρ d η P' Q' f g i l (χ Z) b)
    (q : StoppedAt B A β H T r E E' σ τ u κ ν W ρ d η P Q x v y w i l (χ Z) t s)
    (q' : StoppedAt B A β H T r E E'' σ τ u κ ν W ρ d η P' Q' X V Y U i l (χ z) t' s')
    (hw : 0 ≤ w₀)
    (hc : |E'-E''| ≤ M₀ * w₀)
    (hd : distance B L P Q P' Q' ≤ w₀)
    (hb : moveCost H T m ν * (M₀+1) ≤ B₀)
    (hread : ∀ Z₀,
      Input B A β E E'' H T m ν u a ψ r σ τ κ W L ρ d η P' Q' f g i l (χ Z₀) b →
      ∀ y w S, Bounded A β H T 0 0 η 0 y w →
      sample A y w 0 = Damping.Arcs.start i σ β E (χ Z₀) →
      Hit T τ u κ ν (η l.val) (y l.val) (w l.val) S →
      F Z₀ = readSlots ω (sample A y w S) ∧
        ∀ j, weights j < 1 → M j Z₀ = Oop 0 (curve A β T y) (η (α j).val) S) :
    ∃ Z' : Space J,
      ObservedPair weights Z (readSlots ω (sample A x v t)) Z' (w₀*B₀) ∧
      Observed F M weights z Z (readSlots ω (sample A X V t')) Z' ε := by
  obtain ⟨x₀,v₀,y₀,w₁,Y₀,V₀,t₀,s₀,S₀,h₀⟩ := h.step p''
  have h₁ := hread z p' Y U s' q'.ideal q'.model q'.refHit
  have h₂ := hread Z p'' y₀ w₁ s₀ h₀.stopped.ideal h₀.stopped.model h₀.stopped.refHit
  exact ⟨_,h.pair hslots p p'' q h₀.stopped hw hc hd hb,
    h.observed ho hslots p' p'' q' h₀.stopped h₁.1 h₂.1 h₁.2 h₂.2⟩

end Kirchhoff.Unified.Arc
