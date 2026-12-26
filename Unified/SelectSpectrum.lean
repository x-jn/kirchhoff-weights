module

public import Unified.SelectReady
public import Weights.FactorsSpectrum

@[expose] public section

/-!
# A single threshold for rounding and spectral windows

The prescribed integer frequencies and all choices inside the
disjoint windows use the same displacement allowance. The selector
can be applied separately to each resulting array, with the same
phase and budget constants. The selected count is allowed to depend
on the array and the old state.
-/

noncomputable section
namespace Kirchhoff.Unified.Select

open Slow Slow.Chain Slow.Chain.Pattern Cascade Certificate.Symbolic
open Cascade.Factors Filter Set
open Weights (RelativelyDense)
open Weights.CutReference (MovingMarks Four)
open Weights.Coupled Weights.Phase
open Damping.Waits (ups short long tail)

variable {a lo hi μ ρ τ A W J F C : ℝ} {K p k : ℕ} [NeZero p]
    {z : Param p} {γ φ : ℝ → ℝ} {S : Set ℝ}

/-- Every reading belongs to the displacement allowance in the
last field. This includes each centre, the independent choices of
nearby spectral points and the integer string. -/
structure Readings (S : Set ℝ) (γ φ : ℝ → ℝ) (a R A F C : ℝ)
    (k : ℕ) (z : Param p) : Prop where
  centres : ∃ w : Label → ℝ, Function.Injective w ∧
    (∀ i, w i ∈ S ∧ |w i - R * Ω a 1 (18/5) (factors z) i| ≤ C) ∧
    Pairwise (fun i j => Disjoint (Icc (w i - 1) (w i + 1)) (Icc (w j - 1) (w j + 1))) ∧
    ∀ ω : Label → ℝ, (∀ i, |ω i - w i| ≤ 1) →
      ∀ i, |ω i - R * Ω a 1 (18/5) (factors z) i| ≤ C+1
  string : ∀ N : ℕ, (N : ℝ) = R → ∃ e : Label ↪ ℕ,
    (∀ i, e i = Frequencies.index N (Ω a 1 (18/5) (factors z)) i) ∧
    (∀ i, Kirchhoff.freq (e i) = (Frequencies.ω N (Ω a 1 (18/5) (factors z)) i : ℝ)) ∧
    ∀ i, |Kirchhoff.freq (e i) - R * Ω a 1 (18/5) (factors z) i| ≤ C+1
  every : ∀ ω : Label → ℝ, (∀ i, |ω i - R * Ω a 1 (18/5) (factors z) i| ≤ C+1) →
    Function.Injective ω ∧ ReadingBounds γ φ a R A F k ω

theorem WindowBounds.readings {σ : Type*} {L : PassiveRoute.Family σ}
    (h : WindowBounds γ φ a 1 (18/5) lo hi A F k)
    (hz : Chosen L a 1 (18/5) lo hi K z) (hS : RelativelyDense S) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ R : ℝ in atTop,
      1 ≤ R ∧ Readings S γ φ a R A F C k z := by
  obtain ⟨C,hC,hs⟩ := hz.spectral hS
  obtain ⟨N₀,h₀⟩ := eventually_atTop.mp hz.admissible
  refine ⟨C,hC,?_⟩
  filter_upwards [hs,h (C+1),hz.displaced (show 0 ≤ C+1 by positivity),
    eventually_ge_atTop (N₀:ℝ)] with R hs hR hd hN
  obtain ⟨w,hi,hw,_,hh⟩ := hs
  refine ⟨hR.1,⟨w,hi,hw,(hh (fun _ => 1) (fun _ => le_rfl)).1,?_⟩,?_,?_⟩
  · intro ω hω i
    exact (abs_sub_le _ (w i) _).trans
      ((add_le_add (hω i) (hw i).2).trans_eq (add_comm _ _))
  · intro N he
    subst R
    have hn := h₀ N (by exact_mod_cast hN)
    refine ⟨hn.embedding,fun _ => rfl,hn.freq_embedding,?_⟩
    intro i
    rw [hn.freq_embedding]
    exact (hn.rounding i).trans (by linarith only [hC])
  intro ω hω
  exact ⟨(hd ω hω).1,hR.2 p _ hz.box_mem ω ω hω
    (fun i => by rw [sub_self,abs_zero]; exact zero_le_one)⟩

variable {w : AllRows} {ε : ℝ} {D₀ : Paired w ε} {M : Marks w ε D₀.endpoints}
    {P : CutAssembly.System (dilation ε) 1 (18/5) (1/2000) (1001/2000) M.y M.T}
    {m : MovingMarks (1/2000) (1001/2000) M.B M.V M.y M.T} {X : Four m P}
    {G : (M.B 0).Family} {Q : Set Physical}

theorem Usable.realized
    (h : Usable X K z γ φ A F W J μ ρ τ k)
    (hc : ChainChoice P X G Q lo hi μ K z)
    (hw : WindowBounds γ φ (dilation ε) 1 (18/5) lo hi A F k) :
    let a := dilation ε
    ∃ b : Levels, Supports (itinerary P (factors z)) K (models X) (targetModels X)
      (1/2000,1001/2000) a 1 (18/5) (factors z) b ∧
      ∀ θ σ : ℝ, 0 < θ → 0 < σ →
      ∃ δ ν : ℝ, 0 < δ ∧ 0 < ν ∧ ν ≤ σ ∧
      ∀ S : Set ℝ, RelativelyDense S →
      ∃ C : ℝ, 0 < C ∧
      ∀ (Z Y : ℝ) (q : Stage.Passive.Constants), 0 ≤ Z → 0 ≤ Y →
      ∃ R₀ : ℝ, 1 ≤ R₀ ∧ ∀ R ≥ R₀,
        Readings S γ φ a R A F C k z ∧
        Known X K z b θ μ δ ν (μ/4) (C+1) Z R
          (ups γ R a A) (short γ R a A) (long γ φ (tail γ φ) R a A k)
          A F W J Y q ρ τ γ := by
  intro a
  obtain ⟨b,hb,hr⟩ := h
  refine ⟨b,hb,?_⟩
  intro θ σ hθ hσ
  obtain ⟨δ,ν,hδ,hν,hsmall,hh⟩ := hr θ σ hθ hσ
  refine ⟨δ,ν,hδ,hν,hsmall,?_⟩
  intro S hS
  obtain ⟨C,hC,hread⟩ := hw.readings hc.chosen hS
  refine ⟨C,hC,?_⟩
  intro Z Y q hZ hY
  obtain ⟨R₁,h₁⟩ := eventually_atTop.mp hread
  obtain ⟨R₂,_,h₂⟩ := hh (C+1) Z Y q (by positivity) hZ hY
  exact ⟨max R₁ R₂,(h₁ R₁ le_rfl).1.trans (le_max_left ..),fun R hR =>
    ⟨(h₁ R ((le_max_left ..).trans hR)).2,h₂ R ((le_max_right ..).trans hR)⟩⟩

end Kirchhoff.Unified.Select
