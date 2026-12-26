module

public import Weights.Inverse
public import Weights.InverseBands
public import Kirchhoff.Cascade.TrialEdgeData

@[expose] public section

/-!
# Weighted inverse along arbitrary prefixes of the signed itinerary

The selected profiles are used on a prefix of M individual edges.
Neither this restriction nor the two independent lengths at each
edge requires M to be a multiple of four.
-/

noncomputable section

namespace Kirchhoff.Weights.Inverse

open Cascade.UniformInverse
open Cascade.Trial.Active (Periods Profiles)
open Cascade.MarkedFrames (frames markFrame)

section General

variable {K : Type*} {S : K → Type*} [∀ k, Fintype (S k)]
    {A : ∀ k, ℤ → Operator (S k)} {P Q : Periods S} {a μ : ℝ}

/-- Solution statement for the actual product-dependent boundary
conditions. All constants are chosen before specifying the weights,
products, data and trial parameter space. -/
def BandEstimate {M : ℕ} (m : Layout K (Fin M)) (I : ∀ k, S k)
    (A : ∀ k, ℤ → Operator (S k)) (P Q : Periods S) (a α κ C : ℝ) : Prop :=
  ∀ w, ItineraryWeight m w (Real.exp α) (a * Real.exp α) →
  ∀ (W : Type) [TopologicalSpace W] (T : W → Bands m S) (g : W → Fin M → Plane)
    (d : W → m.Ends S) (r : W → m.States S) (N : W → ℝ),
    Continuous T → Continuous g → Continuous d → Continuous r →
    (∀ t, BandsClose m P Q (T t) κ) →
    (∀ t, 0 ≤ N t) → (∀ t, JumpBound m w (g t) (N t)) →
    (∀ t, EndBound m I α w (d t) (N t)) →
    (∀ t, StepBound m I α w (r t) (N t)) →
    ∃ u : W → m.States S, Continuous u ∧ ∀ t,
      Equations m I A (endForms m P Q (T t)) (g t) (d t) (r t) (u t) ∧
      NodeBound m I α w (u t) (C * N t) ∧
      ∀ z, Equations m I A (endForms m P Q (T t)) (g t) (d t) (r t) z → z = u t

/-- The common marked frames can be chosen once for all partial edges. -/
theorem band_inverse [Finite K] (I : ∀ k, S k) (ha : 1 ≤ a) (hμ : 0 < μ)
    (h : Profiles A P Q μ) :
    ∃ κ : ℝ, 0 < κ ∧ ∃ n : ℕ, ∃ C : ℝ, 0 < C ∧
      ∀ (M : ℕ) (m : Layout K (Fin M)), m.Long n →
        (∀ e f : Fin M, f.val = e.val+1 →
          Q (m.kind e) (I (m.kind e)) = P (m.kind f) (I (m.kind f))) →
        BandEstimate m I A P Q a (μ/4) κ C := by
  have hα : 0 ≤ μ/4 := by positivity
  have hG := one_le_mul_of_one_le_of_one_le ha (Real.one_le_exp_iff.mpr hα)
  obtain ⟨κ,hκ,n,C,hC,hs⟩ := localized_linear_inverse I (frames P) (frames Q) A
    hα (show μ/4+μ/4 < μ by linarith) hG h.kernel h.left h.right
  refine ⟨κ,hκ,n,C,hC,?_⟩
  intro M m hm hshared w hw W _ T g d r N hT hg hd hr hclose
  exact hs M m hm (fun e f hf => congrArg markFrame (hshared e f hf)) w hw W
    (fun t => endForms m P Q (T t)) g d r N
    (endForms_continuous hT hclose h.hyper_left h.hyper_right) hg hd hr
    (fun t => (hclose t).lines h.hyper_left h.hyper_right)

end General

section Signed

open Cascade.EdgeTypes Cascade.EdgeSampling Cascade.Factors

variable {p M : ℕ} [NeZero p] {σ : Type*}
  {β E a f g D m v ρ R₀ μ : ℝ}
  {b : Values p} {tag : ℕ → σ} {c : Cuts p σ} {x : Points p σ}
  {z z' : Marks p σ} {ν B₀ H₀ : K p σ → ℝ}
  {U : ℕ → Cascade.PassiveRoute.Piece} {P Q : Periods (S (p := p) (σ := σ))}

/-- A prefix with the inherited residue and reflection schedule. -/
def itinerary (p : ℕ) [NeZero p] (tag : ℕ → σ) (l r : Fin M → ℕ) :
    Layout (K p σ) (Fin M) :=
  ⟨fun e => atIndex p tag e.val,l,r⟩

theorem signed_inverse [Finite σ] (ha : 1 ≤ a) (hμ : 0 < μ)
    (h : Family β E a f g D m v ρ R₀ μ b tag c x z z' ν B₀ H₀ U P Q) :
    ∃ κ : ℝ, 0 < κ ∧ ∃ n : ℕ, ∃ C : ℝ, 0 < C ∧
      ∀ (M : ℕ) (l r : Fin M → ℕ), (∀ e, n ≤ l e ∧ n ≤ r e) →
        BandEstimate (itinerary p tag l r) I (derivatives β E a f g b c x)
          P Q a (μ/4) κ C := by
  obtain ⟨κ,hκ,n,C,hC,hs⟩ := band_inverse I ha hμ h.profiles
  refine ⟨κ,hκ,n,C,hC,fun M l r hlong => hs M _ hlong ?_⟩
  intro e f hf
  let i : Cascade.Wiring.Edge M := ⟨e.val,by omega⟩
  let j : Cascade.Wiring.Edge M := ⟨f.val,by omega⟩
  exact (h.geometry M (fun _ => 0)).shared i j hf

end Signed
end Kirchhoff.Weights.Inverse
