module

public import Weights.PhaseCertified

@[expose] public section

/-!
# Choosing the numerical bounds before the width and the array

The measured bound N precedes the rate. The upper bound Z and the
transfer exponent precede K. The period follows K and the selected
array follows the period. This order leaves all of the auxiliary
choices independent of the eventual frequency scale.
-/

noncomputable section
namespace Kirchhoff.Weights.Phase.Atomic

open Cascade Cascade.Factors Coupled Unified Unified.Select Filter Set
open Damping.Clusters Damping
open Damping.Waits (ups short long)
open scoped Topology

variable {γ φ : ℝ → ℝ} {s : Certified γ φ} {N Z ρ μ : ℝ}
    {p K : ℕ} [NeZero p] {z : Param p}

def CorrectAt (s : Certified γ φ) (Z N μ : ℝ) (K : ℕ) (z : Param p)
    (b : Levels) (θ δ ν B Y : ℝ) (q : Stage.Passive.Constants) (d T R : ℝ) : Prop :=
  ∀ c : Label → ℝ, (∀ i, |c i - R * Ω s.a 1 (18/5) (factors z) i| ≤ 1) →
    History.Continues Bool p s.X K z b θ μ δ ν (μ/4) B Z N Y s.δ d T R
      (ups γ R s.a s.A) (short γ R s.a s.A)
      (long γ φ (Damping.Waits.tail γ φ) R s.a s.A s.k) q γ c

def AfterSelection (s : Certified γ φ) (Z N μ : ℝ) (K : ℕ) (z : Param p) : Prop :=
  ∀ b : Levels, Supports (itinerary s.P (factors z)) K (models s.X) (targetModels s.X)
    (1/2000,1001/2000) s.a 1 (18/5) (factors z) b →
  ∃ θ σ : ℝ, 0 < θ ∧ 0 < σ ∧
    ∀ δ ν : ℝ, 0 < δ → 0 < ν → ν ≤ σ →
    ∃ (B Y : ℝ) (q : Stage.Passive.Constants) (d T : ℝ), 0 ≤ B ∧ 0 ≤ Y ∧ 0 < d ∧ 0 < T ∧
    ∀ᶠ R : ℝ in atTop, s.KnownAt Z N μ K z b θ δ ν B Y q R →
      CorrectAt s Z N μ K z b θ δ ν B Y q d T R

theorem after_selection (hz : s.Selected μ K z)
    (hμ : 0 < μ) (hme : Measured s.m s.a 1 (18/5) s.δ N)
    (hZ : Real.exp 1 ≤ Z) (hN : s.a ≤ N) (hNZ : N^2 ≤ Z)
    (hK : s.Width Z ρ μ K) (h : AfterSelection s Z N μ K z) :
    ∃ d T : ℝ, 0 < d ∧ 0 < T ∧ ∀ᶠ R : ℝ in atTop, SolverAt s μ K z d T R := by
  obtain ⟨b,hb,hr⟩ := hz.known hμ hme hZ hN hNZ hK
  obtain ⟨θ,σ,hθ,hσ,hh⟩ := h b hb
  obtain ⟨δ,ν,hδ,hν,hl,hh'⟩ := hr θ σ hθ hσ
  obtain ⟨B,Y,q,d,T,hB,hY,hd,hT,hc⟩ := hh δ ν hδ hν hl
  refine ⟨d,T,hd,hT,?_⟩
  filter_upwards [hh' B Y q hB hY,hc] with R hk hR
  exact ⟨b,θ,δ,ν,Z,N,B,Y,q,hk,hR hk⟩

theorem finite_steps
    (h : ∀ s : Certified γ φ, s.Available →
      ∃ᶠ N : ℝ in atTop, s.a ≤ N → Measured s.m s.a 1 (18/5) s.δ N →
      ∃ᶠ μ in 𝓝[>] (0:ℝ), 0 < μ → μ < s.δ →
      ∃ Z ρ : ℝ, Real.exp 1 ≤ Z ∧ N^2 ≤ Z ∧
      ∃ᶠ K : ℕ in atTop, s.Width Z ρ μ K →
      ∃ p : ℕ, ∃ _hp : NeZero p, 2*K+6 < p ∧
      ∀ z : Param p, s.Selected μ K z → AfterSelection s Z N μ K z) :
    FiniteSteps γ φ := by
  intro s hs
  obtain ⟨N,hu,hN,hme⟩ := ((h s hs).and_eventually s.measured).exists
  obtain ⟨μ,hμ',hμ,hμδ,hwidth⟩ := ((hu hN hme).and_eventually hs).exists
  obtain ⟨Z,ρ,hZ,hNZ,hK⟩ := hμ' hμ hμδ
  obtain ⟨K,huse,hw,hz⟩ :=
    (hK.and_eventually (hwidth Z ρ ((Real.exp_pos 1).trans_le hZ))).exists
  obtain ⟨p,hp,hp',hpre⟩ := huse hw
  obtain ⟨z,hsz⟩ := hz p hp'
  exact ⟨μ,hμ,K,p,hp,z,hsz,after_selection hsz hμ hme hZ hN hNZ hw (hpre z hsz)⟩

end Kirchhoff.Weights.Phase.Atomic
