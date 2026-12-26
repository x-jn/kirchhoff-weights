module

public import Weights.FactorsMean
public import Weights.FactorsScale
public import Weights.FactorsPreparation

@[expose] public section

/-!
# Frequency selection and the long-mark identity

This statement uses only a previously fixed factor box and the local
return chart. The certified construction of both for one and the same
chain is in Weights.Factors.
-/

noncomputable section
namespace Kirchhoff.Weights.Coupled

open Slow Slow.Chain Slow.Chain.Pattern Cascade Certificate.Symbolic
open Cascade.Factors Cascade.MarkTemplates Filter Topology Modal Modal.Mark
open Set

variable {w : AllRows} {ε : ℝ} {D : Paired w ε} {M : Marks w ε D.endpoints}
  {P : CutAssembly.System (dilation ε) 1 (18/5) (1/2000) (1001/2000) M.y M.T}
  {Q : Set Physical} {X : Set ℝ} {F : (M.B 0).Family}
  {p K : ℕ} [NeZero p] {lo hi : ℝ}

theorem frequency_lemma (B : CutBox P M.V lo hi) (L : LongFamily M F Q X)
    (hX : Icc lo hi ⊆ X) (hp : 2*K+6 < p) :
    ∃ z : Param p,
      let a := dilation ε
      let b := factors z
      let A := Ω a 1 (18/5) b
      let r := itinerary P b
      Chosen (piecesOf P) a 1 (18/5) lo hi K z ∧
      Function.Periodic (χ z) p ∧ Real.exp (z none) ∈ Ioo lo hi ∧
      (∀ l, χ z l ∈ Ioo lo hi ∧ Real.exp (z none) * χ z l ∈ Ioo lo hi ∧
        A (l,.G) / A (l,.F) = Real.exp (z none) * (18/5)) ∧
      (∃ η : ℝ, 0 < η ∧ ∀ i j : Label, i ≠ j → η * A i ≤ |A i - A j|) ∧
      (∀ i s, s/2 ∈ bands K i → ∀ q : ℚ,
        Elliptic.tr (r.U i (halfMark s)) ≠ 2 * Real.cos (Real.pi * q)) ∧
      (∀ i m, m ∈ bands K i → ∀ x v,
        BoundStates.Solves (path P b m).c (A i / a^(m/4)) x v →
        Tendsto (fun t => (x t,v t)) atBot (𝓝 0) →
        Tendsto (fun t => (x t,v t)) atTop (𝓝 0) → ∀ t, x t = 0 ∧ v t = 0) ∧
      PassiveRoute.Prepared r K ∧
      (∀ q ∈ Q, ∀ j, (longPeriod F q z j).curve =
        (common F q (Real.exp (z none))).curve) ∧
      (∀ j, let e := path P b (4*j)
        (Old.Period.ofPhysical e.P e.S).meanValue =
          (common F anchor (Real.exp (z none))).meanValue) := by
  obtain ⟨z,H⟩ := chain_select B hp
  have hv := hX (Ioo_subset_Icc_self H.ratio)
  have hχ (j : ℕ) : χ z j ∈ Ioo lo hi := H.box_mem _
  have hx (j : ℕ) := hX (Ioo_subset_Icc_self (hχ j))
  have hr := prepared H
  refine ⟨z,H,Coupled.periodic z,H.ratio,?_,H.tests.1,?_,?_,hr,?_,?_⟩
  · intro l
    have hg := H.box_mem (Fin.ofNat p l, .G)
    rw [common_ratio] at hg
    exact ⟨hχ l,hg,by simpa only [div_one] using H.quotient l⟩
  · intro i s hs
    exact (hr.returns i s hs).nonresonance
  · intro i m hm x v hs
    refine (H.tests.2 () i m hm).2 x v ?_
    rw [localFreq, inv_mul_eq_div]
    exact hs
  · exact fun _ hq j => L.curve hq hv j (hx j)
  · exact fun j => congrArg Old.mean (L.piece_curve P hv j (hx j))

end Kirchhoff.Weights.Coupled
