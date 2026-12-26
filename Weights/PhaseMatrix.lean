module

public import Weights.PhaseTransfer

@[expose] public section

/-!
# From the half-stay matrices to the scalar phase tests

The physical convention is the one in Cascade.Gap. An elliptic matrix U
uses the positive arccosine of half its trace and the signed complex
structure J(U). The outgoing factor includes the subsequent flight.
-/

noncomputable section

namespace Kirchhoff.Weights.Phase

open Cascade Cascade.Directions Cascade.BandLimit Finset

open scoped Classical in
/-- The fixed finite angle list. Repeated elliptic types are harmless. -/
def anglesOf (S : Finset Op) : Finset ℝ := S.image Elliptic.angle

theorem mem_anglesOf {U : Op} {S : Finset Op} (h : U ∈ S) :
    Elliptic.angle U ∈ anglesOf S := by
  classical
  exact mem_image_of_mem _ h

theorem angles_irrational {S : Finset Op} (hell : ∀ U ∈ S, Elliptic.Hyp U)
    (hnr : ∀ U ∈ S, ∀ q : ℚ, Elliptic.tr U ≠ 2*Real.cos (Real.pi*q)) :
    ∀ θ ∈ anglesOf S, Irrational (θ / Real.pi) := by
  classical
  intro θ h
  obtain ⟨U,hU,rfl⟩ := mem_image.mp h
  exact (hell _ hU).irrational (hnr _ hU)

/-- In a two-dimensional determinant-one band, a uniform upper bound is
also an inverse bound. -/
theorem lower_of_det {P : Op} {B : ℝ} (hB : 0 < B) (hd : P.det = 1) (hp : ‖P‖ ≤ B) :
    Lower B⁻¹ P := by
  refine ⟨adjugate P,mul_adjugate hd,adjugate_mul hd,?_⟩
  rw [norm_adjugate]
  exact (mul_le_mul_of_nonneg_left hp (inv_nonneg.mpr hB.le)).trans_eq (inv_mul_cancel₀ hB.ne')

/-- A lower bound for all possible amplitudes with one of the finitely
many nominal elliptic matrices. The incoming prefix N may vary with
the stage. The constant only sees its inverse bound. -/
theorem common_amplitude {S : Finset Op} (hell : ∀ U ∈ S, Elliptic.Hyp U)
    {d δ : ℝ} (hd : 0 < d) (hδ : 0 < δ) :
    ∃ c : ℝ, 0 < c ∧ ∀ U ∈ S, ∀ B N : Op, Lower δ B → Lower δ N →
      ∀ (β : Row) (α : Plane), d ≤ ‖β‖ → d ≤ ‖α‖ →
        c ≤ ‖Elliptic.amp (Elliptic.J U) (β ∘L B) (N α)‖ := by
  obtain ⟨k,hk,hamp⟩ := Elliptic.uniform_amp finrank_euclideanSpace_fin S hell
  refine ⟨k * (δ*d) * (δ*d),by positivity,?_⟩
  intro U hU B N hB hN β α hβ hα
  have hrow := (mul_le_mul_of_nonneg_left hβ hδ.le).trans (hB.comp hδ.le β)
  have hvec := (mul_le_mul_of_nonneg_left hα hδ.le).trans (hN.apply hδ.le α)
  exact (mul_le_mul (mul_le_mul_of_nonneg_left hrow hk.le) hvec
    (by positivity) (by positivity)).trans (hamp U hU _ _)

/-- Choose all lower bounds before the size parameter R and the stage.
Only the finite nonresonant matrix list, the nonzero flight values and
the endpoint and inverse bounds are needed. -/
theorem operator_margins (K : ℕ) (S : Finset Op) (scores : Finset ℝ)
    (hell : ∀ U ∈ S, Elliptic.Hyp U)
    (hnr : ∀ U ∈ S, ∀ q : ℚ, Elliptic.tr U ≠ 2*Real.cos (Real.pi*q))
    (hf : ∀ x ∈ scores, x ≠ 0) {d δ : ℝ} (hd : 0 < d) (hδ : 0 < δ) :
    ∃ c σ η : ℝ, 0 < c ∧ 0 < σ ∧ Separated (width K) (anglesOf S) σ ∧
      0 < η ∧ η < 1 ∧ (∀ x ∈ scores, 4 * η ≤ |x|) ∧ 4 * η ≤ c * (σ/2) ∧
      ∀ U ∈ S, ∀ B N : Op, Lower δ B → Lower δ N →
        ∀ (β : Row) (α : Plane), d ≤ ‖β‖ → d ≤ ‖α‖ →
          c ≤ ‖Elliptic.amp (Elliptic.J U) (β ∘L B) (N α)‖ := by
  obtain ⟨c,hc,hamp⟩ := common_amplitude hell hd hδ
  obtain ⟨σ,η,hσ,sep,hη,hη',hfi,ha⟩ :=
    uniform_margins K _ scores (angles_irrational hell hnr) hf hc
  exact ⟨c,σ,η,hc,hσ,sep,hη,hη',hfi,ha,hamp⟩

variable {S : Finset Op} {U B N : Op} {β : Row} {α : Plane} {σ c η ε : ℝ}
    {A W : ℕ} {θ : ℕ → ℝ} {f : ℕ → ℝ} {P : ℕ → Op}

/-- The nominal matrix B includes the flight. This hypothesis concerns
the mark at the end of the old prefix and the one new outgoing half. -/
theorem moving_of_transfer (hU : U ∈ S)
    (hamp : c ≤ ‖Elliptic.amp (Elliptic.J U) (β ∘L B) (N α)‖)
    (hang : ∀ r, A ≤ r → r < A+W → |θ r - Elliptic.angle U| ≤ tolerance W σ)
    (hprod : ∀ n ∈ Icc A (A+W),
      ‖B * Elliptic.turn (Elliptic.J U) (accumulated θ n) - P n‖ ≤ ε)
    (herr : ‖β‖ * (ε * ‖N α‖) ≤ η)
    (hscore : ∀ n ∈ Icc A (A+W), f n = β (P n (N α))) :
    Moving W A (anglesOf S) σ c η f := by
  let z := Elliptic.amp (Elliptic.J U) (β ∘L B) (N α)
  refine ⟨Elliptic.angle U,‖z‖,z.arg,θ,mem_anglesOf hU,?_,hang,?_⟩
  · rwa [abs_of_nonneg (norm_nonneg _)]
  · intro n hn
    rw [hscore n hn]
    unfold z
    rw [← Elliptic.eval_turn]
    exact (eval_change β (N α)
      (B * Elliptic.turn (Elliptic.J U) (accumulated θ n)) (P n)).trans
      ((mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (hprod n hn) (norm_nonneg _))
          (norm_nonneg _)).trans herr)

/-- Adjacent marks require no phase choice. -/
theorem flight_of_transfer (hlead : 4*η ≤ |β (U α)|)
    (hprod : ∀ n ∈ Icc A (A+W), ‖U - P n‖ ≤ ε)
    (herr : ‖β‖ * (ε * ‖α‖) ≤ η)
    (hscore : ∀ n ∈ Icc A (A+W), f n = β (P n α)) :
    Flight W A η f := by
  refine ⟨_,hlead,?_⟩
  intro n hn
  rw [hscore n hn]
  exact (eval_change β α U (P n)).trans
    ((mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (hprod n hn) (norm_nonneg _))
        (norm_nonneg _)).trans herr)

/-- The prefix N is fixed by equality of the transfers up to the current
middle, although the index of the new flight depends on n. -/
theorem moving_of_cut
    {x : Label → ℕ → Plane} {y : Label → ℕ → Row}
    {i : Label} {a M middle : ℕ} {first last : ℕ → ℕ → ℕ} {start : ℕ}
    {prior : ℕ → Op} {T : ℕ → Label → ℕ → Op}
    (hU : U ∈ S)
    (hstart : ∀ n ∈ Icc A (A+W), first n a = start)
    (hleft : start ≤ middle)
    (hright : ∀ n ∈ Icc A (A+W), middle ≤ last n (M+1))
    (hpref : ∀ n ∈ Icc A (A+W), ∀ s, start ≤ s → s < middle → T n i s = prior s)
    (hamp : c ≤ ‖Elliptic.amp (Elliptic.J U) (y i (M+1) ∘L B)
      (travel prior start middle (x i a))‖)
    (hang : ∀ r, A ≤ r → r < A+W → |θ r - Elliptic.angle U| ≤ tolerance W σ)
    (hprod : ∀ n ∈ Icc A (A+W),
      ‖B * Elliptic.turn (Elliptic.J U) (accumulated θ n) -
        travel (T n i) middle (last n (M+1))‖ ≤ ε)
    (herr : ‖y i (M+1)‖ * (ε * ‖travel prior start middle (x i a)‖) ≤ η) :
    Moving W A (anglesOf S) σ c η
      (fun n => cutScore x y (first n) (last n) (T n) i a (M+1)) := by
  refine moving_of_transfer (P := fun n => travel (T n i) middle (last n (M+1)))
    hU hamp hang hprod herr ?_
  intro n hn
  have ha : first n a ≤ middle := (hstart n hn).le.trans hleft
  rw [cutScore_split ha (hright n hn), hstart n hn, travel_congr (hpref n hn)]

end Kirchhoff.Weights.Phase
