module

public import Damping.ArcsRates

@[expose] public section

/-!
# Full-arc lower bound for the active pairs

The set of active labels can change from arc to arc. The proof uses energy
monotonicity in the interior as well as the endpoint loss identity, including
the flight of a switch.
-/

noncomputable section
namespace Damping.Extension

open Damping.Arcs Finset

variable {ι : Type*} {I : Finset ι} {β E C ε : ℝ} {N s : ℕ}
  {D r : ℕ → ℝ} {ρ d : ℕ → ι → ℝ} {x v : ℕ → ι → ℝ → ℝ}

/-- Cumulative loss bound from an actual sequence of arcs. The matching
assumption states equality of the physical energies at each joint. -/
theorem arc_energy_bounds
    (hD : ∀ i < N, 0 ≤ D i)
    (harc : ∀ i < N, IsArc I β (ρ i) (d i) (x i) (v i) (Set.Icc 0 (D i)))
    (hd : ∀ i < N, ∀ k ∈ I, 0 ≤ d i k)
    (hinit : energy I β (x 0) (v 0) 0 = E)
    (hjoin : ∀ i, i + 1 < N →
      energy I β (x (i+1)) (v (i+1)) 0 = energy I β (x i) (v i) (D i))
    (hloss : ∀ i < N, loss I (d i) (v i) 0 (D i) ≤ C * r i)
    (hsmall : C * ∑ i ∈ range N, r i ≤ ε)
    (hs : s < N) {t : ℝ} (ht : t ∈ Set.Icc 0 (D s)) :
    E - ε ≤ energy I β (x s) (v s) t ∧ energy I β (x s) (v s) t ≤ E := by
  have hnonneg (i : ℕ) (hi : i < N) : 0 ≤ C * r i :=
    ((harc i hi).loss_nonneg (hD i hi) (hd i hi)).trans (hloss i hi)
  have hantie (i : ℕ) (hi : i < N) :
      AntitoneOn (energy I β (x i) (v i)) (Set.Icc 0 (D i)) :=
    (harc i hi).energy_antitoneOn Set.ordConnected_Icc (hd i hi)
  have hp (i : ℕ) (hi : i < N) :
      E - ∑ k ∈ range i, C * r k ≤ energy I β (x i) (v i) 0 ∧
      energy I β (x i) (v i) 0 ≤ E := by
    induction i with
    | zero => simp [hinit]
    | succ i ih =>
      have hi' : i < N := by omega
      obtain ⟨hlo,hup⟩ := ih hi'
      have he := (harc i hi').energy_balance (hD i hi')
      rw [hjoin i hi, sum_range_succ]
      constructor
      · linarith only [he, hlo, hloss i hi']
      · exact (hantie i hi' ⟨le_rfl, hD i hi'⟩ ⟨hD i hi', le_rfl⟩ (hD i hi')).trans hup
  have hsum : ∑ i ∈ range (s+1), C * r i ≤ ε := by
    rw [mul_sum] at hsmall
    exact (sum_le_sum_of_subset_of_nonneg (range_mono hs)
      (fun i hi _ => hnonneg i (mem_range.mp hi))).trans hsmall
  obtain ⟨hlo,hup⟩ := hp s hs
  constructor
  · apply le_trans _ (hantie s hs ht ⟨hD s hs, le_rfl⟩ ht.2)
    rw [sum_range_succ] at hsum
    have he := (harc s hs).energy_balance (hD s hs)
    linarith only [hlo, he, hloss s hs, hsum]
  · exact (hantie s hs ⟨le_rfl, hD s hs⟩ ht ht.1).trans hup

/-- At the chain parameters β = 1/2000 and E = 1001/2000 we have
E = Mβ(1) ≤ 1. This bound holds for any β ≤ 1/2 and energy at most one. -/
theorem energy_le_squared_mass {z w : ι → ℝ → ℝ} {t : ℝ}
    (hβ : β ≤ 1/2) (hbound : energy I β z w t ≤ 1) :
    energy I β z w t ≤ mass I z t + mass I w t := by
  have hx := mass_nonneg I z t
  have hv := mass_nonneg I w t
  rcases le_total (mass I z t) 1 with h | h
  · unfold energy potential
    have h₁ := mul_le_mul_of_nonneg_right hβ hx
    have h₂ := mul_le_mul_of_nonneg_right h hx
    nlinarith only [h₁, h₂]
  · exact hbound.trans (h.trans (le_add_of_nonneg_right hv))

section Active

variable [DecidableEq ι] {A B : Finset ι}

/-- Splitting into passive and active supports requires no decoupling
assumption for the nonlinear potential. -/
theorem active_of_energy {z w : ι → ℝ → ℝ} {t η : ℝ}
    (hβ : β ≤ 1/2) (hE : E ≤ 1)
    (hI : B ∪ A = I) (hBA : Disjoint B A)
    (hbound : E - ε ≤ energy I β z w t ∧ energy I β z w t ≤ E)
    (hp : ∑ i ∈ B, (z i t ^ 2 + w i t ^ 2) ≤ η) :
    E - ε - η ≤ ∑ i ∈ A, (z i t ^ 2 + w i t ^ 2) := by
  have hmass := hbound.1.trans (energy_le_squared_mass hβ (hbound.2.trans hE))
  rw [← hI, mass_union hBA, mass_union hBA] at hmass
  rw [sum_add_distrib] at hp ⊢
  unfold mass at hmass
  linarith only [hp, hmass]

/-- The same lower bound at every time of every arc, with explicitly
summed dissipation and the passive contributions each bounded by E/4. -/
theorem active_throughout
    (hβ : β ≤ 1/2) (hE : E ≤ 1)
    (hD : ∀ i < N, 0 ≤ D i)
    (harc : ∀ i < N, IsArc I β (ρ i) (d i) (x i) (v i) (Set.Icc 0 (D i)))
    (hd : ∀ i < N, ∀ k ∈ I, 0 ≤ d i k)
    (hinit : energy I β (x 0) (v 0) 0 = E)
    (hjoin : ∀ i, i + 1 < N →
      energy I β (x (i+1)) (v (i+1)) 0 = energy I β (x i) (v i) (D i))
    (hloss : ∀ i < N, loss I (d i) (v i) 0 (D i) ≤ C * r i)
    (hsmall : C * ∑ i ∈ range N, r i ≤ E / 4)
    (hs : s < N) {t : ℝ} (ht : t ∈ Set.Icc 0 (D s))
    (hI : B ∪ A = I) (hBA : Disjoint B A)
    (hp : ∑ k ∈ B, (x s k t ^ 2 + v s k t ^ 2) ≤ E / 4) :
    E / 2 ≤ ∑ k ∈ A, (x s k t ^ 2 + v s k t ^ 2) := by
  have h := arc_energy_bounds hD harc hd hinit hjoin hloss hsmall hs ht
  refine le_trans ?_ (active_of_energy hβ hE hI hBA h hp)
  linarith

end Active
end Damping.Extension

