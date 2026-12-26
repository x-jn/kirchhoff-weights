module

public import Weights.OldGeneration

@[expose] public section

/-!
# The product over consecutive generations

The global endpoint comparison with Euclidean size is made only once.
Inside a generation the form changes exactly at the two boundaries of
the short block. At a change of generation the two readings of the
slow parameters can differ. Their mean jump is charged explicitly.
-/

noncomputable section

namespace Kirchhoff.Weights.Old

open Cascade Cascade.PassiveTransfer Cascade.Products Gevrey.Averaging
open Finset Real Period

variable {M r u v : ℝ} {n : ℕ}

theorem change_mean (hM : 1 ≤ M) (hu : Admissible M u) (hv : Admissible M v) (z : Pair) :
    Distortion (4*M*|v-u|) (E u z) (E v z) := by
  have hm := zero_le_one.trans hM
  refine (change_form hM (near_basic hu) (near_basic hv) z).mono (E_nonneg hM hu _)
    (E_nonneg hM hv _) ?_
  exact mul_le_mul_of_nonneg_left (basic_sub _ _) (by positivity)

private theorem norm_compare {x y : Pair} {δ : ℝ} (hM : 1 ≤ M)
    (hu : Admissible M u) (hv : Admissible M v)
    (h : E v y ≤ Real.exp δ * E u x) : ‖y‖ ≤ 2*M*Real.exp (δ/2)*‖x‖ := by
  have hm := zero_le_one.trans hM
  have h₁ : sq y ≤ M * E v y := by
    rw [E, quad_basic]
    exact hv.le_energy hM _ _
  have h₂ : E u x ≤ M * sq x := by
    rw [E, quad_basic]
    exact hu.energy_le hM _ _
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  calc
    ‖y‖^2 ≤ M * E v y := (norm_sq_le _).trans h₁
    _ ≤ M * (Real.exp δ * (M * (2*‖x‖^2))) :=
      mul_le_mul_of_nonneg_left (h.trans (mul_le_mul_of_nonneg_left
        (h₂.trans (mul_le_mul_of_nonneg_left (sq_le_norm_sq _) hm))
        (Real.exp_pos _).le)) hm
    _ ≤ _ := by
      rw [mul_pow, mul_pow, pow_two (Real.exp _), ← Real.exp_add, add_halves, mul_pow]
      have h₃ : 0 ≤ M^2 * Real.exp δ * ‖x‖^2 := by positivity
      linarith only [h₃]

theorem two_sided {x y : Pair} {δ : ℝ} (hM : 1 ≤ M)
    (hu : Admissible M u) (hv : Admissible M v)
    (h : Distortion δ (E u x) (E v y)) :
    ‖y‖ ≤ 2*M*Real.exp (δ/2)*‖x‖ ∧ ‖x‖ ≤ 2*M*Real.exp (δ/2)*‖y‖ :=
  ⟨norm_compare hM hu hv h.forward, norm_compare hM hv hu h.backward⟩

/-- The sequence starts with the first (possibly partial) generation. -/
def generations (g : ℕ → Generation) (ρ : ℕ → ℝ) (n : ℕ) : Op :=
  segment (fun j => (g j).action (ρ j)) 0 (n+1)

def joinCost (g : ℕ → Generation) (j : ℕ) :=
  |(g (j+1)).b 0 - (g j).b (g j).length|

def totalError (g : ℕ → Generation) (n : ℕ) :=
  (∑ j ∈ range (n+1), (g j).drift) + ∑ j ∈ range n, joinCost g j

/-- A physical list of arcs is first broken into generation segments.
This equality reconnects the grouped action with the original product. -/
theorem flatten (T : ℕ → Op) (g : ℕ → Generation) (ρ : ℕ → ℝ) (first : ℕ → ℕ)
    (hnext : ∀ j ≤ n, first (j+1) = first j + (g j).length)
    (hT : ∀ j ≤ n, ∀ k < (g j).length, T (first j+k) = ((g j).arc k).U (ρ j)) :
    generations g ρ n = segment T (first 0) (first (n+1)-first 0) := by
  have hf (j : ℕ) (hj : j ≤ n) :
      (g j).action (ρ j) = segment T (first j) (g j).length := by
    suffices ∀ m ≤ (g j).length,
        product (g j).arc (ρ j) m = segment T (first j) m from this _ le_rfl
    intro m
    induction m with
    | zero =>
      intro _
      rw [product, segment_zero, segment_zero]
    | succ m ih =>
      intro h
      have he := ih (Nat.le_of_succ_le h)
      unfold product at he ⊢
      rw [segment_succ, segment_succ, Nat.zero_add, he, hT j hj m h]
  have hfirst (j : ℕ) (hj : j ≤ n+1) : first 0 ≤ first j := by
    induction j with
    | zero => exact le_rfl
    | succ j ih =>
      rw [hnext _ (by omega)]
      exact (ih (by omega)).trans (Nat.le_add_right _ _)
  suffices ∀ j ≤ n+1,
      segment (fun i => (g i).action (ρ i)) 0 j = segment T (first 0) (first j-first 0)
      from this (n+1) le_rfl
  intro j
  induction j with
  | zero => intro _; rw [Nat.sub_self, segment_zero, segment_zero]
  | succ j ih =>
    intro hj
    have hj' : j ≤ n := by omega
    have ht := hfirst j (by omega)
    have he : first (j+1)-first 0 = (first j-first 0)+(g j).length := by
      rw [hnext j hj']
      omega
    rw [segment_succ, Nat.zero_add, ih (by omega), hf j hj', he, segment_add,
      Nat.add_sub_of_le ht]

variable {g : ℕ → Generation} {ρ S : ℕ → ℝ}

/-- Two-sided control on the entire finite product, without a factor
proportional to the number or the length of the long stays. -/
theorem generations_distortion (hM : Real.exp 1 ≤ M) (hr : 0 ≤ r) (hr' : r < 1)
    (hg : ∀ j ≤ n, (g j).Valid M r (S j))
    (hs : ∀ j ≤ n, Period.Slow M (ρ j)) (hS : ∀ j ≤ n, 1 ≤ S j)
    (z : Pair) :
    Distortion
      (Generation.rate M r * (∑ j ∈ range (n+1), ρ j*S j) + driftRate M * totalError g n)
      (E ((g 0).b 0) z)
      (E ((g n).b (g n).length) (generations g ρ n z)) := by
  have hm := (Real.one_le_exp zero_le_one).trans hM
  have hm0 := zero_le_one.trans hm
  let y (j : ℕ) := segment (fun k => (g k).action (ρ k)) 0 j z
  let f (j : ℕ) := E ((g j).b 0) (y j)
  let t (j : ℕ) := E ((g j).b (g j).length) (y (j+1))
  let u (j : ℕ) := Generation.rate M r * (ρ j*S j) + driftRate M * (g j).drift
  let w (j : ℕ) := driftRate M * joinCost g j
  have step (j : ℕ) (hj : j ≤ n) : Distortion (u j) (f j) (t j) := by
    have h := (hg j hj).distortion hM (hs j hj) (hS j hj) hr hr' (y j)
    have he : y (j+1) = (g j).action (ρ j) (y j) := by
      unfold y
      rw [segment_succ, Nat.zero_add]
      rfl
    unfold t u
    rw [he, ← mul_assoc]
    exact h
  have join (j : ℕ) (hj : j < n) : Distortion (w j) (t j) (f (j+1)) := by
    have h₁ := (hg j hj.le).mean _ le_rfl
    have h₂ := (hg (j+1) hj).mean _ (Nat.zero_le _)
    refine (change_mean hm h₁ h₂ (y (j+1))).mono (E_nonneg hm h₁ _) (E_nonneg hm h₂ _) ?_
    have hl : 0 ≤ Period.lip M := by unfold Period.lip; positivity
    have ht : 0 ≤ Period.transferLip M := by unfold Period.transferLip; positivity
    have hw : 4*M ≤ driftRate M := le_add_of_nonneg_left (by positivity)
    exact mul_le_mul_of_nonneg_right hw (abs_nonneg _)
  have h := Distortion.chain step join
  have h0 : y 0 = z := by unfold y; rw [segment_zero]; rfl
  have hn : y (n+1) = generations g ρ n z := rfl
  unfold u w f t at h
  rw [h0, hn, sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum] at h
  rw [totalError, mul_add, ← add_assoc]
  exact h

/-- Explicit prefactor. An error budget ≤ 1 absorbs all parameter
changes, active frequency errors and summable deviations from the guide. -/
def prefactor (M : ℝ) := 2*M * Real.exp (driftRate M/2)

theorem generations_bound (hM : Real.exp 1 ≤ M) (hr : 0 ≤ r) (hr' : r < 1)
    (hg : ∀ j ≤ n, (g j).Valid M r (S j))
    (hs : ∀ j ≤ n, Period.Slow M (ρ j)) (hS : ∀ j ≤ n, 1 ≤ S j)
    (he : totalError g n ≤ 1) :
    ‖generations g ρ n‖ ≤ prefactor M *
      Real.exp (Generation.rate M r * (∑ j ∈ range (n+1), ρ j*S j)/2) := by
  have hm := (Real.one_le_exp zero_le_one).trans hM
  have hm0 := zero_le_one.trans hm
  apply ContinuousLinearMap.opNorm_le_bound _ (by unfold prefactor; positivity)
  intro z
  have h₀ := (hg 0 (Nat.zero_le _)).mean 0 (Nat.zero_le _)
  have hn := (hg n le_rfl).mean _ le_rfl
  have ht := generations_distortion hM hr hr' hg hs hS z
  have hv := ht.mono (E_nonneg hm h₀ _) (E_nonneg hm hn _)
    (add_le_add le_rfl (mul_le_of_le_one_right (driftRate_nonneg hm0) he))
  have hb := (two_sided hm h₀ hn hv).1
  rw [add_div, Real.exp_add] at hb
  exact hb.trans_eq (by unfold prefactor; ring)

end Kirchhoff.Weights.Old
