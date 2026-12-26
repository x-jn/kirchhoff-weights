module

public import Weights.PhaseBands
public import Kirchhoff.Cascade.Waiting
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Choosing one outgoing count with moving angles

The previous trajectory is fixed during this choice. For every tested
label its incoming phase and even the entire accumulated phase up to
the minimum count are arbitrary. Only the increments on the final
finite window have to be close to the angle of the reference mark.
-/

noncomputable section

namespace Kirchhoff.Weights.Phase

open Cascade Finset

/-- Separation for the single variable half of a stay. -/
def Separated (W : ℕ) (angles : Finset ℝ) (σ : ℝ) : Prop :=
  ∀ θ ∈ angles, ∀ d : ℕ, 1 ≤ d → d ≤ W → 2 * σ ≤ |Real.sin ((d : ℝ) * θ)|

/-- A common positive separation for the finite list of elliptic types.
This includes an empty list. -/
theorem exists_separation (W : ℕ) (angles : Finset ℝ)
    (h : ∀ θ ∈ angles, Irrational (θ / Real.pi)) :
    ∃ σ : ℝ, 0 < σ ∧ Separated W angles σ := by
  classical
  let halves := angles.image (fun θ => θ / 2)
  have hθ : ∀ θ ∈ halves, Waiting.Nonresonant W θ := by
    intro θ hmem
    obtain ⟨φ,hφ,rfl⟩ := mem_image.mp hmem
    apply Waiting.nonresonant_of_irrational
    rw [div_right_comm]
    simpa using (h φ hφ).div_natCast (show (2 : ℕ) ≠ 0 by decide)
  obtain ⟨σ,hσ,hsep⟩ := Waiting.separation hθ
  refine ⟨σ,hσ,?_⟩
  intro θ hmem d hd hd'
  have hhalf : θ / 2 ∈ halves := mem_image_of_mem _ hmem
  have hs := hsep _ hhalf d hd hd'
  rwa [show 2 * (d : ℝ) * (θ / 2) = d * θ by ring] at hs

/-- Sum the actual one-period rotation angles from the common starting
middle. The same list supplies every proposed count. -/
def accumulated (θ : ℕ → ℝ) (n : ℕ) : ℝ := ∑ r ∈ range n, θ r

@[simp] theorem accumulated_zero (θ : ℕ → ℝ) : accumulated θ 0 = 0 := by
  simp [accumulated]

theorem accumulated_succ (θ : ℕ → ℝ) (n : ℕ) :
    accumulated θ (n+1) = accumulated θ n + θ n := sum_range_succ _ _

/-- Linearize around the accumulated phase at A. There is no error
multiplied by the length of the initial segment. -/
theorem increment_bound {θ : ℕ → ℝ} {θ₀ δ : ℝ} {A n : ℕ} (han : A ≤ n)
    (h : ∀ r, A ≤ r → r < n → |θ r - θ₀| ≤ δ) :
    |accumulated θ n - (accumulated θ A + ((n : ℝ) - A) * θ₀)| ≤
      ((n : ℝ) - A) * δ := by
  induction n, han using Nat.le_induction with
  | base => simp
  | succ n han ih =>
    have hi := ih (fun r hr hr' => h r hr (by omega))
    rw [accumulated_succ, Nat.cast_succ]
    calc
      _ = |(accumulated θ n - (accumulated θ A + ((n : ℝ) - A) * θ₀)) +
          (θ n - θ₀)| := by congr 1; ring
      _ ≤ _ := (abs_add_le ..).trans
        ((add_le_add hi (h n han (by omega))).trans_eq (by ring))

/-- Explicit tolerance depending only on the number of choices and the
finite-type separation. The extra one also covers W = 0. -/
def tolerance (W : ℕ) (σ : ℝ) : ℝ := σ / (2 * ((W : ℝ) + 1))

theorem tolerance_pos (W : ℕ) {σ : ℝ} (hσ : 0 < σ) : 0 < tolerance W σ := by
  unfold tolerance
  positivity

theorem tolerance_cost (W : ℕ) {σ : ℝ} (hσ : 0 < σ) :
    (W : ℝ) * tolerance W σ ≤ σ / 2 := by
  have he : ((W : ℝ) + 1) * tolerance W σ = σ / 2 := by
    have hc : (W : ℝ) + 1 ≠ 0 := by positivity
    unfold tolerance
    field_simp
  exact (mul_le_mul_of_nonneg_right (by linarith : (W : ℝ) ≤ W + 1)
    (tolerance_pos W hσ).le).trans_eq he

/-- With only the last W increments controlled, choose one count for the
entire finite family. The offset can depend on every earlier edge. -/
theorem pick_moving {ι : Type*} {W : ℕ} {angles : Finset ℝ} {σ : ℝ}
    (hσ : 0 < σ) (sep : Separated W angles σ)
    (S : Finset ι) (hc : S.card ≤ W) (A : ℕ)
    (θ₀ shift : ι → ℝ) (θ : ι → ℕ → ℝ)
    (ht : ∀ t ∈ S, θ₀ t ∈ angles)
    (he : ∀ t ∈ S, ∀ r, A ≤ r → r < A+W →
      |θ t r - θ₀ t| ≤ tolerance W σ) :
    ∃ n ∈ Icc A (A+W), ∀ t ∈ S,
      σ / 2 ≤ |Real.cos (accumulated (θ t) n + shift t)| := by
  let offset (t : ι) := accumulated (θ t) A + shift t - A * θ₀ t
  have hs : ∀ t ∈ S, ∀ d : ℕ, 1 ≤ d → d ≤ W →
      2 * σ ≤ |Real.sin (2 * (d : ℝ) * (θ₀ t / 2))| := by
    intro t h d hd hd'
    rw [show 2 * (d : ℝ) * (θ₀ t / 2) = d * θ₀ t by ring]
    exact sep _ (ht _ h) _ hd hd'
  obtain ⟨n,hn,hpick⟩ := Waiting.pick S hc (fun t => θ₀ t / 2) offset hs A
  refine ⟨n,hn,?_⟩
  intro t ht'
  obtain ⟨han,hnw⟩ := mem_Icc.mp hn
  let x := 2 * (n : ℝ) * (θ₀ t / 2) + offset t
  let y := accumulated (θ t) n + shift t
  have hnom : σ ≤ |Real.cos x| := hpick _ ht'
  have hxy : |x - y| ≤ σ / 2 := by
    rw [abs_sub_comm, show y - x =
        accumulated (θ t) n - (accumulated (θ t) A + ((n : ℝ) - A) * θ₀ t) by
      unfold y x offset; ring]
    have hstep := increment_bound han (fun r hr hr' => he _ ht' r hr (lt_of_lt_of_le hr' hnw))
    have hdiff : (n : ℝ) - A ≤ (W : ℝ) := by
      have hn' : (n : ℝ) ≤ (A : ℝ) + W := by exact_mod_cast hnw
      linarith
    exact hstep.trans ((mul_le_mul_of_nonneg_right hdiff
      (tolerance_pos W hσ).le).trans (tolerance_cost W hσ))
  have he' := (abs_sub_abs_le_abs_sub (Real.cos x) (Real.cos y)).trans
    ((Real.abs_cos_sub_cos_le x y).trans hxy)
  change σ / 2 ≤ |Real.cos y|
  linarith

/-- Version parameterized by the model trajectory. In particular this
requires no comparison between different trajectories or their total
durations. The dependence on earlier counts is through q and shift. -/
theorem pick_trajectory {X ι : Type*} {W : ℕ} {angles : Finset ℝ} {σ : ℝ}
    (hσ : 0 < σ) (sep : Separated W angles σ)
    (S : Finset ι) (hc : S.card ≤ W) (A : ℕ)
    (q : ℕ → X) (q₀ : X) (angle : ι → X → ℝ) (shift : ι → ℝ)
    (ht : ∀ t ∈ S, angle t q₀ ∈ angles)
    (he : ∀ t ∈ S, ∀ r, A ≤ r → r < A+W →
      |angle t (q r) - angle t q₀| ≤ tolerance W σ) :
    ∃ n ∈ Icc A (A+W), ∀ t ∈ S,
      σ / 2 ≤ |Real.cos (accumulated (angle t ∘ q) n + shift t)| :=
  pick_moving hσ sep S hc A (fun t => angle t q₀) shift (fun t => angle t ∘ q) ht he

end Kirchhoff.Weights.Phase
