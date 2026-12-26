module

public import Damping.Arcs
public import Damping.ArcsFlow
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.ContDiff.Operations

@[expose] public section

/-!
# Finite damped dynamics on an arbitrary finite time window

Damping coefficients may vanish or be arbitrarily large. Nonnegativity is
enough for the energy bound. No uniform-in-frequency derivative bound is used
in the existence argument.
-/

noncomputable section

namespace Damping.Arcs

open Set
open scoped NNReal

variable {ι : Type*} [Fintype ι]

abbrev State (ι : Type*) := ι ⊕ ι → ℝ

def phase (X V : ι → ℝ) : State ι := Sum.elim X V

def positions (u : ℝ → State ι) (i : ι) (t : ℝ) := u t (.inl i)
def velocities (u : ℝ → State ι) (i : ι) (t : ℝ) := u t (.inr i)

def field (β : ℝ) (ρ d : ι → ℝ) (z : State ι) : State ι :=
  phase (fun i => ρ i * z (.inr i))
    (fun i => -ρ i * (β + ∑ k : ι, z (.inl k) ^ 2) * z (.inl i) -
      2 * d i * z (.inr i))

def hamiltonian (β : ℝ) (z : State ι) : ℝ :=
  (∑ i : ι, z (.inr i) ^ 2) + potential β (∑ i : ι, z (.inl i) ^ 2)

theorem field_contDiff (β : ℝ) (ρ d : ι → ℝ) : ContDiff ℝ 1 (field β ρ d) := by
  apply contDiff_pi.mpr
  rintro (i|i)
  · change ContDiff ℝ 1 (fun z : State ι => ρ i * z (.inr i))
    fun_prop
  · change ContDiff ℝ 1 (fun z : State ι =>
      -ρ i * (β + ∑ k : ι, z (.inl k) ^ 2) * z (.inl i) - 2 * d i * z (.inr i))
    fun_prop

variable {β : ℝ} {ρ d : ι → ℝ} {u v : ℝ → State ι} {J : Set ℝ} {a b : ℝ}

theorem solves_iff_isArc :
    Solves (field β ρ d) u J ↔
      IsArc Finset.univ β ρ d (positions u) (velocities u) J := by
  constructor
  · intro hu t ht i _
    exact ⟨hasDerivWithinAt_pi.mp (hu t ht) (.inl i),
      hasDerivWithinAt_pi.mp (hu t ht) (.inr i)⟩
  · intro hu t ht
    apply hasDerivWithinAt_pi.mpr
    rintro (i|i)
    · exact (hu t ht i (Finset.mem_univ i)).1
    · exact (hu t ht i (Finset.mem_univ i)).2

theorem Solves.hamiltonian_le (hu : Solves (field β ρ d) u (Icc a b))
    (hd : ∀ i, 0 ≤ d i) (hab : a ≤ b) :
    hamiltonian β (u b) ≤ hamiltonian β (u a) := by
  have h := solves_iff_isArc.mp hu
  exact h.energy_antitoneOn ordConnected_Icc (fun i _ => hd i)
    (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab

theorem hamiltonian_nonneg (hβ : 0 ≤ β) (z : State ι) : 0 ≤ hamiltonian β z := by
  unfold hamiltonian potential
  positivity

theorem norm_le_hamiltonian (hβ : 0 < β) (z : State ι) :
    ‖z‖ ≤ 1 + hamiltonian β z / β + hamiltonian β z := by
  have hH := hamiltonian_nonneg hβ.le z
  have hx : 0 ≤ ∑ i : ι, z (.inl i) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hv : 0 ≤ ∑ i : ι, z (.inr i) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hxi : (∑ i : ι, z (.inl i) ^ 2) ≤ hamiltonian β z / β := by
    rw [le_div_iff₀ hβ]
    unfold hamiltonian potential
    linarith [sq_nonneg (∑ i : ι, z (.inl i) ^ 2)]
  have hvi : (∑ i : ι, z (.inr i) ^ 2) ≤ hamiltonian β z :=
    le_add_of_nonneg_right (by unfold potential; positivity)
  have hsz (r : ℝ) : |r| ≤ 1 + r ^ 2 := by
    apply abs_le.mpr
    constructor <;> nlinarith [sq_nonneg (r - 1), sq_nonneg (r + 1)]
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  rintro (i|i) <;> rw [Real.norm_eq_abs]
  · have hi : z (.inl i) ^ 2 ≤ ∑ k : ι, z (.inl k) ^ 2 :=
      Finset.single_le_sum (f := fun k => z (.inl k) ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
    linarith [hsz (z (.inl i))]
  · have hi : z (.inr i) ^ 2 ≤ ∑ k : ι, z (.inr k) ^ 2 :=
      Finset.single_le_sum (f := fun k => z (.inr k) ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
    linarith [hsz (z (.inr i)), div_nonneg hH hβ.le]

theorem finite_flow_exists (hβ : 0 < β) (ρ d : ι → ℝ) (hd : ∀ i, 0 ≤ d i)
    (z : State ι) (T : ℝ) :
    ∃ u, u 0 = z ∧ Solves (field β ρ d) u (Icc 0 T) := by
  have hH := hamiltonian_nonneg hβ.le z
  let R : ℝ≥0 := ⟨1 + hamiltonian β z / β + hamiltonian β z, by positivity⟩
  refine exists_of_endpoint_bound (field_contDiff β ρ d) z R ?_
    (norm_le_hamiltonian hβ z) T
  intro b hb u hu₀ hu
  have h := hu.hamiltonian_le hd hb
  rw [hu₀] at h
  exact (norm_le_hamiltonian hβ (u b)).trans
    (add_le_add (add_le_add le_rfl (div_le_div_of_nonneg_right h hβ.le)) h)

/-- All real initial pairs admit a unique finite-mode solution on every
closed forward window. The equality is required only on that window. -/
theorem finite_arc_exists_unique (hβ : 0 < β) (ρ d : ι → ℝ) (hd : ∀ i, 0 ≤ d i)
    (X V : ι → ℝ) (T : ℝ) :
    ∃ x v : ι → ℝ → ℝ, (∀ i, x i 0 = X i ∧ v i 0 = V i) ∧
      IsArc Finset.univ β ρ d x v (Icc 0 T) ∧
      ∀ y w : ι → ℝ → ℝ, (∀ i, y i 0 = X i ∧ w i 0 = V i) →
        IsArc Finset.univ β ρ d y w (Icc 0 T) →
        ∀ t ∈ Icc 0 T, ∀ i, x i t = y i t ∧ v i t = w i t := by
  obtain ⟨u,hu₀,hu⟩ := finite_flow_exists hβ ρ d hd (phase X V) T
  refine ⟨positions u,velocities u,?_,solves_iff_isArc.mp hu,?_⟩
  · intro i
    unfold positions velocities
    rw [hu₀]
    exact ⟨rfl,rfl⟩
  intro y w hy₀ hy t ht i
  let p := fun t => phase (fun k => y k t) (fun k => w k t)
  have hp : Solves (field β ρ d) p (Icc 0 T) := solves_iff_isArc.mpr hy
  have hp₀ : u 0 = p 0 := by
    rw [hu₀]
    funext j
    cases j with
    | inl k => exact (hy₀ k).1.symm
    | inr k => exact (hy₀ k).2.symm
  have he := hu.unique hp (field_contDiff β ρ d) hp₀ ht
  exact ⟨congrFun he (.inl i),congrFun he (.inr i)⟩

end Damping.Arcs
