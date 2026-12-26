module

public import Kirchhoff.Cascade.Frequencies
public import Damping.Arcs
public import Damping.TerminalData

@[expose] public section

/-! # Inserting one finite orbit into the full Dirichlet spectrum -/

noncomputable section
namespace Kirchhoff.Unified.Join
open Cascade.Frequencies Damping.Arcs Set

variable {ι : Type*} [DecidableEq ι] (e : ι ↪ ℕ) {I : Finset ι} {β : ℝ}
  {X V : ι → ℝ → ℝ} {J : Set ℝ}

def modes (I : Finset ι) (X : ι → ℝ → ℝ) (t : ℝ) : ℕ → ℝ :=
  fill e (fun i => if i ∈ I then X i t else 0)

theorem modes_on (X : ι → ℝ → ℝ) {i : ι} (hi : i ∈ I) (t : ℝ) :
    modes e I X t (e i) = X i t := by simp [modes, hi]

theorem modes_off (X : ι → ℝ → ℝ) {n : ℕ} (hn : n ∉ I.map e) (t : ℝ) :
    modes e I X t n = 0 := by
  by_cases h : n ∈ range e
  · obtain ⟨i,rfl⟩ := h
    have hi : i ∉ I := fun h' => hn (Finset.mem_map.mpr ⟨i,h',rfl⟩)
    simp [modes, hi]
  · exact fill_off e _ h

theorem strain (I : Finset ι) (X : ι → ℝ → ℝ) (t : ℝ) :
    modalStrain (modes e I X) t = mass I X t := by
  unfold modalStrain modes mass
  rw [tsum_fill_sq, tsum_eq_sum (s := I)]
  · exact Finset.sum_congr rfl fun i hi => by simp [hi]
  · intro i hi
    simp [hi]

theorem total (β : ℝ) (I : Finset ι) (X V : ι → ℝ → ℝ) (t : ℝ) :
    modalEnergy β (modes e I X) (modes e I V) t = energy I β X V t := by
  rw [modalEnergy, strain, strain, energy, potential, add_assoc]

theorem equations (γ : ℝ → ℝ)
    (h : IsArc I β (fun i => freq (e i)) (fun i => Real.sqrt β * γ (freq (e i))) X V J)
    {t : ℝ} (ht : t ∈ J) (n : ℕ) :
    HasDerivWithinAt (fun s => modes e I X s n) (freq n * modes e I V t n) J t ∧
    HasDerivWithinAt (fun s => modes e I V s n)
      (-freq n * (β + modalStrain (modes e I X) t) * modes e I X t n -
        2 * Real.sqrt β * γ (freq n) * modes e I V t n) J t := by
  by_cases hn : n ∈ I.map e
  · obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hn
    simp only [modes_on e X hi, modes_on e V hi, strain, mul_assoc (2 : ℝ) (Real.sqrt β)]
    exact h t ht i hi
  · simp only [modes_off e X hn, modes_off e V hn, mul_zero, sub_zero]
    exact ⟨hasDerivWithinAt_const _ _ _, hasDerivWithinAt_const _ _ _⟩

end Kirchhoff.Unified.Join
