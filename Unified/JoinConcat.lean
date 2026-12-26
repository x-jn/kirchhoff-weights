module

public import Unified.Join
public import Unified.JoinScale

@[expose] public section

/-! # One physical orbit obtained from the finite list of edge trajectories -/

noncomputable section
namespace Kirchhoff.Unified.Join
open Damping.Arcs Set

variable {b L D : ℕ → ℝ} {N : ℕ} {β : ℝ} {ι : Type*}
  {I : Finset ι} {ω δ : ι → ℝ} {x v : ℕ → ι → ℝ → ℝ}

theorem paste_family (hb : Monotone b)
    (h : ∀ j, j+1 < N → ∀ i ∈ I, x j i (b (j+1)) = x (j+1) i (b (j+1))) :
    ∃ X : ι → ℝ → ℝ, ∀ j < N, ∀ i ∈ I,
      EqOn (X i) (x j i) (Icc (b j) (b (j+1))) := by
  classical
  have haux : ∀ i : ι, ∃ X : ℝ → ℝ, ∀ j < N, i ∈ I →
      EqOn X (x j i) (Icc (b j) (b (j+1))) := by
    intro i
    by_cases hi : i ∈ I
    · obtain ⟨X,hX⟩ := paste hb (fun j => x j i) (fun j hj => h j hj i hi)
      exact ⟨X, fun j hj _ => hX j hj⟩
    · exact ⟨fun _ => 0, fun _ _ h' => (hi h').elim⟩
  choose X hX using haux
  exact ⟨X, fun j hj i => hX i j hj⟩

theorem mass_eq {X Y : ι → ℝ → ℝ} {t : ℝ}
    (h : ∀ i ∈ I, X i t = Y i t) : mass I X t = mass I Y t :=
  Finset.sum_congr rfl fun i hi => congrArg (· ^ 2) (h i hi)

theorem glue (hb : Monotone b) (hn : 0 < N)
    (h : ∀ j < N, IsArc I β ω δ (x j) (v j) (Icc (b j) (b (j+1))))
    (hx : ∀ j, j+1 < N → ∀ i ∈ I, x j i (b (j+1)) = x (j+1) i (b (j+1)))
    (hv : ∀ j, j+1 < N → ∀ i ∈ I, v j i (b (j+1)) = v (j+1) i (b (j+1))) :
    ∃ X V, IsArc I β ω δ X V (Icc (b 0) (b N)) ∧
      ∀ j < N, ∀ i ∈ I, ∀ t ∈ Icc (b j) (b (j+1)),
        X i t = x j i t ∧ V i t = v j i t := by
  obtain ⟨X, hX⟩ := paste_family hb hx
  obtain ⟨V, hV⟩ := paste_family hb hv
  refine ⟨X, V, ?_, fun j hj i hi _ ht => ⟨hX j hj i hi ht, hV j hj i hi ht⟩⟩
  intro t ht i hi
  constructor
  · refine deriv_glue (g := fun t => ω i * V i t) hb hn ?_ t ht
    intro j hj s hs
    rw [hV j hj i hi hs]
    exact (h j hj s hs i hi).1.congr_of_mem (fun _ ha => hX j hj i hi ha) hs
  · refine deriv_glue (g := fun t => -ω i * stiffness I β X t * X i t - 2 * δ i * V i t)
      hb hn ?_ t ht
    intro j hj s hs
    have hm : mass I X s = mass I (x j) s := mass_eq fun k hk => hX j hj k hk hs
    rw [hV j hj i hi hs, hX j hj i hi hs, stiffness, hm]
    exact (h j hj s hs i hi).2.congr_of_mem (fun _ ha => hV j hj i hi ha) hs

/-- Coordinate equations hold across each change of time unit. -/
theorem concatenate (hb : Monotone b) (hn : 0 < N) (hL : ∀ j < N, 0 < L j)
    (ht : ∀ j < N, b (j+1) = b j + D j / L j)
    (h : ∀ j < N, IsArc I β (fun i => ω i / L j) (fun i => δ i / L j)
      (x j) (v j) (Icc 0 (D j)))
    (hx : ∀ j, j+1 < N → ∀ i ∈ I, x j i (D j) = x (j+1) i 0)
    (hv : ∀ j, j+1 < N → ∀ i ∈ I, v j i (D j) = v (j+1) i 0) :
    ∃ X V, IsArc I β ω δ X V (Icc (b 0) (b N)) ∧
      ∀ j < N, ∀ i ∈ I, ∀ t ∈ Icc (b j) (b (j+1)),
        X i t = x j i (clock (b j) (L j) t) ∧ V i t = v j i (clock (b j) (L j) t) := by
  refine glue (x := fun j i t => x j i (clock (b j) (L j) t))
    (v := fun j i t => v j i (clock (b j) (L j) t)) hb hn
    (fun j hj => physical (hL j hj) (ht j hj) (h j hj)) ?_ ?_
  · intro j hj i hi
    have hj' : j < N := by omega
    simp only [clock_right (hL j hj') (ht j hj'), clock_left]
    exact hx j hj i hi
  · intro j hj i hi
    have hj' : j < N := by omega
    simp only [clock_right (hL j hj') (ht j hj'), clock_left]
    exact hv j hj i hi

end Kirchhoff.Unified.Join
