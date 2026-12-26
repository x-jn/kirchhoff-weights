module

public import Unified.PacketArcSwap
public import Damping.SpectralOldExtend
public import Weights.ClusterTrim

@[expose] public section

/-!
# Conservation of the frozen distance under active replacement

Both marked velocities may be recomputed. The exterior terms are
insensitive to them, and the energy part is unchanged by construction.
-/

noncomputable section
namespace Kirchhoff.Weights.Cluster

open Set MeasureTheory Finset
open Unified.Stage.Restore (support)
open Cascade
open scoped Classical

variable {ι : Type*} [Fintype ι] {A : Finset ι} {L κ : ι → ℝ}
    {z y : ι → Pair}
    {Ω : ι → Type*} [∀ j, TopologicalSpace (Ω j)] [∀ j, CompactSpace (Ω j)]

theorem passiveGap_same (hp : ∀ j ∉ A, z j = y j) (L κ : ι → ℝ) (b : ι → Pair)
    (f g : Curves Ω) :
    passiveGap A L κ z b f g = passiveGap A L κ y b f g := by
  unfold passiveGap
  exact congrArg (· + ∑ j, ‖f j-g j‖)
    (sum_congr rfl fun j hj => by rw [hp j (mem_compl.mp hj)])

omit [Fintype ι] in
theorem replaceV_same {low : ι} (hl : low ∈ A) (hp : ∀ j ∉ A, z j = y j) (v w : ℝ) :
    ∀ j ∉ A, replaceV low z v j = replaceV low y w j := by
  intro j hj
  have hn : j ≠ low := by rintro rfl; exact hj hl
  simp only [replaceV,ite_eq_right hn,hp j hj]

variable {J : Type*} {low : ι} {i : J} {e : J → ι} {x : Modal.Mark.Chart J}

omit [Fintype ι] in
theorem ChartAt.replace (h : ChartAt low i e z x) (v : ℝ) :
    ChartAt low i e (replaceV low (replaceV low z v) 0) x := by
  have he : replaceV low (replaceV low z v) 0 = z := by
    funext j
    by_cases hj : j = low
    · subst j
      simp [replaceV,h.zero]
    simp [replaceV,hj]
  rwa [he]

namespace Extension

variable {M N : ℕ} {I : Finset Label} {V : Label → Type*}
    [∀ j, TopologicalSpace (V j)] [∀ j, CompactSpace (V j)]
    [∀ j, MeasurableSpace (V j)] [∀ j, OpensMeasurableSpace (V j)]
    {ν : ∀ j, Measure (V j)} [∀ j, IsProbabilityMeasure (ν j)]
    {β : ℝ} {a b : support M → Pair} {f : Family V (support M)}
    {W : support N → ℝ}

theorem outside (h : ∀ j ∉ retained M I, a j = b j) :
    ∀ j ∉ retained N I, base (support M) (support N) a j = base (support M) (support N) b j := by
  intro j hj
  by_cases hk : j.val ∈ support M
  · rw [base_in _ _ hk,base_in _ _ hk]
    exact h _ (fun he => hj ((mem_retained j).mpr ((mem_retained (⟨j.val,hk⟩ : support M)).mp he)))
  rw [base_out _ _ hk,base_out _ _ hk]

theorem conserve (h : ∀ j ∉ retained M I, a j = b j)
    (he : energy (law ν (support M)) β a f = energy (law ν (support M)) β b f)
    (hL : ∀ j ∈ retained N I, W j = 1)
    (κ : support N → ℝ) (y : support N → Pair) (g : Family V (support N)) :
    let x := base (support M) (support N)
    let Δ := gap ν (support M) (support N) (retained N I) W κ β 0
    initialBudget W κ (x a) = initialBudget W κ (x b) ∧ Δ a y f g = Δ b y f g := by
  have hp := outside (N := N) h
  refine ⟨initialBudget_same hL hp κ,?_⟩
  dsimp only [gap]
  rw [he,passiveGap_same hp]

end Extension

variable {H E E' ψ : ℝ} {ε : ι → ℝ}

theorem rootBudget_le (hy : ∀ j ∉ A, ‖z j‖ ≤ ε j)
    (hE : |E-E'| ≤ ψ) (hK : (2*H+2) * (∑ j, κ j) + (∑ j, ε j ^ 2) ≤ ψ) :
    rootBudget H E E' κ A z ≤ 2*ψ := by
  have hh : ∑ j ∈ Aᶜ, ‖z j‖^2 ≤ ∑ j, ε j ^ 2 :=
    (sum_le_sum (s := Aᶜ) fun j hj => pow_le_pow_left₀ (norm_nonneg _)
      (hy j (mem_compl.mp hj)) 2).trans
      (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _))
  exact (add_le_add ((add_le_add le_rfl hh).trans hK) hE).trans_eq (two_mul _).symm

end Kirchhoff.Weights.Cluster
