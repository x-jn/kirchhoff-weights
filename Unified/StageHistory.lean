module

public import Unified.RestoreFinite
public import Unified.TrialModel
public import Unified.StagePadding

@[expose] public section

/-!
# The old shot as a zero-extended initial condition

At every source in the old interval the history is exactly the
initial point of the old run, including at labels absent from that
run. The old energy center is read from the same shot.
-/

noncomputable section
namespace Kirchhoff.Unified.Stage.Restore.Clock

open Cascade Damping.Waits Damping.Arcs Finset
open Damping.Extension (update update_unique)

variable {σ : Type} {p M s : ℕ} [NeZero p] {c : Clock σ p (M+1)}
    {a R α μ β E d T : ℝ} {ω δ : Label → ℝ}
    (y : c.before.Shot a R β α μ E d T ω δ)

include y

theorem previous_initial (hs : s < c.center M) (l : Label) :
    (Loss.pad (support M) (y.r.x s) l 0, Loss.pad (support M) (y.r.v s) l 0) =
      c.before.state β y.ε y.z s l := by
  by_cases hl : l ∈ support M
  · rw [Loss.pad,Loss.pad,ite_eq_left hl,ite_eq_left hl]
    exact (y.launch s hs).2 l hl
  have hn : l ≠ c.before.omitted s := fun he => hl (he.symm ▸ (c.before.low_mem_of_step hs).1)
  rw [state,sectionPair_other hn,chart,c.before.read_off _ hl]
  simp [Loss.pad,hl]

theorem previous_size (hs : s < c.center M) {l : Label}
    (hl : l ∉ activeAt (c.owner s)) :
    amp (Loss.pad (support M) (y.r.x s) l 0) (Loss.pad (support M) (y.r.v s) l 0) ≤
      cutoff α c.short l.1 := by
  by_cases hi : l ∈ support M
  · rw [Loss.pad,Loss.pad,ite_eq_left hi,ite_eq_left hi]
    exact (c.before.passive_start y.launch y.equations.agrees y.small
      (c.strict.lt_iff_lt.mp ((c.owner_mem s).1.trans_lt hs))
      (mem_Ico.mpr (c.owner_mem s))).2 l (mem_sdiff.mpr ⟨hi,hl⟩)
  · simp only [Loss.pad,ite_eq_right hi,Pi.zero_apply,amp,show ((0:ℝ),(0:ℝ)) = 0 from rfl,
      norm_zero]
    exact (cutoff_pos ..).le

theorem previous_energy (hs : s ≤ c.center M) :
    c.before.energyAt y.z s = update E (c.before.cost a R δ y.r) s :=
  update_unique y.energy_zero (fun _ => y.equations.account_step) (show s ≤ c.before.N from hs)

end Kirchhoff.Unified.Stage.Restore.Clock
