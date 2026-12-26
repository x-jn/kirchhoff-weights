module

public import Kirchhoff.Slow.LocalFlow
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.FinCases

@[expose] public section

/-!
# Realization of lifted flights by the physical flow

Numbering the three modes is arbitrary. A single permutation places the
displacements, velocities and frequencies in the same order. Along the
whole flight the packed lifted solution agrees with the unique physical
solution. Conservation of energy and the two invariant planes then follow
without any condition on the sign of the detuning.
-/

noncomputable section

open Set Real
open scoped ContDiff

namespace Kirchhoff.Slow.PhysicalLift

open Coordinates hiding sq sq_nonneg angle gap
open Rotation

abbrev Triple := Modal.State (Fin 3)
abbrev Order := Equiv.Perm (Fin 3)

def select (w : State) : Fin 3 → Pair := ![w.1.1, w.1.2, w.2]

def pack (σ : Order) (w : State) : Triple :=
  (fun i => (select w (σ i)).1, fun i => (select w (σ i)).2)

def frequencies (σ : Order) (h g δ ε : ℝ) (i : Fin 3) : ℝ :=
  ![h, (1 + ε ^ 2) * h, g + ε ^ 2 * δ] (σ i)

/-- The linear packing map is useful also for tangent vectors. -/
def packMap (σ : Order) : State →L[ℝ] Triple :=
  LinearMap.toContinuousLinearMap {
    toFun := pack σ
    map_add' := by
      intro x y
      ext i <;> simp only [pack, Prod.fst_add, Prod.snd_add, Pi.add_apply] <;>
        generalize σ i = j <;> fin_cases j <;> rfl
    map_smul' := by
      intro a y
      ext i <;> simp only [pack, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, RingHom.id_apply] <;>
        generalize σ i = j <;> fin_cases j <;> rfl
  }

@[simp] theorem packMap_apply (σ : Order) (w : State) : packMap σ w = pack σ w := rfl

theorem pack_injective (σ : Order) : Function.Injective (pack σ) := by
  intro x y h
  have he (i : Fin 3) : select x i = select y i := by
    have hs := congrArg (fun z : Triple => (z.1 (σ.symm i), z.2 (σ.symm i))) h
    simpa [pack] using hs
  exact Prod.ext (Prod.ext (he 0) (he 1)) (he 2)

theorem sum_select (σ : Order) (w : State) (u : Pair → ℝ) :
    ∑ i, u (select w (σ i)) = u w.1.1 + u w.1.2 + u w.2 := by
  rw [Equiv.sum_comp σ (fun j => u (select w j))]
  simp [Fin.sum_univ_succ, select, add_assoc]

theorem coeff_pack (σ : Order) (β : ℝ) (w : State) :
    Modal.coeff β (pack σ w) = β + (w.1.1.1 ^ 2 + w.1.2.1 ^ 2 + w.2.1 ^ 2) :=
  congrArg (β + ·) (sum_select σ w (fun x => x.1 ^ 2))

theorem energy_pack (σ : Order) (β : ℝ) (w : State) :
    Modal.energy β (pack σ w) = physicalEnergy β w := by
  simp only [Modal.energy, pack, sum_select σ w (fun x => x.1 ^ 2),
    sum_select σ w (fun x => x.2 ^ 2)]
  rfl

theorem field_pack (σ : Order) (β h g δ ε : ℝ) (w : State) :
    pack σ (physical β h g δ ε w) = Modal.field β (frequencies σ h g δ ε) (pack σ w) := by
  rw [Modal.field, coeff_pack]
  ext i <;> simp only [frequencies, pack] <;>
    generalize σ i = j <;> fin_cases j <;> rfl

end Kirchhoff.Slow.PhysicalLift

namespace Kirchhoff.Slow.Arc

open Coordinates hiding sq sq_nonneg angle gap
open Rotation PhysicalLift

variable {β h g δ ε T : ℝ} {z : ℝ → State}

theorem Solves.eqOn_flow (hz : Solves β h g δ ε z T) (σ : Order) :
    EqOn (fun t => pack σ (lift ε (z t)))
      (Modal.flow β (frequencies σ h g δ ε) (pack σ (lift ε (z 0)))) (uIcc 0 T) := by
  refine Modal.eqOn_flow ordConnected_uIcc left_mem_uIcc rfl ?_
  intro t ht
  rw [← field_pack]
  exact (packMap σ).hasFDerivAt.comp_hasDerivAt t ((LocalFlow.trajectory_iff.mpr hz).physical ht)

theorem Solves.flow (hz : Solves β h g δ ε z T) (σ : Order) :
    pack σ (lift ε (z T)) =
      Modal.flow β (frequencies σ h g δ ε) (pack σ (lift ε (z 0))) T :=
  hz.eqOn_flow σ right_mem_uIcc

theorem Solves.energy (hz : Solves β h g δ ε z T) :
    physicalEnergy β (lift ε (z T)) = physicalEnergy β (lift ε (z 0)) := by
  rw [← energy_pack 1, hz.flow, Modal.energy_flow, energy_pack]

theorem Solves.pair_zero_iff (hz : Solves β h g δ ε z T) (i : Fin 3) :
    select (lift ε (z T)) i = 0 ↔ select (lift ε (z 0)) i = 0 := by
  have hv := Modal.flow_pair_zero_iff β (frequencies 1 h g δ ε) (pack 1 (lift ε (z 0))) i T
  rw [← hz.flow] at hv
  simpa only [Prod.ext_iff, Prod.fst_zero, Prod.snd_zero, pack, Equiv.Perm.one_apply] using hv

/-- If a physical pair vanishes, the auxiliary axis is zero. The large
axis does not vanish, so one of the angular factors is zero. -/
theorem field_slow_of_absent {w : State} (hw : (ε, w) ∈ valid)
    (ha : (lift ε w).1.1 = 0 ∨ (lift ε w).1.2 = 0) :
    (field β h g δ ε w).1.2 = 0 := by
  have hn : w.1.1 ≠ 0 := by
    intro hq
    have hp : 0 < Coordinates.sq w.1.1 := hw.1
    simp [hq, Coordinates.sq] at hp
  have hd : ε * w.1.2.2 = 0 := by
    rw [← det_chart ε w.1 hw.1.ne']
    change det (lift ε w).1.1 (lift ε w).1.2 = 0
    rcases ha with h₀ | h₀ <;> simp [det, h₀]
  have hp : aux ε w.1.1 w.1.2.2 = 0 := by simp [aux, hd]
  have ht : cos w.1.2.1 = 0 ∨ sin w.1.2.1 = 0 := by
    simpa [lift, chart, mix, hp, smul_eq_zero, hn] using ha
  rcases ht with h₀ | h₀ <;>
    simp [field, hp, h₀, Rotation.angle, moment, drift, mix, dot, osc, Prod.mk_zero_zero]

/-- The slow increment vanishes exactly on either of the two distinguished
planes. This also includes the limiting increment at zero detuning. -/
theorem Solves.integrated_plane (hz : Solves β h g δ ε z T)
    (hη : (z 0).1.2 = (0, 0) ∨ (z 0).1.2 = (π / 2, 0)) :
    integrated β h g δ ε z T = 0 := by
  by_cases he : ε = 0
  · subst ε
    rw [hz.integrated_zero]
    rcases hη with h₀ | h₀ <;> simp [h₀, Prod.mk_zero_zero]
  have ha : (lift ε (z 0)).1.1 = 0 ∨ (lift ε (z 0)).1.2 = 0 := by
    have hx : (z 0).1 = ((z 0).1.1, (z 0).1.2) := rfl
    change (chart ε (z 0).1).1 = 0 ∨ (chart ε (z 0).1).2 = 0
    rw [hx]
    rcases hη with h₀ | h₀ <;> simp [h₀]
  have hr (t : ℝ) (ht : t ∈ uIcc 0 T) : rate β h g δ ε (z t) = 0 := by
    have ht' : (lift ε (z t)).1.1 = 0 ∨ (lift ε (z t)).1.2 = 0 := by
      rcases ha with h₀ | h₀
      · exact Or.inl (((hz.restrict ht).pair_zero_iff 0).mpr h₀)
      · exact Or.inr (((hz.restrict ht).pair_zero_iff 1).mpr h₀)
    have hv := hz t ht
    have hh : (field β h g δ ε (z t)).1.2 = 0 := field_slow_of_absent hv.1 ht'
    rw [field_slow _ _ _ _ _ _ hv.1, smul_eq_zero] at hh
    exact hh.resolve_left he
  unfold integrated
  rw [intervalIntegral.integral_congr (g := fun _ : ℝ => (0 : Pair)) (fun t ht => hr t ht)]
  simp

theorem Solves.plane (hz : Solves β h g δ ε z T)
    (hη : (z 0).1.2 = (0, 0) ∨ (z 0).1.2 = (π / 2, 0))
    {t : ℝ} (ht : t ∈ uIcc 0 T) : (z t).1.2 = (z 0).1.2 := by
  rw [(hz.restrict ht).update, (hz.restrict ht).integrated_plane hη, smul_zero, add_zero]

end Kirchhoff.Slow.Arc
