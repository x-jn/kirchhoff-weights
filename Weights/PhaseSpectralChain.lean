module

public import Weights.PhaseShots

@[expose] public section

/-!
# Finite physical-time estimates for a general frequency family

Each edge has its own positive lower bound. The upper bound for the
whole interval and the total loss use the same summable majorant,
without any restriction to integral frequencies.
-/

noncomputable section
namespace Kirchhoff.Weights.Phase.ChainBounds

open Cascade Unified Unified.Join Duration Set Damping.Arcs
open Damping.Waits (middle_four middle_strictMono nodeGen nodeGen_of_edge)
variable {R a d T L α β E μ : ℝ} {U S H : ℕ → ℝ} {out : ℕ → ℕ} {N W m : ℕ}
    {ω δ : Label → ℝ} {C : Chain β ω δ (boundary S H out N)}

def times (S H : ℕ → ℝ) (out : ℕ → ℕ) {n : ℕ} (C : Chain β ω δ n) (m : ℕ) :=
  start C.step (Damping.Waits.middle S H out m)

theorem times_zero : times S H out C 0 = 0 := by
  simp [times,Damping.Waits.middle,Damping.Waits.nodeStart]

theorem times_end : times S H out C (4*N) = start C.step (boundary S H out N) := by
  rw [times,middle_four]; rfl

theorem nonempty (hN : 0 < N) (S H : ℕ → ℝ) (out : ℕ → ℕ) : 0 < boundary S H out N :=
  (boundary_zero S H out) ▸ (boundary_strict S H out hN)

theorem middle_le (hm : m ≤ 4*N) :
    Damping.Waits.middle S H out m ≤ boundary S H out N :=
  (middle_strictMono S H out).monotone hm |>.trans_eq (middle_four S H out N)

theorem within (hm : m < 4*N) {t : ℝ}
    (ht : t ∈ Ico (times S H out C m) (times S H out C (m+1))) :
    t ∈ Icc 0 (start C.step (boundary S H out N)) := by
  have h₀ : 0 ≤ start C.step (Damping.Waits.middle S H out m) := by
    simpa using start_mono C.step_nn (Nat.zero_le (Damping.Waits.middle S H out m))
  exact ⟨h₀.trans ht.1,ht.2.le.trans (start_mono C.step_nn (middle_le hm))⟩

variable (g : ChainBounds a R d T L α E μ U S H out N C)

include g

theorem step_lower (hw : Stage.Schedule a R U S H) (hm : m < 4*N) :
    times S H out C m + lo R a d (m/4) ≤ times S H out C (m+1) := by
  have hh := middle_strictMono S H out (Nat.lt_succ_self m)
  have hs := hh.trans_le (middle_le hm)
  refine le_trans ?_ (start_mono C.step_nn (show Damping.Waits.middle S H out m + 1 ≤ _ from hh))
  rw [times,start_succ,C.step_eq hs,g.units _ hs,nodeGen_of_edge S H out le_rfl hh]
  exact add_le_add le_rfl (div_le_div_of_nonneg_right (g.durations _ hs).1
    (freq_positive hw _).le)

theorem end_upper (hw : Stage.Schedule a R U S H) (hp : Stage.Allowed S H W out)
    (hT : 0 < T) :
    start C.step (boundary S H out N) ≤ T * (Stage.count W * Stage.total a R U H) := by
  refine paid_bound hw hp hT.le ?_
  intro s hs
  rw [C.step_eq hs,g.units _ hs,Stage.radius,Damping.Waits.err,← mul_div_assoc]
  exact div_le_div_of_nonneg_right ((g.durations _ hs).2.trans
    (le_mul_of_one_le_right hT.le (hw.one _))) (freq_positive hw _).le

theorem loss_upper (hw : Stage.Schedule a R U S H) (hp : Stage.Allowed S H W out)
    (hL : 0 ≤ L) (hT : 0 < T) :
    start C.paid (boundary S H out N) ≤
      4 * ceiling L * T * (Stage.count W * Stage.total a R U H) := by
  have hz := hL.trans (ceiling_ge hL)
  exact paid_bound hw hp (by positivity)
    (fun s hs => (g.windows s hs).pay (g.durations s hs).2)

theorem endpoint (hN : 0 < N) :
    energy C.I β C.motion.X C.motion.V (start C.step (boundary S H out N)) +
      start C.paid (boundary S H out N) = E := by
  have hn := nonempty hN S H out
  let s := boundary S H out N - 1
  have hs : s < boundary S H out N := Nat.sub_lt hn one_pos
  have he : s+1 = boundary S H out N := Nat.sub_add_cancel hn
  have ht : start C.step (s+1) ∈ C.cell s :=
    right_mem_Icc.mpr (start_mono C.step_nn (Nat.le_succ s))
  have hy : C.localTime s (start C.step (s+1)) = C.D s :=
    clock_right (C.unit_pos _ hs) (C.next_time hs)
  refine (congrArg (fun n => energy C.I β C.motion.X C.motion.V (start C.step n) +
    start C.paid n) he.symm).trans ?_
  rw [C.motion.energy_cell hs ht,hy,start_succ]
  linarith only [C.account hs,C.balance hs,g.initial hN]

theorem initial_modes (hN : 0 < N) {i : Label} (hi : i ∈ C.I) (hi₁ : 1 ≤ i.1)
    (hi₂ : i ≠ (1,.F)) :
    C.motion.X i 0 ^ 2 + C.motion.V i 0 ^ 2 ≤ (4 * Real.exp (-μ * H (i.1-1))) ^ 2 := by
  have hz := C.motion.initial_cell (nonempty hN S H out) hi
  rw [hz.1,hz.2]
  exact g.prepared _ hi₁ hi₂ hi

theorem inactive (hm : m < 4*N) {t : ℝ}
    (ht : t ∈ Ico (times S H out C m) (times S H out C (m+1)))
    {i : Label} (hi : i ∈ C.I) (hn : i ∉ activeAt m) :
    ‖(C.motion.X i t,C.motion.V i t)‖ ≤ envelope (factor (ceiling L) T) α S i := by
  obtain ⟨s,hs,ht'⟩ := covers_in (c := start C.step)
    (middle_strictMono S H out (Nat.lt_succ_self m)) (Ico_subset_Icc_self ht)
  have hs' := (Finset.mem_Ico.mp hs).2.trans_le (middle_le hm)
  have hy := C.motion.reads s hs' i hi t ht'
  rw [hy.1,hy.2,Prod.norm_mk,Real.norm_eq_abs,Real.norm_eq_abs,max_le_iff]
  exact (g.windows _ hs').component (g.durations _ hs').2 hi
    (g.passive_nodes m hm s hs i hi hn) (C.localTime_mem hs' ht')

end Kirchhoff.Weights.Phase.ChainBounds
