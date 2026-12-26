module

public import Unified.StageSample
public import Unified.StageEntry
public import Damping.SparseTrace

@[expose] public section

/-!
# Velocity and motion estimates at samples of the appended edge

The active size is estimated by the physical phase sum. The old
point of the prediction costs at most a cube of the cutoff, and
its relative frequency is at most one. No comparison of the two
durations is needed for the size estimates.
-/

noncomputable section
namespace Kirchhoff.Unified.Stage.Restore.Clock.Sample

open Cascade Cascade.Directions Damping.Waits Finset Damping.Arcs
open Damping.Sparse (runTrace)
open Forecast (Data Prediction sizes)

variable {σ : Type} {p M K W s : ℕ} [NeZero p] {c : Clock σ p (M+1)}
    {g : Forecast.Start} {a R β α μ A J E C H r d η T U : ℝ} {V ε loss : ℕ → ℝ}
    {ω : Label → ℝ} {γ : ℝ → ℝ} {q₀ : Forecast.Parameter}
    {X : Label → ℕ → Pair}
    {φ : ∀ e : Fin (M+1), ℤ → Forecast.Parameter → c.Axis e → Pair}
    {t : (c.forecastBox g X φ a R α μ A J E V K loss).box}
    {y : Run} {x : Loss.New M}
    (h : c.Sample g a R K (runTrace c β ω γ y) s x)

include h

omit [NeZero p] in
theorem elapsed : s-c.center M < c.out M + 1 + incoming c.short c.long (M+1) := by
  have hs : s < middle c.short c.long c.out (M+1) := (mem_Ico.mp h.edge).2
  rw [middle_succ,edgeSteps] at hs
  unfold center
  omega

omit [NeZero p] in
theorem forecast_state
    (hp : Prediction g.b g.P g.Q g.z (incoming c.short c.long M) W
      (incoming c.short c.long (M+1)) q₀ H r d η (sizes α c.short))
    (hw : Allowed c.short c.long W c.out) (hd : Data g.b H r (sizes α c.short))
    {i : Label} (hi : i ∈ x.b.old) :
    ‖x.s.z i‖ ≤ cutoff α c.short i.1 ∧ |x.b.ρ i| * ‖x.s.z i‖ ≤ 1 := by
  rw [h.state,h.data]
  rw [h.data] at hi
  have he : ‖(g.state (c.out M) (s-c.center M)).z i‖ ≤ cutoff α c.short i.1 ^ 2 :=
    Forecast.square_bound hd (hp.pairs _ (mem_Icc.mpr (hw M)) _ h.elapsed.le) i hi
  have hε : cutoff α c.short i.1 ≤ 1 := hd.cutoff i hi
  have hb := he.trans ((sq _).trans_le (mul_le_of_le_one_right (cutoff_pos ..).le hε))
  refine ⟨hb,(mul_le_of_le_one_left (norm_nonneg _) ?_).trans (hb.trans hε)⟩
  rw [abs_of_pos (hd.slow i hi).1]
  have h₂ : 1 ≤ (2:ℝ)*H := one_le_mul_of_one_le_of_one_le (by norm_num) hd.one
  exact (le_mul_of_one_le_left (hd.slow i hi).1.le
    (one_le_mul_of_one_le_of_one_le (by norm_num : (1:ℝ) ≤ 4) (one_le_pow₀ h₂))).trans
    (hd.slow i hi).2

variable (hl : c.Launched a R β ω (fun i => Real.sqrt β * γ (ω i)) ε t.val y)
include hl

theorem starts {i : Label} (hi : i ∈ x.b.old ∪ x.J) :
    amp (x.x i 0) (x.v i 0) ≤ cutoff α c.short i.1 ∧
    ‖(x.x i 0,x.v i 0) - x.s.z i‖ ≤
      Real.sqrt (cutoff α c.short i.1) * c.trialWeight a R α V K s := by
  obtain ⟨h₀,h₁⟩ := mem_Ico.mp h.edge
  have ha : i ∈ Restore.support (M+1) \ activeAt (c.owner s) := by
    rw [c.owner_eq h₀ h₁,mem_sdiff]
    refine ⟨?_,?_⟩
    · rw [← h.support,← h.modes]
      exact (mem_union.mp hi).elim
        (fun hu => subset_union_left (subset_union_right hu)) (fun hu => subset_union_right hu)
    · intro hv
      exact (mem_union.mp hi).elim (disjoint_left.mp x.apart hv)
        (disjoint_left.mp x.disjoint (subset_union_left hv))
  have hm := Launched.forecast_passive (t := t) hl h₁ ha
  rw [ite_eq_right (not_lt.mpr h₀)] at hm
  rw [h.position,h.velocity,h.state]
  exact hm

theorem sampling
    (hp : Prediction g.b g.P g.Q g.z (incoming c.short c.long M) W
      (incoming c.short c.long (M+1)) q₀ H r d η (sizes α c.short))
    (hw : Allowed c.short c.long W c.out) (hd : Data g.b H r (sizes α c.short))
    (he : x.H = H) (hu : H ≤ U^2) (ht : H ≤ T) (hc : ceiling C ≤ H)
    (hf : factor H H * C ≤ U) {B ρ D : Label → ℝ} {q : ℝ}
    (hy : Bounded (Restore.support (M+1)) β C (y.D s) q B ρ D (y.x s) (y.v s))
    (hs : y.D s ≤ H) : x.Sampling U T α c.short := by
  have hb : 0 ≤ factor H H := factor_nonneg (zero_le_one.trans hd.one) _
  refine ⟨?_,he.trans_le hu,?_,he.trans_le ht,?_,?_,
    fun _ hi => (h.starts (t := t) hl hi).1,
    fun _ hi => (h.forecast_state hp hw hd hi).1,fun _ hi => (h.forecast_state hp hw hd hi).2⟩
  · rw [he,h.time,h.coeff]
    exact hy.control.enlarge hc
  · rw [he,h.time]
    exact hs
  · rw [he]
    exact (le_mul_of_one_le_right hb hy.one).trans hf
  intro i hi
  rw [he,h.position,h.velocity]
  have hi' := active_subset (Nat.lt_succ_self M) hi
  refine (mul_le_mul_of_nonneg_left ?_ hb).trans hf
  change amp (y.x s i 0) (y.v s i 0) ≤ C
  have h₁ : y.x s i 0 ^ 2 ≤ mass (Restore.support (M+1)) (y.x s) 0 :=
    single_le_sum (f := fun k => y.x s k 0 ^ 2) (fun _ _ => sq_nonneg _) hi'
  have h₂ : y.v s i 0 ^ 2 ≤ mass (Restore.support (M+1)) (y.v s) 0 :=
    single_le_sum (f := fun k => y.v s k 0 ^ 2) (fun _ _ => sq_nonneg _) hi'
  exact le_of_sq_le_sq ((amp_sq_le ..).trans ((add_le_add h₁ h₂).trans
    ((hy.phase_le (Set.left_mem_Icc.mpr hy.time)).trans_eq (sq C).symm))) hy.toWindow.pos.le

end Kirchhoff.Unified.Stage.Restore.Clock.Sample
