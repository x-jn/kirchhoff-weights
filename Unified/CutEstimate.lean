module

public import Unified.CutUniform
public import Weights.CutTransfer

@[expose] public section

/-!
# The ideal transfer inequalities in the physical clock

The two frequency arguments are independent, so the same bound
includes the change from an ideal frequency to the chosen one.
-/

noncomputable section

namespace Kirchhoff.Unified.CutPeriod

open Filter Set Metric Modal Modal.Mark Cascade Cascade.MarkTemplates Cascade.Factors CutAssembly
open Weights Weights.CutReference

variable {a f g β E δ D : ℝ} {V : Set Key} {B : Fin 4 → Return}
    {y : Key → Pair} {T : Key → ℝ} {m : MovingMarks β E B V y T}
    {P : System a f g β E y T} {X : Four m P}

/-- One constant works for all frequencies, with either sign and
including frequency zero. The middle flight enters the first comparison. -/
theorem global_estimates (H : Room X δ D) :
    ∃ C : ℝ, 0 < C ∧
      ∀ r, ∀ q ∈ closedBall (β,E) δ, ∀ z ∈ closedBall (1 : Profile.Quad) δ,
      ∀ ρ σ : ℝ,
      (∀ q' ∈ closedBall (β,E) δ,
        (∀ i, ‖stepMatrix X r i (q,z) ρ - stepMatrix X r i (q',z) σ‖ ≤
          C * (|ρ| * ‖q-q'‖ + |ρ-σ|)) ∧
        ∀ d, ‖Directions.ofPairOp (matrix m P r d (q,z) ρ) -
          Directions.ofPairOp (matrix m P r d (q',z) σ)‖ ≤
            C * (|ρ| * ‖q-q'‖ + |ρ-σ|)) ∧
      ∀ d n, 0 < n →
        ‖stepMatrix X r (Reference.index d n) (q,z) ρ -
          Directions.ofPairOp (matrix m P r d (q,z) σ)‖ ≤
          C * (|ρ| * Real.exp (-δ*n) + |ρ-σ|) := by
  obtain ⟨C,hC,h⟩ := ((eventually_gt_atTop 0).and (compare_all H)).exists
  refine ⟨C,hC,?_⟩
  intro r q hq z hz ρ σ
  have hp : input a f g r (q,z) ∈ Old.inputs a f g β E r δ := ⟨(q,z),⟨hq,hz⟩,rfl⟩
  constructor
  · intro q' hq'
    have hp' : input a f g r (q',z) ∈ Old.inputs a f g β E r δ := ⟨(q',z),⟨hq',hz⟩,rfl⟩
    have he : ‖input a f g r (q,z) - input a f g r (q',z)‖ = ‖q-q'‖ := by
      rw [Prod.norm_def]
      change max ‖q-q'‖ ‖CutReference.rates a f g r z - CutReference.rates a f g r z‖ = _
      rw [sub_self,norm_zero,max_eq_left (norm_nonneg _)]
    rw [← he]
    refine ⟨(h r).steps _ hp _ hp' ρ σ,?_⟩
    intro d
    rw [← H.read_period r d hq hz ρ, ← H.read_period r d hq' hz σ]
    exact (h r).periods _ hp _ hp' ρ σ d
  · intro d n hn
    rw [← H.read_period r d hq hz σ]
    exact (h r).tails _ hp ρ σ d n hn

theorem transfer_at_fixed_frequency (H : Room X δ D) :
    ∃ C : ℝ, 0 < C ∧
      ∀ r, ∀ q ∈ closedBall (β,E) δ, ∀ z ∈ closedBall (1 : Profile.Quad) δ,
      ∀ ρ : ℝ, 0 ≤ ρ →
      (∀ q' ∈ closedBall (β,E) δ,
        (∀ i, ‖stepMatrix X r i (q,z) ρ - stepMatrix X r i (q',z) ρ‖ ≤ C * ρ * ‖q-q'‖) ∧
        ∀ d, ‖Directions.ofPairOp (matrix m P r d (q,z) ρ) -
          Directions.ofPairOp (matrix m P r d (q',z) ρ)‖ ≤ C * ρ * ‖q-q'‖) ∧
      ∀ d n, 0 < n →
        ‖stepMatrix X r (Reference.index d n) (q,z) ρ -
          Directions.ofPairOp (matrix m P r d (q,z) ρ)‖ ≤ C * ρ * Real.exp (-δ*n) := by
  obtain ⟨C,hC,h⟩ := global_estimates H
  refine ⟨C,hC,?_⟩
  intro r q hq z hz ρ hρ
  simpa only [sub_self,abs_zero,add_zero,abs_of_nonneg hρ,mul_assoc] using
    h r q hq z hz ρ ρ

theorem bounded (H : Room X δ D) :
    ∃ C : ℝ, 0 < C ∧
      ∀ r, ∀ q ∈ closedBall (β,E) δ, ∀ z ∈ closedBall (1 : Profile.Quad) δ,
      ∀ ρ : ℝ,
      (∀ i, ‖stepMatrix X r i (q,z) ρ‖ ≤ C) ∧
      ∀ d, ‖Directions.ofPairOp (matrix m P r d (q,z) ρ)‖ ≤ C := by
  obtain ⟨C,hC,h⟩ := ((eventually_gt_atTop 0).and (norm_nodes H)).exists
  refine ⟨C,hC,?_⟩
  intro r q hq z hz ρ
  have hp : input a f g r (q,z) ∈ Old.inputs a f g β E r δ := ⟨(q,z),⟨hq,hz⟩,rfl⟩
  constructor
  · exact fun i => h r (Cut.tag i) _ (Old.visit_mem (x := (X r).x) hp (n := i) rfl) ρ
  intro d
  rw [← H.read_period r d hq hz ρ]
  exact h r _ _ (end_mem H r d hp) ρ

theorem step_zero (X : Four m P) (r : Fin 4) (i : ℤ) (s : Parameters) :
    stepMatrix X r i s 0 = 1 :=
  (cutTransfer_zero (P r).b (Cut.tag i) (input a f g r s,(X r).x (input a f g r s) i)).trans
    (map_one Directions.ofPairOp)

theorem period_zero (m : MovingMarks β E B V y T) (P : System a f g β E y T)
    (r : Fin 4) (d : Bool) (s : Parameters) :
    Directions.ofPairOp (matrix m P r d s 0) = 1 := by
  simp only [CutReference.matrix,transfer_at_zero]
  exact map_one Directions.ofPairOp

/-- The index-zero flight has its own bound. It can be compared with
either of the two limiting periods without identifying its branch
with a return. -/
theorem including_flight (H : Room X δ D) :
    ∃ C : ℝ, 0 < C ∧
      ∀ r, ∀ q ∈ closedBall (β,E) δ, ∀ z ∈ closedBall (1 : Profile.Quad) δ,
      ∀ ρ : ℝ,
      (∀ i, ‖stepMatrix X r i (q,z) ρ - 1‖ ≤ C * |ρ|) ∧
      (∀ d, ‖Directions.ofPairOp (matrix m P r d (q,z) ρ) - 1‖ ≤ C * |ρ|) ∧
      ∀ d n, ‖stepMatrix X r (Reference.index d n) (q,z) ρ -
        Directions.ofPairOp (matrix m P r d (q,z) ρ)‖ ≤ C * |ρ| * Real.exp (-δ*n) := by
  obtain ⟨C,hC,h⟩ := global_estimates H
  refine ⟨C+C,add_pos hC hC,?_⟩
  intro r q hq z hz ρ
  have h₀ := (h r q hq z hz ρ 0).1 q hq
  simp only [step_zero,period_zero,sub_self,norm_zero,mul_zero,sub_zero,zero_add] at h₀
  have hc : C * |ρ| ≤ (C+C) * |ρ| :=
    mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hC.le) (abs_nonneg _)
  refine ⟨fun i => (h₀.1 i).trans hc,fun d => (h₀.2 d).trans hc,?_⟩
  intro d n
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst n
    rw [Nat.cast_zero,mul_zero,Real.exp_zero,mul_one,add_mul]
    refine (norm_sub_le_norm_sub_add_norm_sub _ 1 _).trans (add_le_add (h₀.1 _) ?_)
    rw [norm_sub_rev]
    exact h₀.2 d
  · have hu := (h r q hq z hz ρ ρ).2 d n hn
    rw [sub_self,abs_zero,add_zero,← mul_assoc] at hu
    exact hu.trans (mul_le_mul_of_nonneg_right hc (Real.exp_pos _).le)

end Kirchhoff.Unified.CutPeriod
