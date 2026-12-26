module

public import Kirchhoff.Dynamics.MarkReturn
public import Kirchhoff.Cascade.ModalTail

@[expose] public section

/-!
# Exponential tails in marked coordinates and physical time

A geometric estimate for the independent pairs on a section gives a
geometric estimate for the full recovered state and for the signed
inter-return time. The estimate allows an arbitrary finite initial
segment. The past tail is traversed backwards through a forward branch,
so its limiting duration has the opposite sign.
-/

noncomputable section

open Set Filter
open scoped Topology ContDiff

namespace Kirchhoff.Cascade.SectionTail

/-- Fill in a finite exceptional prefix by increasing the constant. -/
private theorem bound_prefix {g : ℕ → ℝ} {C q : ℝ} (hc : 0 ≤ C) (hq : 0 < q)
    (h : ∀ᶠ n in atTop, g n ≤ C * q^n) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ n : ℕ, g n ≤ D * q^n := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 h
  let W := ∑ i ∈ Finset.range N, |g i| / q^i
  have hW : 0 ≤ W := Finset.sum_nonneg fun i _ => by positivity
  refine ⟨C + W, by positivity, fun n => ?_⟩
  by_cases hn : N ≤ n
  · exact (hN n hn).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hW)
      (pow_nonneg hq.le _))
  · have he : |g n| / q^n ≤ W := Finset.single_le_sum
      (f := fun i => |g i| / q^i) (fun i _ => by positivity)
      (Finset.mem_range.mpr (lt_of_not_ge hn))
    exact (le_abs_self _).trans ((div_le_iff₀ (pow_pos hq _)).mp
      (he.trans (le_add_of_nonneg_left hc)))


/-- A differentiable observable has the same geometric rate on an orbit
that approaches the base point. Eventual equalities suffice. -/
theorem geometric_image {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {x : E} {f : E → F}
    {u : ℕ → E} {v : ℕ → F} {C q : ℝ}
    (hf : DifferentiableAt ℝ f x) (hc : 0 ≤ C) (hq : 0 < q) (hq' : q < 1)
    (hu : ∀ᶠ n in atTop, ‖u n - x‖ ≤ C * q^n)
    (hv : ∀ᶠ n in atTop, v n = f (u n)) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ n : ℕ, ‖v n - f x‖ ≤ D * q^n := by
  have hdec : Tendsto (fun n : ℕ => C * q^n) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one hq.le hq').const_mul C
  have ht : Tendsto u atTop (𝓝 x) :=
    tendsto_iff_norm_sub_tendsto_zero.mpr
      (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdec
        (Eventually.of_forall fun n => norm_nonneg _) hu)
  obtain ⟨L, hL, h⟩ := hf.isBigO_sub.exists_nonneg
  apply bound_prefix (mul_nonneg hL hc) hq
  filter_upwards [hu, hv, ht.eventually h.bound] with n hn hnv hnf
  rw [hnv, mul_assoc]
  exact hnf.trans (mul_le_mul_of_nonneg_left hn hL)

end Kirchhoff.Cascade.SectionTail

namespace Kirchhoff.Modal.Mark.Branch

open Cascade

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {r : ι} {p : Params r}
  (b : Branch r r) {w : ℕ → Coords r} {z : State ι} {τ : ℕ → ℝ}

/-- Physical cut times in the forward direction. -/
def forwardTimes (a : (ℝ × ℝ) × (ι → ℝ)) (w : ℕ → Coords r) (s : ℝ) (n : ℕ) : ℝ :=
  s + ∑ j ∈ Finset.range n, b.time (a,w j)

/-- Physical cut times in the reverse direction. Only the positive
forward-branch times are needed to define these cuts. -/
def backwardTimes (a : (ℝ × ℝ) × (ι → ℝ)) (w : ℕ → Coords r) (s : ℝ) (n : ℕ) : ℝ :=
  s - ∑ j ∈ Finset.range n, b.time (a,w (j + 1))

variable (a : (ℝ × ℝ) × (ι → ℝ)) (s : ℝ)

theorem forwardTimes_step (w : ℕ → Coords r) (n : ℕ) :
    b.forwardTimes a w s (n + 1) = b.forwardTimes a w s n + b.time (a,w n) := by
  rw [forwardTimes, forwardTimes, Finset.sum_range_succ, add_assoc]

theorem backwardTimes_step (w : ℕ → Coords r) (n : ℕ) :
    b.backwardTimes a w s (n + 1) = b.backwardTimes a w s n - b.time (a,w (n + 1)) := by
  rw [backwardTimes, backwardTimes, Finset.sum_range_succ, sub_sub]


/-- A forward sequence of section hits is one physical trajectory. -/
theorem forwardTimes_flow (h₀ : flow a.1.1 a.2 z s = start (a,w 0))
    (hs : ∀ n, (a,w n) ∈ b.source) (hstep : ∀ n, b.flight a (w n) = w (n + 1))
    (n : ℕ) : flow a.1.1 a.2 z (b.forwardTimes a w s n) = start (a,w n) := by
  induction n with
  | zero => simpa [forwardTimes] using h₀
  | succ n ih =>
    rw [forwardTimes_step, flow_add, ih]
    have he : b.advance (a,w n) = (a,w (n+1)) := Prod.ext rfl (hstep n)
    rw [← he, b.start_advance (hs n)]
    rfl

/-- A backward sequence of section hits is one physical trajectory.
The inverse identity uses the physical flow at a negative duration. -/
theorem backwardTimes_flow (h₀ : flow a.1.1 a.2 z s = start (a,w 0))
    (hs : ∀ n : ℕ, (a,w (n+1)) ∈ b.source) (hstep : ∀ n, b.flight a (w (n + 1)) = w n)
    (n : ℕ) : flow a.1.1 a.2 z (b.backwardTimes a w s n) = start (a,w n) := by
  induction n with
  | zero => simpa [backwardTimes] using h₀
  | succ n ih =>
    rw [backwardTimes_step, sub_eq_add_neg, flow_add, ih]
    have he : b.advance (a,w (n+1)) = (a,w n) := Prod.ext rfl (hstep n)
    rw [← he]
    change arc (b.advance (a,w (n+1))) (-b.time (a,w (n+1))) = _
    rw [b.arc_advance (hs n), add_neg_cancel, arc, flow_zero]

/-- A fixed section point really closes at the selected physical time. -/
theorem periodic_start (hp : p ∈ b.source) (hfix : b.map p = p.2) :
    flow p.1.1.1 p.1.2 (start p) (b.time p) = start p := by
  have he : b.advance p = p := Prod.ext rfl hfix
  exact (b.start_advance hp).symm.trans (congrArg start he)

theorem forwardTimes_strictMono (hpos : ∀ n, 0 < b.time (a,w n)) :
    StrictMono (b.forwardTimes a w s) := by
  refine strictMono_nat_of_lt_succ fun n => ?_
  rw [forwardTimes_step]
  exact lt_add_of_pos_right _ (hpos n)

theorem backwardTimes_strictAnti (hpos : ∀ n : ℕ, 0 < b.time (a,w (n+1))) :
    StrictAnti (b.backwardTimes a w s) := by
  refine strictAnti_nat_of_succ_lt fun n => ?_
  rw [backwardTimes_step]
  exact sub_lt_self _ (hpos n)


variable {C q : ℝ}

/-- Only eventual agreement with the chart is needed, since an initial
segment of the tail can be included in the prefactor. -/
private theorem returns_of_observable {T : ℝ} {y : State ι}
    {f : Coords r → State ι × ℝ} (hf : DifferentiableAt ℝ f p.2) (hf₀ : f p.2 = (y,T))
    (hc : 0 ≤ C) (hq : 0 ≤ q) (hq' : q < 1)
    (hw : ∀ᶠ n in atTop, ‖w n - p.2‖ ≤ C * q^n)
    (he : ∀ᶠ n in atTop, (flow p.1.1.1 p.1.2 z (τ n), τ (n+1) - τ n) = f (w n)) :
    ModalTail.Returns p.1.1.1 p.1.2 z y τ T := by
  let q' := if 0 < q then q else 1 / 2
  have hqp : 0 < q' := by unfold q'; split <;> linarith
  have hq1 : q' < 1 := by unfold q'; split <;> linarith
  have hqq : q ≤ q' := by unfold q'; split <;> linarith
  have h' : ∀ᶠ n in atTop, ‖w n - p.2‖ ≤ C * q'^n :=
    hw.mono fun n hn => hn.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hq hqq n) hc)
  obtain ⟨D, hD, h⟩ := SectionTail.geometric_image hf hc hqp hq1 h' he
  refine ⟨D, q', hD, hqp.le, hq1, fun n => ?_, fun n => ?_⟩
  · have hn := h n
    rw [hf₀, Prod.norm_def, max_le_iff] at hn
    exact hn.1
  · have hn := h n
    rw [hf₀, Prod.norm_def, max_le_iff] at hn
    exact hn.2

/-- At a forward cut the current state and the next duration are smooth
functions of the current section point. -/
theorem returns_forward (hp : p ∈ b.source)
    (hc : 0 ≤ C) (hq : 0 ≤ q) (hq' : q < 1)
    (hw : ∀ᶠ n in atTop, ‖w n - p.2‖ ≤ C * q^n)
    (hz : ∀ᶠ n in atTop, flow p.1.1.1 p.1.2 z (τ n) = start (p.1,w n))
    (ht : ∀ᶠ n in atTop, τ (n+1) - τ n = b.time (p.1,w n)) :
    ModalTail.Returns p.1.1.1 p.1.2 z (start p) τ (b.time p) := by
  have hd := ((contDiffAt_start (b.valid hp)).prodMk (b.contDiffAt_time hp)).comp p.2
    ((contDiffAt_const (c := p.1)).prodMk contDiffAt_id)
  refine returns_of_observable (p := p)
    (f := fun x => (start (p.1,x), b.time (p.1,x))) (hd.differentiableAt (by simp))
    rfl hc hq hq' hw ?_
  filter_upwards [hz, ht] with n hn hn' using Prod.ext hn hn'


/-- Viewed from the cut towards the past, a forward return is traversed
backwards. The current state is the endpoint of the next indexed hit. -/
theorem returns_backward (hp : p ∈ b.source) (hfix : b.map p = p.2)
    (hc : 0 ≤ C) (hq : 0 ≤ q) (hq' : q < 1)
    (hw : ∀ᶠ n in atTop, ‖w n - p.2‖ ≤ C * q^n)
    (hz : ∀ᶠ n in atTop, flow p.1.1.1 p.1.2 z (τ n) = start (p.1,w n))
    (ht : ∀ᶠ n in atTop, τ (n+1) - τ n = -b.time (p.1,w (n+1))) :
    ModalTail.Returns p.1.1.1 p.1.2 z (start p) τ (-b.time p) := by
  have hd := ((b.contDiffAt_hit hp).prodMk (b.contDiffAt_time hp).neg).comp p.2
    ((contDiffAt_const (c := p.1)).prodMk contDiffAt_id)
  have hw' : ∀ᶠ n in atTop, ‖w (n+1) - p.2‖ ≤ C * q^n := by
    filter_upwards [(tendsto_add_atTop_nat 1).eventually hw] with n hn
    refine hn.trans ?_
    rw [pow_succ, ← mul_assoc]
    exact mul_le_of_le_one_right (by positivity) hq'.le
  refine returns_of_observable (p := p) (w := fun n => w (n+1))
    (f := fun x => (b.hit (p.1,x), -b.time (p.1,x))) (hd.differentiableAt (by simp))
    (Prod.ext (b.periodic_start hp hfix) rfl) hc hq hq' hw' ?_
  filter_upwards [(tendsto_add_atTop_nat 1).eventually hz, ht] with n hn hn'
  refine Prod.ext ?_ hn'
  change flow _ _ z (τ n) = b.hit (p.1,w (n+1))
  rw [show τ n = τ (n+1) + b.time (p.1,w (n+1)) by linarith, flow_add, hn]
  rfl


theorem forwardTimes_returns (hp : p ∈ b.source)
    (hc : 0 ≤ C) (hq : 0 ≤ q) (hq' : q < 1)
    (hw : ∀ᶠ n in atTop, ‖w n - p.2‖ ≤ C * q^n)
    (h₀ : flow p.1.1.1 p.1.2 z s = start (p.1,w 0))
    (hs : ∀ n, (p.1,w n) ∈ b.source) (hstep : ∀ n, b.flight p.1 (w n) = w (n+1)) :
    ModalTail.Returns p.1.1.1 p.1.2 z (start p)
      (b.forwardTimes p.1 w s) (b.time p) := by
  apply b.returns_forward hp hc hq hq' hw
    (Eventually.of_forall (b.forwardTimes_flow p.1 s h₀ hs hstep))
  exact Eventually.of_forall fun n => by rw [forwardTimes_step, add_sub_cancel_left]

theorem backwardTimes_returns (hp : p ∈ b.source) (hfix : b.map p = p.2)
    (hc : 0 ≤ C) (hq : 0 ≤ q) (hq' : q < 1)
    (hw : ∀ᶠ n in atTop, ‖w n - p.2‖ ≤ C * q^n)
    (h₀ : flow p.1.1.1 p.1.2 z s = start (p.1,w 0))
    (hs : ∀ n : ℕ, (p.1,w (n+1)) ∈ b.source)
    (hstep : ∀ n, b.flight p.1 (w (n+1)) = w n) :
    ModalTail.Returns p.1.1.1 p.1.2 z (start p)
      (b.backwardTimes p.1 w s) (-b.time p) := by
  apply b.returns_backward hp hfix hc hq hq' hw
    (Eventually.of_forall (b.backwardTimes_flow p.1 s h₀ hs hstep))
  exact Eventually.of_forall fun n => by rw [backwardTimes_step]; ring

end Kirchhoff.Modal.Mark.Branch
