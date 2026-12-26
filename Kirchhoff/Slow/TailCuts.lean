module

public import Kirchhoff.Slow.Grouping

@[expose] public section

/-!
# A simultaneous cut of two periodic tails

A grid fixes the phase and the number of elementary hits per physical
period separately on the two tails. The central flight becomes arbitrarily
long using only the positive left period limit and nonnegative durations.
-/

noncomputable section

open Filter Topology

namespace Kirchhoff.Slow.TailCuts

open Matching (Partition)

def elapsed (τ : ℤ → ℝ) (d : ℤ) (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range n, τ (d + i)

theorem elapsed_add (τ : ℤ → ℝ) (d : ℤ) (m n : ℕ) :
    elapsed τ d (m+n) = elapsed τ d m + elapsed τ (d+m) n := by
  simp only [elapsed, Finset.sum_range_add, Nat.cast_add, add_assoc]

theorem elapsed_nonneg {τ : ℤ → ℝ} (hτ : ∀ i, 0 ≤ τ i) (d : ℤ) (n : ℕ) :
    0 ≤ elapsed τ d n := Finset.sum_nonneg (fun _ _ => hτ _)

structure Grid where
  left : ℤ → ℤ
  right : ℤ → ℤ
  l : ℕ
  r : ℕ
  hl : 0 < l
  hr : 0 < r
  left_step : ∀ k, left (k+1) = left k + l
  right_step : ∀ k, right (k+1) = right k + r

variable (g : Grid)

def Grid.span (k : ℤ) := (g.right k - g.left (-k)).toNat

theorem Grid.left_mono : StrictMono g.left := by
  apply strictMono_int_of_lt_succ
  intro k
  rw [g.left_step]
  exact lt_add_of_pos_right _ (Int.natCast_pos.mpr g.hl)

theorem Grid.right_mono : StrictMono g.right := by
  apply strictMono_int_of_lt_succ
  intro k
  rw [g.right_step]
  exact lt_add_of_pos_right _ (Int.natCast_pos.mpr g.hr)


theorem Grid.left_limit : Tendsto g.left atBot atBot := by
  apply g.left_mono.monotone.tendsto_atBot_atBot
  intro b
  let a := (g.left 0 - b).toNat
  have h := (show Partition from ⟨g.left, g.left_mono⟩).grows (-a) a
  change g.left (-a) + a ≤ g.left (-(a : ℤ) + a) at h
  rw [neg_add_cancel] at h
  exact ⟨-a, by omega⟩

theorem Grid.right_limit : Tendsto g.right atTop atTop := by
  apply g.right_mono.monotone.tendsto_atTop_atTop
  intro b
  let a := (b - g.right 0).toNat
  have h := (show Partition from ⟨g.right, g.right_mono⟩).grows 0 a
  change g.right 0 + a ≤ g.right (0+a) at h
  rw [zero_add] at h
  exact ⟨a, by omega⟩

theorem Grid.gap : ∀ᶠ k in atTop, g.left (-k) < g.right k := by
  have hl : Tendsto (fun k => g.left (-k)) atTop atBot :=
    g.left_limit.comp tendsto_neg_atTop_atBot
  filter_upwards [hl.eventually (eventually_lt_atBot 0),
    g.right_limit.eventually (eventually_ge_atTop 0)] with k hk hk'
  exact hk.trans_le hk'

theorem Grid.left_prev (k : ℤ) : g.left (-(k+1)) + g.l = g.left (-k) := by
  rw [← g.left_step, show -(k+1) + 1 = -k by omega]

theorem Grid.span_step (k : ℤ) (hk : g.left (-k) < g.right k) :
    g.span (k+1) = g.l + g.span k + g.r := by
  have h := g.left_prev k
  unfold span
  rw [g.right_step]
  omega

def Grid.middle (τ : ℤ → ℝ) (k : ℤ) : ℝ := elapsed τ (g.left (-k)) (g.span k)

theorem Grid.middle_step (τ : ℤ → ℝ) (k : ℤ) (hk : g.left (-k) < g.right k) :
    g.middle τ (k+1) = elapsed τ (g.left (-(k+1))) g.l + g.middle τ k +
      elapsed τ (g.right k) g.r := by
  have h₁ : g.left (-(k+1)) + ((g.l + g.span k : ℕ) : ℤ) = g.right k := by
    rw [Nat.cast_add, ← add_assoc, g.left_prev]
    unfold span
    omega
  rw [middle, g.span_step k hk, elapsed_add, h₁, elapsed_add, g.left_prev, middle]


theorem Grid.diverges {τ : ℤ → ℝ} (hτ : ∀ i, 0 < τ i) {L : ℝ} (hL : 0 < L)
    (hl : Tendsto (fun k => elapsed τ (g.left k) g.l) atBot (𝓝 L)) :
    Tendsto (g.middle τ) atTop atTop := by
  have hg : Tendsto (fun k : ℤ => -(k+1)) atTop atBot := by
    apply tendsto_atBot.mpr
    intro b
    filter_upwards [eventually_ge_atTop (-b)] with k hk
    omega
  obtain ⟨k, hk⟩ := eventually_atTop.mp
    (g.gap.and ((hl.comp hg).eventually_const_lt (half_lt_self hL)))
  have hb (n : ℕ) : g.middle τ k + n * (L/2) ≤ g.middle τ (k+n) := by
    induction n with
    | zero => simp
    | succ n ih =>
      obtain ⟨ha, hc⟩ := hk (k+n) (by omega)
      change L/2 < elapsed τ (g.left (-(k+n+1))) g.l at hc
      rw [Nat.cast_succ, Nat.cast_succ, ← add_assoc k, g.middle_step τ _ ha]
      linarith only [ih, hc, elapsed_nonneg (fun i => (hτ i).le) (g.right (k+n)) g.r]
  apply tendsto_atTop.mpr
  intro B
  obtain ⟨n, hn⟩ := exists_nat_gt ((B - g.middle τ k) / (L/2))
  have h₁ := (div_lt_iff₀ (half_pos hL)).mp hn
  filter_upwards [eventually_ge_atTop (k+n)] with j hj
  let d := (j-k).toNat
  have he : k + d = j := by omega
  have hd : (n : ℝ) ≤ d := by exact_mod_cast (show n ≤ d by omega)
  have hu := hb d
  rw [he] at hu
  linarith only [h₁, hu, mul_le_mul_of_nonneg_right hd (half_pos hL).le]


theorem shift_formula {f : ℤ → ℤ} {m : ℕ} (h : ∀ k, f (k+1) = f k + m) (i j : ℤ) :
    f (i+j) = f i + j * m := by
  induction j using Int.induction_on with
  | zero => simp
  | succ n ih => rw [← add_assoc, h, ih]; ring
  | pred n ih =>
    have h' := h (i+(-(n:ℤ)-1))
    rw [add_assoc, sub_add_cancel, ih] at h'
    linarith

/-- Conditions on every starting hit and the single joining flight,
together with the two limits and a bound for the sampled lengths. -/
structure Chosen {E : Type*} [TopologicalSpace E] (y : ℤ → E) (u v : E)
    (P Q : ℤ → Prop) (M : ℤ → ℕ → Prop) (s : Partition) : Prop where
  bound : ∃ D : ℕ, ∀ k, s.length k ≤ D
  past : Tendsto (fun k => y (s.start k)) atBot (𝓝 u)
  future : Tendsto (fun k => y (s.start k)) atTop (𝓝 v)
  left : ∀ k, k ≤ 0 → P (s.start k)
  right : ∀ k, 0 < k → Q (s.start k)
  left_length : ∀ k, k < 0 → s.length k = g.l
  right_length : ∀ k, 0 < k → s.length k = g.r
  middle : M (s.start 0) (s.length 0)


theorem Grid.select {E : Type*} [TopologicalSpace E] {y : ℤ → E} {u v : E}
    {P Q : ℤ → Prop} {M : ℤ → ℕ → Prop}
    (hp : Tendsto (fun k => y (g.left k)) atBot (𝓝 u))
    (hq : Tendsto (fun k => y (g.right k)) atTop (𝓝 v))
    (hP : ∀ᶠ k in atBot, P (g.left k))
    (hQ : ∀ᶠ k in atTop, Q (g.right k))
    (hM : ∀ᶠ k in atTop, M (g.left (-k)) (g.span k)) :
    ∃ s, Chosen g y u v P Q M s := by
  obtain ⟨i,hi⟩ := eventually_atBot.mp hP
  obtain ⟨j,hj⟩ := eventually_atTop.mp hQ
  obtain ⟨k,hgap,hk,hk',hm⟩ := (g.gap.and ((eventually_ge_atTop (-i)).and
    ((eventually_ge_atTop j).and hM))).exists
  have ha : g.left (-k) + g.span k = g.right k := by unfold span; omega
  have hs : 0 < g.span k := by unfold span; omega
  let s := Partition.cut (g.left (-k)) g.hl hs g.hr
  have hl (n : ℤ) (hn : n ≤ 0) : s.start n = g.left (-k+n) := by
    rw [shift_formula g.left_step]
    exact ite_eq_left hn
  have hr (n : ℤ) (hn : 0 < n) : s.start n = g.right (k+(n-1)) := by
    change Partition.cutStart _ _ _ _ n = _
    rw [Partition.cutStart, ite_eq_right hn.not_ge, ha, shift_formula g.right_step]

  refine ⟨s, ⟨_, Partition.cut_max _ g.hl hs g.hr⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have ht : Tendsto (fun n => -k+n) atBot atBot := by
      apply tendsto_atBot.mpr
      intro t
      filter_upwards [eventually_le_atBot (t+k)] with n hn
      omega
    apply (hp.comp ht).congr'
    filter_upwards [eventually_le_atBot (0:ℤ)] with n hn
    exact congrArg y (hl n hn).symm
  · have ht : Tendsto (fun n => k+(n-1)) atTop atTop := by
      apply tendsto_atTop.mpr
      intro t
      filter_upwards [eventually_ge_atTop (t+1-k)] with n hn
      omega
    apply (hq.comp ht).congr'
    filter_upwards [eventually_gt_atTop (0:ℤ)] with n hn
    exact congrArg y (hr n hn).symm
  · intro n hn
    rw [hl n hn]
    exact hi _ (by omega)
  · intro n hn
    rw [hr n hn]
    exact hj _ (by omega)
  · intro n hn
    rw [show s.length n = _ from Partition.cut_length _ g.hl hs g.hr n,
      Partition.cutLength, ite_eq_left hn]
  · intro n hn
    rw [show s.length n = _ from Partition.cut_length _ g.hl hs g.hr n,
      Partition.cutLength, ite_eq_right hn.not_gt, ite_eq_right hn.ne']
  · rw [hl 0 le_rfl, add_zero, show s.length 0 = _ from Partition.cut_length _ g.hl hs g.hr 0,
      Partition.cutLength, ite_eq_right (lt_irrefl _), ite_eq_left rfl]
    exact hm


variable {E : Type*} [TopologicalSpace E] {y : ℤ → E} {u v : E}
  {P Q : ℤ → Prop} {τ : ℤ → ℝ} {φ ψ : E → ℝ} {L R : ℝ} {W V : Set ℝ}

def adjusted (τ : ℤ → ℝ) (y : ℤ → E) (φ ψ : E → ℝ) (d : ℤ) (m : ℕ) :=
  elapsed τ d m + ψ (y (d+m)) - φ (y d)

structure Prepared (y : ℤ → E) (τ : ℤ → ℝ) (u v : E) (P Q : ℤ → Prop)
    (φ ψ : E → ℝ) (W V : Set ℝ) (s : Partition) : Prop
    extends Chosen g y u v P Q (fun d m => 0 < adjusted τ y φ ψ d m) s where
  past_time : ∀ k, k < 0 →
    0 < adjusted τ y φ φ (s.start k) (s.length k) ∧
      adjusted τ y φ φ (s.start k) (s.length k) ∈ W
  future_time : ∀ k, 0 < k →
    0 < adjusted τ y ψ ψ (s.start k) (s.length k) ∧
      adjusted τ y ψ ψ (s.start k) (s.length k) ∈ V


theorem Grid.prepare (hp : Tendsto (fun k => y (g.left k)) atBot (𝓝 u))
    (hq : Tendsto (fun k => y (g.right k)) atTop (𝓝 v))
    (hP : ∀ᶠ k in atBot, P (g.left k)) (hQ : ∀ᶠ k in atTop, Q (g.right k))
    (hτ : ∀ i, 0 < τ i)
    (hL : 0 < L) (hR : 0 < R)
    (hL' : Tendsto (fun k => elapsed τ (g.left k) g.l) atBot (𝓝 L))
    (hR' : Tendsto (fun k => elapsed τ (g.right k) g.r) atTop (𝓝 R))
    (hφ : ContinuousAt φ u) (hψ : ContinuousAt ψ v)
    (hW : W ∈ 𝓝 L) (hV : V ∈ 𝓝 R) :
    ∃ s, Prepared g y τ u v P Q φ ψ W V s := by
  let A (d : ℤ) := P d ∧ 0 < adjusted τ y φ φ d g.l ∧ adjusted τ y φ φ d g.l ∈ W
  let B (d : ℤ) := Q d ∧ 0 < adjusted τ y ψ ψ d g.r ∧ adjusted τ y ψ ψ d g.r ∈ V
  let M (d : ℤ) (m : ℕ) := 0 < adjusted τ y φ ψ d m
  have h₁ := hφ.tendsto.comp hp
  have h₂ := hψ.tendsto.comp hq

  have hA : ∀ᶠ k in atBot, A (g.left k) := by
    have hs : Tendsto (fun k : ℤ => k+1) atBot atBot := by
      apply tendsto_atBot.mpr
      intro i
      filter_upwards [eventually_le_atBot (i-1)] with k hk
      omega
    have hd : Tendsto (fun k => adjusted τ y φ φ (g.left k) g.l) atBot (𝓝 L) := by
      simpa only [adjusted, Function.comp_def, g.left_step, add_sub_cancel_right] using
        (hL'.add (h₁.comp hs)).sub h₁
    exact hP.and ((hd.eventually_const_lt hL).and (hd.eventually hW))
  have hB : ∀ᶠ k in atTop, B (g.right k) := by
    have hs : Tendsto (fun k : ℤ => k+1) atTop atTop := by
      apply tendsto_atTop.mpr
      intro i
      filter_upwards [eventually_ge_atTop (i-1)] with k hk
      omega
    have hd : Tendsto (fun k => adjusted τ y ψ ψ (g.right k) g.r) atTop (𝓝 R) := by
      simpa only [adjusted, Function.comp_def, g.right_step, add_sub_cancel_right] using
        (hR'.add (h₂.comp hs)).sub h₂
    exact hQ.and ((hd.eventually_const_lt hR).and (hd.eventually hV))

  have hM : ∀ᶠ k in atTop, M (g.left (-k)) (g.span k) := by
    have hd := g.diverges hτ hL hL'
    have hsl := (h₁.comp tendsto_neg_atTop_atBot).eventually_lt_const (lt_add_one (φ u))
    have hsr := h₂.eventually_const_lt (sub_one_lt (ψ v))
    filter_upwards [g.gap, hd.eventually (eventually_ge_atTop (φ u - ψ v + 2)), hsl, hsr]
      with k hk hk' hl hr
    have ha : g.left (-k) + g.span k = g.right k := by unfold span; omega
    change 0 < g.middle τ k + ψ (y (g.left (-k) + g.span k)) - φ (y (g.left (-k)))
    rw [ha]
    simp only [Function.comp_def] at hl hr
    linarith only [hk', hl, hr]
  obtain ⟨s, hs⟩ := g.select (P := A) (Q := B) (M := M) hp hq hA hB hM
  refine ⟨s, ⟨hs.bound, hs.past, hs.future, fun k hk => (hs.left k hk).1,
    fun k hk => (hs.right k hk).1, hs.left_length, hs.right_length, hs.middle⟩, ?_, ?_⟩
  · intro k hk
    rw [hs.left_length k hk]
    exact (hs.left k hk.le).2
  · intro k hk
    rw [hs.right_length k hk]
    exact (hs.right k hk).2

end Kirchhoff.Slow.TailCuts
