module

public import Kirchhoff.Gevrey.StationaryGreen

@[expose] public section

/-!
# Stationarity on arbitrarily long halves of a return interval

All indices are chronological. The flag "out" means that the depth
from the cut decreases with this index. Both orientations use the same
forward internal derivative, including its actual marked frame.
-/

noncomputable section

namespace Kirchhoff.Gevrey.Stationary

open Kirchhoff.Cascade Cascade.MarkedFrames Cascade.Directions Real Finset

variable {α ν θ K C ε ζ q B : ℝ} {n m D i : ℕ} {A : PairOp}

/-- Exponential spatial decay in units of returns. -/
def fade (α : ℝ) (d : ℕ) : ℝ := exp (-α * d)

theorem fade_pos (α : ℝ) (d : ℕ) : 0 < fade α d := exp_pos _

theorem fade_pow (α : ℝ) (d : ℕ) : fade α d = exp (-α) ^ d := by
  rw [fade, mul_comm, exp_natCast_mul]

theorem fade_le_one (hα : 0 ≤ α) (d : ℕ) : fade α d ≤ 1 :=
  exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hα) (Nat.cast_nonneg _))

theorem fade_mono (hα : 0 ≤ α) {h k : ℕ} (hh : h ≤ k) : fade α k ≤ fade α h :=
  exp_le_exp.mpr (mul_le_mul_of_nonpos_left (Nat.cast_le.mpr hh) (neg_nonpos.mpr hα))

theorem fade_add (α : ℝ) (h k : ℕ) : fade α (h+k) = fade α h * fade α k := by
  simp only [fade, Nat.cast_add, mul_add, exp_add]

/-- A sum of two boundary layers and a constant term. -/
def envelope (q B ζ : ℝ) (m t : ℕ) : ℝ := ζ + B * (q^t + q^(m-t))

theorem envelope_weight (hq : 0 < q) (hq' : q ≤ 1) (hB : 0 < B) (hζ : 0 ≤ ζ)
    (m : ℕ) : Weight q m (envelope q B ζ m) := by
  have h₁ (j : ℕ) : q * q^j ≤ q^(j+1) := by rw [pow_succ, mul_comm]
  have h₂ (j : ℕ) : q * q^(j+1) ≤ q^j := by
    rw [← pow_succ']
    exact pow_le_pow_of_le_one hq.le hq' (by omega)
  have hz := mul_le_of_le_one_left hζ hq'
  refine ⟨fun _ _ => by unfold envelope; positivity, ?_, ?_⟩
  · intro t ht
    unfold envelope
    rw [mul_add, mul_left_comm q B, mul_add q, show m-t = m-(t+1)+1 by omega]
    exact add_le_add hz (mul_le_mul_of_nonneg_left (add_le_add (h₁ _) (h₂ _)) hB.le)
  · intro t ht
    unfold envelope
    rw [mul_add, mul_left_comm q B, mul_add q, show m-t = m-(t+1)+1 by omega]
    exact add_le_add hz (mul_le_mul_of_nonneg_left (add_le_add (h₂ _) (h₁ _)) hB.le)

theorem envelope_zero (hq : 0 ≤ q) (hB : 0 ≤ B) (hζ : 0 ≤ ζ) (m : ℕ) :
    B ≤ envelope q B ζ m 0 := by
  unfold envelope
  apply le_add_of_nonneg_of_le hζ
  apply le_mul_of_one_le_right hB
  simp only [pow_zero]
  exact le_add_of_nonneg_right (pow_nonneg hq _)

theorem envelope_last (hq : 0 ≤ q) (hB : 0 ≤ B) (hζ : 0 ≤ ζ) (m : ℕ) :
    B ≤ envelope q B ζ m m := by
  unfold envelope
  apply le_add_of_nonneg_of_le hζ
  apply le_mul_of_one_le_right hB
  rw [Nat.sub_self, pow_zero]
  exact le_add_of_nonneg_left (pow_nonneg hq _)

theorem envelope_sum (hq : 0 ≤ q) (hq' : q < 1) (hB : 0 ≤ B) (ζ : ℝ) (m : ℕ) :
    ∑ i ∈ range (m+1), envelope q B ζ m i ≤ ((m:ℝ)+1)*ζ + 2/(1-q)*B := by
  have hs : ∑ i ∈ range (m+1), q^i ≤ 1 / (1-q) := by
    rw [le_div_iff₀ (sub_pos.mpr hq')]
    linarith only [geom_sum_mul q (m+1), pow_nonneg hq (m+1)]
  have heq : ∑ i ∈ range (m+1), q^(m-i) = ∑ i ∈ range (m+1), q^i := by
    simpa only [Nat.add_sub_cancel] using sum_range_reflect (fun i => q^i) (m+1)
  simp only [envelope, sum_add_distrib, sum_const, card_range, nsmul_eq_mul, Nat.cast_add,
    Nat.cast_one, ← Finset.mul_sum, heq]
  refine add_le_add le_rfl ((mul_le_mul_of_nonneg_left (add_le_add hs hs) hB).trans_eq ?_)
  ring

theorem central_decay (hν : 0 < ν) (hi : n ≤ 4*i) :
    exp (-ν)^i ≤ exp (-(ν/4)*n) := by
  rw [← fade_pow, fade, exp_le_exp]
  have hi' : (n:ℝ) ≤ 4*(i:ℝ) := by exact_mod_cast hi
  linarith only [mul_le_mul_of_nonneg_left hi' hν.le]

theorem envelope_middle (hν : 0 < ν) (hB : 0 ≤ B) (h₁ : n ≤ 4*i) (h₂ : n ≤ 4*(m-i))
    (ζ : ℝ) :
    envelope (exp (-ν)) B ζ m i ≤ ζ + 2 * B * exp (-(ν/4)*n) := by
  unfold envelope
  have h := mul_le_mul_of_nonneg_left
    (add_le_add (central_decay hν h₁) (central_decay hν h₂)) hB
  refine add_le_add le_rfl (h.trans_eq ?_)
  ring

/-- The increment at chronological step t, over nodes 0 through n. -/
def inc (u : ℕ → Pair) (t : ℕ) : Pair := u (t+1) - u t

/-- Lesser cut depth of the two nodes of a single return. -/
def depth (out : Bool) (n t : ℕ) : ℕ := if out then n-1-t else t

/-- First chronological index in the region of depth at least D. -/
def start (out : Bool) (D : ℕ) : ℕ := if out then 0 else D

/-- Chronological index of the first increment outside that region. -/
def stop (out : Bool) (n D : ℕ) : ℕ := if out then n-D else n

variable {out : Bool} {u : ℕ → Pair} {t : ℕ}

theorem deep_iff :
    t < n ∧ D ≤ depth out n t ↔ start out D ≤ t ∧ t < stop out n D := by
  cases out <;> simp only [depth, start, stop, Bool.false_eq_true, ite_false, ite_true] <;> omega

theorem span (out : Bool) (n D : ℕ) :
    stop out n D - start out D = n-D := by
  cases out <;> simp [start, stop]

theorem shift_deep (hn : D < n) (ht : t ≤ n-D-1) :
    start out D + t < n ∧ D ≤ depth out n (start out D + t) := by
  rw [deep_iff]
  have h := span out n D
  omega

theorem depth_shift (hn : D < n) (ht : t ≤ n-D-1) :
    depth out n (start out D + t) = D + (if out then n-D-1-t else t) := by
  cases out <;> simp [depth, start]; omega

theorem fade_envelope (hν : ν ≤ α) (hε : 0 ≤ ε) (hn : D < n) (ht : t ≤ n-D-1)
    (out : Bool) :
    fade α (depth out n (start out D + t)) ≤
      (ε + fade α D)*(exp (-ν)^t + exp (-ν)^(n-D-1-t)) := by
  rw [depth_shift hn ht, fade_add]
  have h (i : ℕ) : fade α i ≤ exp (-ν)^i := by
    rw [← fade_pow]
    exact exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hν) (Nat.cast_nonneg _))
  refine mul_le_mul (le_add_of_nonneg_left hε) ?_ (fade_pos _ _).le
    (add_nonneg hε (fade_pos _ _).le)
  split
  · exact (h _).trans (le_add_of_nonneg_left (by positivity))
  · exact (h _).trans (le_add_of_nonneg_right (by positivity))

theorem step_envelope (hν : ν ≤ α) (hε : 0 ≤ ε) (hζ : 0 ≤ ζ) (hn : D < n)
    (ht : t < n-D-1) (out : Bool) :
    fade α (min (depth out n (start out D + t)) (depth out n (start out D + t + 1))) + ζ ≤
      envelope (exp (-ν)) (ε + fade α D) ζ (n-D-1) t +
      envelope (exp (-ν)) (ε + fade α D) ζ (n-D-1) (t+1) := by
  have h₁ := fade_envelope hν hε hn ht.le out
  have h₂ := fade_envelope hν hε hn (show t+1 ≤ n-D-1 from ht) out
  rw [← Nat.add_assoc] at h₂
  have hp₁ := fade_pos α (depth out n (start out D + t))
  have hp₂ := fade_pos α (depth out n (start out D + t + 1))
  unfold envelope
  rcases le_total (depth out n (start out D + t)) (depth out n (start out D + t + 1))
    with h | h
  · rw [min_eq_left h]
    linarith only [h₁,h₂,hζ,hp₂]
  · rw [min_eq_right h]
    linarith only [h₁,h₂,hζ,hp₁]

/-- A local equation on the deep part of a half of n returns. Only the
first and last increments there need an a priori bound. The forcing uses
the least depth of three consecutive section nodes. -/
structure Half (A : PairOp) (α θ C ε ζ : ℝ) (out : Bool) (n D : ℕ) (u : ℕ → Pair) :
    Prop where
  exponent : 0 < α
  constant : 0 ≤ C
  width : 0 ≤ ε
  motion : 0 ≤ ζ
  first : D < n → ‖inc u (start out D)‖ ≤ C * (ε + fade α D)
  last : D < n → ‖inc u (stop out n D - 1)‖ ≤ C * (ε + fade α D)
  local_bound : ∀ t, t+1 < n → D ≤ depth out n t → D ≤ depth out n (t+1) →
    ‖inc u (t+1) - A (inc u t)‖ ≤ θ * ‖inc u t‖ +
      C * (fade α (min (depth out n t) (depth out n (t+1))) + ζ)

namespace Half

theorem shifted (h : Half A α θ C ε ζ out n D u) (hg : Green A ν θ K) (hν : ν ≤ α)
    (hn : D < n) (ht : t ≤ n-D-1) :
    ‖inc u (start out D + t)‖ ≤ K*C*envelope (exp (-ν)) (ε+fade α D) ζ (n-D-1) t := by
  have hB := add_pos_of_nonneg_of_pos h.width (fade_pos α D)
  have hq := exp_pos (-ν)
  have hw := envelope_weight hq (exp_le_one_iff.mpr (neg_nonpos.mpr hg.exponent.le))
    hB h.motion (n-D-1)
  refine hg.bound (v := fun j => inc u (start out D + j)) hw h.constant ?_ ?_ ?_ t ht
  · simpa only [Nat.add_zero] using (h.first hn).trans
      (mul_le_mul_of_nonneg_left (envelope_zero hq.le hB.le h.motion (n-D-1)) h.constant)
  · have he : start out D + (n-D-1) = stop out n D - 1 := by
      have hx := span out n D
      omega
    rw [he]
    exact (h.last hn).trans
      (mul_le_mul_of_nonneg_left (envelope_last hq.le hB.le h.motion (n-D-1)) h.constant)
  · intro j hj
    have h₁ := shift_deep (out := out) hn hj.le
    have h₂ := shift_deep (out := out) hn (show j+1 ≤ n-D-1 from hj)
    rw [← Nat.add_assoc] at h₂
    rw [← Nat.add_assoc]
    exact (h.local_bound _ h₂.1 h₁.2 h₂.2).trans
      (add_le_add_right (mul_le_mul_of_nonneg_left
        (step_envelope hν h.width h.motion hn hj out) h.constant) _)

end Half

namespace Half

/-- Pointwise bound with both boundary layers in the chronological index. -/
theorem pointwise (h : Half A α θ C ε ζ out n D u) (hg : Green A ν θ K) (hν : ν ≤ α)
    (ht : t < n) (hd : D ≤ depth out n t) :
    ‖inc u t‖ ≤ K*C*envelope (exp (-ν)) (ε+fade α D) ζ (n-D-1) (t-start out D) := by
  obtain ⟨hl,hr⟩ := deep_iff.mp ⟨ht,hd⟩
  have hs := span out n D
  have ht' := h.shifted hg hν (by omega) (show t-start out D ≤ n-D-1 by omega)
  rwa [Nat.add_sub_of_le hl] at ht'

/-- Uniform bound on the whole deep part, including the empty interval. -/
theorem variation (h : Half A α θ C ε ζ out n D u) (hg : Green A ν θ K) (hν : ν ≤ α) :
    (∑ t ∈ Ico (start out D) (stop out n D), ‖inc u t‖) ≤
      K*C * ((n:ℝ)*ζ + 2/(1-exp (-ν)) * (ε + fade α D)) := by
  have hK := zero_lt_one.trans_le hg.constant
  have hC := h.constant
  have hε := h.width
  have hζ := h.motion
  have hB := add_pos_of_nonneg_of_pos h.width (fade_pos α D)
  have hq := exp_pos (-ν)
  have hq' := exp_lt_one_iff.mpr (neg_neg_of_pos hg.exponent)
  have h₁ := sub_pos.mpr hq'
  rw [sum_Ico_eq_sum_range, span]
  by_cases hn : D < n
  · have hn' : n-D = n-D-1+1 := by omega
    rw [hn']
    calc
      _ ≤ ∑ t ∈ range (n-D-1+1),
          K*C*envelope (exp (-ν)) (ε+fade α D) ζ (n-D-1) t :=
        sum_le_sum fun t ht => h.shifted hg hν hn (Nat.le_of_lt_succ (mem_range.mp ht))
      _ ≤ _ := by
        rw [← Finset.mul_sum]
        refine mul_le_mul_of_nonneg_left
          ((envelope_sum hq.le hq' hB.le ζ (n-D-1)).trans ?_) (mul_nonneg hK.le hC)
        have ht : ((n-D-1:ℕ):ℝ)+1 ≤ n := by exact_mod_cast (show n-D-1+1 ≤ n by omega)
        exact add_le_add_left (mul_le_mul_of_nonneg_right ht hζ) _
  · rw [Nat.sub_eq_zero_of_le (not_lt.mp hn), range_zero, sum_empty]
    positivity

/-- The same estimate simultaneously covers every subpath, in particular
each segment of an oriented band. -/
theorem sum_le (h : Half A α θ C ε ζ out n D u) (hg : Green A ν θ K) (hν : ν ≤ α)
    {s : Finset ℕ} (hs : ∀ t ∈ s, t < n ∧ D ≤ depth out n t) :
    (∑ t ∈ s, ‖inc u t‖) ≤
      K*C * ((n:ℝ)*ζ + 2/(1-exp (-ν)) * (ε + fade α D)) := by
  refine le_trans ?_ (h.variation hg hν)
  exact sum_le_sum_of_subset_of_nonneg
    (fun i hi => mem_Ico.mpr (deep_iff.mp (hs i hi))) (fun _ _ _ => norm_nonneg _)

/-- The middle third is exponentially far from both ends once the
length is at least twelve times the fixed cut depth plus one. -/
theorem middle (h : Half A α θ C ε ζ out n D u) (hg : Green A ν θ K) (hν : ν ≤ α)
    (hn : 12*(D+1) ≤ n) (h₁ : n ≤ 3*t) (h₂ : 3*t ≤ 2*n) :
    ‖inc u t‖ ≤ K*C * (ζ + 2 * (ε + fade α D) * exp (-(ν/4)*n)) := by
  have hs : start out D ≤ D := by cases out <;> simp [start]
  have hl : n ≤ 4*(t-start out D) := by omega
  have hr : n ≤ 4*(n-D-1-(t-start out D)) := by omega
  have hd : D ≤ depth out n t := by
    cases out <;> simp only [depth, Bool.false_eq_true, ite_false, ite_true] <;> omega
  exact (h.pointwise hg hν (by omega) hd).trans
    (mul_le_mul_of_nonneg_left
      (envelope_middle hg.exponent (add_nonneg h.width (fade_pos _ _).le) hl hr ζ)
      (mul_nonneg (zero_le_one.trans hg.constant) h.constant))

theorem central (h : Half A α θ C ε ζ out n D u) (hg : Green A ν θ K) (hν : ν ≤ α)
    (hε : ε ≤ 1) (hn : 12*(D+1) ≤ n) (h₁ : n ≤ 3*t) (h₂ : 3*t ≤ 2*n) :
    ‖u (t+1) - u t‖ ≤ K*C * (ζ + 4 * exp (-(ν/4)*n)) := by
  apply (h.middle hg hν hn h₁ h₂).trans
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (zero_le_one.trans hg.constant) h.constant)
  apply add_le_add_right _ _
  exact mul_le_mul_of_nonneg_right (by linarith only [hε,fade_le_one h.exponent.le D])
    (exp_pos _).le

end Half

end Kirchhoff.Gevrey.Stationary
