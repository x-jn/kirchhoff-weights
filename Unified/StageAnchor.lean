module

public import Unified.StageSlot
public import Unified.StageItinerary
public import Weights.PhaseCalendar

@[expose] public section

/-!
# Exact endpoint scales for the active inverse

The label originates in the preceding generation and is removed
at a switch ending in its own generation. These are the only two
combinatorial facts about switch labels used in the estimates below.
-/

noncomputable section
namespace Kirchhoff.Unified.Stage

open Cascade.UniformInverse Weights.Inverse Damping.Waits Real Filter

variable {a R α θ J E : ℝ} {V S H : ℕ → ℝ} {p : ℕ → ℕ} {K W M l : ℕ}

theorem Schedule.short_step (h : Schedule a R V S H) (ha : a ≤ 2) (hθ : θ ≤ 1)
    (hS : ∀ j, S (j+1) ≤ a ^ θ * S j) (j : ℕ) : S (j+1) ≤ 2 * S j := by
  have he : a ^ θ ≤ a := by
    simpa only [Real.rpow_one] using rpow_le_rpow_of_exponent_le h.growth.le hθ
  exact (hS j).trans (mul_le_mul_of_nonneg_right (he.trans ha) (zero_le_one.trans (h.Sle _)))

theorem Family.anchor_small {𝒱 𝒮 ℋ : ℝ → ℕ → ℝ} (h : Family a 𝒱 𝒮 ℋ) (J : ℝ) :
    ∀ᶠ R : ℝ in atTop, J * (2 * total a R (𝒱 R) (ℋ R)) ≤ 1 := by
  have he := (h.total_tendsto.const_mul 2).const_mul J
  rw [mul_zero,mul_zero] at he
  exact he.eventually_le_const zero_lt_one

namespace Passive.Slot

variable {ι : Type} {X : ι → Type} {m : Layout ι (Fin (M+1))}
    {I : ∀ k, X k} {Y Y₀ : m.States X} {w : ℕ → ℝ}

variable (i : Slot m I)

def order : ℕ := if i.future then 4 else 2
def factor (α : ℝ) := exp (-α * Profile.distance i.time.val)
def generation : ℕ :=
  if i.future then (i.edge.val+1)/4 else i.edge.val/4 + 1

theorem factor_pos (α : ℝ) : 0 < i.factor α := exp_pos _

theorem future_distance (hi : i.future = true) :
    Profile.distance i.time.val = (m.right i.edge : ℝ) := by
  rw [time,ite_eq_left hi,Profile.distance,last]
  simp only [not_le.mpr (by omega : (0:ℤ)< (m.right i.edge:ℤ)+1),↓reduceIte]
  push_cast
  ring

theorem past_distance (hi : i.future = false) :
    Profile.distance i.time.val = (m.left i.edge : ℝ) := by
  rw [time,ite_eq_right (by simp [hi]), Profile.distance,first]
  simp

theorem active_change (hx : NodeBound m I α
    (fun e t => w (node m e t)) (Y-Y₀) J) :
    ‖i.active Y - i.active Y₀‖ ≤ J * i.factor α * w i.inner := by
  have h := hx i.edge i.time i.pair
  rw [width,Profile.weight,Profile.exponent] at h
  have hi : Cascade.Wiring.external I (m.kind i.edge) i.pair = true := by
    simp only [Cascade.Wiring.external,decide_eq_true_eq]
    exact i.external
  rw [ite_eq_left hi] at h
  exact h.trans_eq (by unfold factor inner; ring)

theorem factor_le (h : Schedule a R V S H) (hα : 0 < α)
    (hS : ∀ j, S (j+1) ≤ 2*S j)
    (hl : incoming S H i.edge.val ≤ m.left i.edge)
    (hr : incoming S H (i.edge.val+1) ≤ m.right i.edge) :
    i.factor α ≤ cutoff α S i.generation ^ i.order := by
  rw [factor,order,generation,cutoff,← Real.exp_natCast_mul,exp_le_exp]
  cases hi : i.future with
  | false =>
    rw [i.past_distance hi]
    simp only [Bool.false_eq_true,↓reduceIte]
    have he := (Weights.Phase.minimum_ge h i.edge.val).trans (Nat.cast_le.mpr hl)
    norm_num
    linarith only [mul_le_mul_of_nonneg_left he hα.le,
      mul_le_mul_of_nonneg_left (hS (i.edge.val/4)) hα.le]
  | true =>
    rw [i.future_distance hi]
    simp only [↓reduceIte]
    have he := (Weights.Phase.minimum_ge h (i.edge.val+1)).trans (Nat.cast_le.mpr hr)
    norm_num
    linarith only [mul_le_mul_of_nonneg_left he hα.le]

theorem active_size (h : Ready a R α V S H K)
    (hb : i.inner ≤ middle S H p (M+1)) (hE : 0 ≤ E) (hJ : 0 ≤ J)
    (hj : J * (2 * total a R V H) ≤ 1)
    (hy : ‖i.active Y₀‖ ≤ E * i.factor α)
    (hf : i.factor α ≤ cutoff α S l ^ i.order)
    (hx : NodeBound m I α (fun e t => weight a R α V S H p K M (node m e t)) (Y-Y₀) J) :
    ‖i.active Y‖ ≤ (E+1) * cutoff α S l ^ i.order := by
  have he := (h.weight_le hb).trans (mul_le_mul_of_nonneg_left (h.err_le _) (by norm_num))
  have hk := (mul_le_mul_of_nonneg_left he hJ).trans hj
  have hu := mul_le_mul_of_nonneg_right hk (i.factor_pos α).le
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hf (by positivity))
  have htr := norm_add_le (i.active Y - i.active Y₀) (i.active Y₀)
  rw [sub_add_cancel] at htr
  have hc := i.active_change (w := weight a R α V S H p K M) hx
  linarith only [htr,hc,hu,hy]

theorem active_old (h : Ready a R α V S H K)
    (hp : Allowed S H W p) (hJ : 0 ≤ J) (hl : l+K+3 ≤ M/4)
    (hb : i.inner ≤ middle S H p (4*(l+K+1)))
    (hf : i.factor α ≤ cutoff α S l ^ i.order)
    (hx : NodeBound m I α (fun e t => weight a R α V S H p K M (node m e t)) (Y-Y₀) J)
    (s : ℕ) :
    ‖i.active Y-i.active Y₀‖ ≤ 2*J*cutoff α S l^i.order * weight a R α V S H p K M s := by
  have hw := (h.old hp hl hb).trans (mul_le_mul_of_nonneg_left
    (h.delta_le α p K M s) (by norm_num : (0:ℝ) ≤ 2))
  have hc := i.active_change (w := weight a R α V S H p K M) hx
  exact hc.trans ((mul_le_mul (mul_le_mul_of_nonneg_left hf hJ) hw
    (h.weight_pos ..).le (mul_nonneg hJ (pow_nonneg (exp_pos _).le _))).trans_eq (by ring))

end Passive.Slot
end Kirchhoff.Unified.Stage
