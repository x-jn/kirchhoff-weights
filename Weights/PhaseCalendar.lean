module

public import Weights.PhaseGrowth
public import Unified.StageCalendar

@[expose] public section

/-!
# Agreement with the common short and long waiting schedules

The phase algorithm stores a nonnegative excess over the rounded
minimum. The common clock stores the full outgoing count. The two
middle indices and the two exponential scales agree by definition.
-/

noncomputable section

namespace Kirchhoff.Weights.Phase

open Cascade Unified.Stage Filter

variable {a R α μ : ℝ} {V S H : ℕ → ℝ} {e p : ℕ → ℕ} {K M W s l : ℕ}

theorem common_middle (S H : ℕ → ℝ) (e : ℕ → ℕ) :
    middle S H e = Damping.Waits.middle S H (outgoing S H e) := rfl

theorem common_cutoff (α : ℝ) (S : ℕ → ℝ) (l : ℕ) :
    cutoff α S l = Damping.Waits.cutoff α S l := rfl

theorem common_allowed (S H : ℕ → ℝ) (he : ∀ m, e m ≤ W) :
    Allowed S H W (outgoing S H e) :=
  fun m => ⟨Nat.le_add_right ..,Nat.add_le_add_left (he m) _⟩

theorem common_counts (hp : Allowed S H W p) :
    ∃ e : ℕ → ℕ, (∀ m, e m ≤ W) ∧ outgoing S H e = p := by
  refine ⟨fun m => p m - minimum S H m,fun m => ?_,?_⟩
  · have h : p m ≤ minimum S H m + W := (hp m).2
    change p m - minimum S H m ≤ W
    omega
  · funext m
    exact Nat.add_sub_of_le (hp m).1

theorem minimum_ge (hw : Schedule a R V S H) (m : ℕ) :
    S (m/4) ≤ (minimum S H m : ℝ) := by
  refine le_trans ?_ (Nat.le_ceil _)
  unfold wait
  split
  · exact hw.upper _
  · exact le_rfl

theorem removal_gen (i : Label) : (removeEdge i+1)/4 = i.1 := by
  obtain ⟨l,d⟩ := i
  cases d <;> simp [removeEdge] <;> omega

theorem removal_minimum (hw : Schedule a R V S H) (i : Label) :
    S i.1 ≤ (minimum S H (removeEdge i+1) : ℝ) := by
  simpa only [removal_gen] using minimum_ge hw (removeEdge i+1)

theorem scale_le (hw : Schedule a R V S H) (l : ℕ) :
    R ≤ Damping.Waits.freq R a l :=
  le_mul_of_one_le_right hw.rpos.le (one_le_pow₀ hw.growth.le)

/-- Uniform lower bound on the length of every proposed outgoing half. -/
theorem every_wait_large {𝒱 𝒮 ℋ : ℝ → ℕ → ℝ} (hf : Family a 𝒱 𝒮 ℋ) (L : ℕ) :
    ∀ᶠ R : ℝ in atTop, ∀ m, L ≤ minimum (𝒮 R) (ℋ R) m := by
  filter_upwards [hf.schedules,hf.lower_zero.eventually (eventually_ge_atTop (L : ℝ))]
    with R hw hR m
  exact Nat.cast_le.mp (hR.trans ((hw.Smono (Nat.zero_le _)).trans (minimum_ge hw m)))

theorem common_absorb {𝒱 𝒮 ℋ : ℝ → ℕ → ℝ} (hf : Family a 𝒱 𝒮 ℋ)
    {b : ℝ} (hb : 0 < b) (A : ℝ) :
    ∀ᶠ R : ℝ in atTop, A ≤ Real.exp (b * 𝒮 R 0) :=
  (Real.tendsto_exp_atTop.comp (hf.lower_zero.const_mul_atTop hb)).eventually
    (eventually_ge_atTop A)

/-- A recent label is precisely in the complementary range to the
complete old prefix. Its last-block error fits in the additive floor. -/
theorem recent_floor (hw : Schedule a R V S H) (hα : 0 < α) (hμ : α < 4*μ)
    (hl : M/4 ≤ l+K+2) {n : ℕ} (hn : S l ≤ (n : ℝ)) :
    Real.exp (-4*μ*n) ≤ weight a R α V S H p K M s := by
  refine le_trans ?_ ((hw.recent hα hl).trans (hw.delta_le α p K M s))
  rw [Damping.Waits.cutoff,Real.rpow_def_of_pos (Real.exp_pos _),Real.log_exp,Real.exp_le_exp]
  have h₁ := mul_le_mul_of_nonneg_left hn (show 0 ≤ 4*μ by linarith)
  have h₂ := mul_le_mul_of_nonneg_right hμ.le (zero_le_one.trans (hw.Sle l))
  linarith [mul_nonneg hα.le (zero_le_one.trans (hw.Sle l))]

end Kirchhoff.Weights.Phase
