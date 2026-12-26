module

public import Damping.GrowthNodes

@[expose] public section

/-!
# The generation index of a node

The chronological index is reconstructed from the allowed integer waits.
The indexing convention counts each shared middle once.
-/

noncomputable section

namespace Damping.Waits

open Finset

/-- Left boundary of the generation numbered `j`. -/
def nodeStart (g : ℕ → ℕ) (j : ℕ) := ∑ i ∈ range j, g i

theorem nodeStart_succ (g : ℕ → ℕ) (j : ℕ) :
    nodeStart g (j + 1) = nodeStart g j + g j := by
  simp only [nodeStart, sum_range_succ]

theorem nodeStart_mono (g : ℕ → ℕ) : Monotone (nodeStart g) := by
  apply monotone_nat_of_le_succ
  intro i
  rw [nodeStart_succ]
  exact Nat.le_add_right _ _

theorem nodeStart_ge {g : ℕ → ℕ} (hg : ∀ j, 0 < g j) (j : ℕ) :
    j ≤ nodeStart g j := by
  induction j with
  | zero => exact Nat.zero_le _
  | succ j ih =>
    rw [nodeStart_succ]
    exact Nat.add_le_add ih (hg j)

theorem node_end_exists {g : ℕ → ℕ} (hg : ∀ j, 0 < g j) (s : ℕ) :
    ∃ j, s < nodeStart g (j + 1) :=
  ⟨s, nodeStart_ge hg (s + 1)⟩

/-- The first generation whose right endpoint exceeds the node index. -/
def generation (g : ℕ → ℕ) (hg : ∀ j, 0 < g j) (s : ℕ) : ℕ :=
  Nat.find (node_end_exists hg s)

theorem generation_mem {g : ℕ → ℕ} (hg : ∀ j, 0 < g j) (s : ℕ) :
    s ∈ Ico (nodeStart g (generation g hg s)) (nodeStart g (generation g hg s + 1)) := by
  rw [mem_Ico]
  refine ⟨?_, Nat.find_spec (node_end_exists hg s)⟩
  by_contra! hf
  have hp : 0 < generation g hg s := by
    by_contra! hz
    rw [Nat.eq_zero_of_le_zero hz] at hf
    simp [nodeStart] at hf
  have hlt : s < nodeStart g (generation g hg s - 1 + 1) := by
    rwa [Nat.sub_add_cancel hp]
  exact (Nat.not_le_of_gt (Nat.sub_lt hp Nat.one_pos)) (Nat.find_min' (node_end_exists hg s) hlt)

theorem generation_count {g : ℕ → ℕ} (hg : ∀ j, 0 < g j) (F : Finset ℕ) (j : ℕ) :
    (F.filter (fun s => generation g hg s = j)).card ≤ g j := by
  have hsub : F.filter (fun s => generation g hg s = j) ⊆
      Ico (nodeStart g j) (nodeStart g (j + 1)) := by
    intro s hs
    rw [← (mem_filter.mp hs).2]
    exact generation_mem hg s
  simpa only [Nat.card_Ico, nodeStart_succ, Nat.add_sub_cancel_left] using card_le_card hsub

/-- Each new generation starts no earlier than the previous one ends. -/
theorem generation_atTop {g : ℕ → ℕ} (hg : ∀ j, 0 < g j) :
    Filter.Tendsto (generation g hg) Filter.atTop Filter.atTop := by
  refine Filter.tendsto_atTop.2 fun j => ?_
  filter_upwards [Filter.eventually_ge_atTop (nodeStart g j)] with s hs
  have hlt := (mem_Ico.mp (generation_mem hg s)).2
  by_contra! h
  exact (not_lt_of_ge ((nodeStart_mono g (show generation g hg s + 1 ≤ j by omega)).trans hs)) hlt

variable {S H : ℕ → ℝ} {p : ℕ → ℕ} {W : ℕ}

/-- Physical wait expressed in periods at a mark. -/
def markWait (S H : ℕ → ℝ) (m : ℕ) := if m % 4 = 0 then H (m / 4) else S (m / 4)

/-- Integer return count at the incoming side of a mark. -/
def incoming (S H : ℕ → ℝ) (m : ℕ) := ⌈markWait S H m⌉₊

/-- The chosen number of outgoing returns is denoted by `p`. -/
def edgeSteps (S H : ℕ → ℝ) (p : ℕ → ℕ) (m : ℕ) : ℕ :=
  p m + 1 + incoming S H (m + 1)

/-- Four edges issue from the four marks of one generation. -/
def generationSteps (S H : ℕ → ℝ) (p : ℕ → ℕ) (j : ℕ) : ℕ :=
  ∑ e ∈ range 4, edgeSteps S H p (4 * j + e)

theorem generationSteps_pos (S H : ℕ → ℝ) (p : ℕ → ℕ) (j : ℕ) :
    0 < generationSteps S H p j := by
  apply Finset.sum_pos
  · intro i _
    unfold edgeSteps
    omega
  · exact nonempty_range_iff.mpr (by decide)

theorem markWait_bounds (hS : Monotone S) (hH : Monotone H) (hSH : ∀ j, S j ≤ H j)
    {j m : ℕ} (hlo : 4 * j ≤ m) (hhi : m ≤ 4 * j + 4) :
    S j ≤ markWait S H m ∧ markWait S H m ≤ H (j + 1) := by
  have low := hS (show j ≤ m / 4 by omega)
  have high := hH (show m / 4 ≤ j + 1 by omega)
  unfold markWait
  split
  · exact ⟨low.trans (hSH _), high⟩
  · exact ⟨low, (hSH _).trans high⟩

theorem incoming_bounds (hS1 : ∀ j, 1 ≤ S j)
    (hS : Monotone S) (hH : Monotone H) (hSH : ∀ j, S j ≤ H j)
    {j m : ℕ} (hlo : 4 * j ≤ m) (hhi : m ≤ 4 * j + 4) :
    S j ≤ (incoming S H m : ℝ) ∧ (incoming S H m : ℝ) ≤ H (j + 1) + 1 := by
  obtain ⟨low, high⟩ := markWait_bounds hS hH hSH hlo hhi
  have hn := (zero_le_one.trans (hS1 _)).trans low
  exact ⟨low.trans (Nat.le_ceil _), (Nat.ceil_lt_add_one hn).le.trans (add_le_add_left high 1)⟩

theorem edgeSteps_bounds (hS1 : ∀ j, 1 ≤ S j)
    (hS : Monotone S) (hH : Monotone H) (hSH : ∀ j, S j ≤ H j)
    (hp : ∀ m, incoming S H m ≤ p m ∧ p m ≤ incoming S H m + W)
    (j : ℕ) {e : ℕ} (he : e ∈ range 4) :
    2 * S j ≤ (edgeSteps S H p (4 * j + e) : ℝ) ∧
    (edgeSteps S H p (4 * j + e) : ℝ) ≤ (5 + (W : ℝ)) * H (j + 1) := by
  have he' := mem_range.mp he
  obtain ⟨low, high⟩ := incoming_bounds hS1 hS hH hSH (j := j) (m := 4 * j + e)
    (by omega) (by omega)
  obtain ⟨low', high'⟩ := incoming_bounds hS1 hS hH hSH (j := j) (m := 4 * j + e + 1)
    (by omega) (by omega)
  have hpm : (incoming S H (4 * j + e) : ℝ) ≤ (p (4 * j + e) : ℝ) := by
    exact_mod_cast (hp _).1
  have hpM : (p (4 * j + e) : ℝ) ≤ (incoming S H (4 * j + e) : ℝ) + W := by
    exact_mod_cast (hp _).2
  have hH1 := (hS1 (j + 1)).trans (hSH _)
  have hw := le_mul_of_one_le_right (Nat.cast_nonneg W : (0 : ℝ) ≤ W) hH1
  unfold edgeSteps
  push_cast
  constructor <;> linarith

/-- The proof only uses monotonicity of H. This counts the incoming half
at the mark 4(j+1) correctly even when the next long wait jumps. -/
theorem generationSteps_bounds (hS1 : ∀ j, 1 ≤ S j)
    (hS : Monotone S) (hH : Monotone H) (hSH : ∀ j, S j ≤ H j)
    (hp : ∀ m, incoming S H m ≤ p m ∧ p m ≤ incoming S H m + W) (j : ℕ) :
    8 * S j ≤ (generationSteps S H p j : ℝ) ∧
    (generationSteps S H p j : ℝ) ≤ (4 * (5 + (W : ℝ))) * H (j + 1) := by
  have h {e : ℕ} (he : e ∈ range 4) := edgeSteps_bounds hS1 hS hH hSH hp j he
  unfold generationSteps
  rw [Nat.cast_sum]
  constructor
  · calc
      8 * S j = ∑ _e ∈ range 4, 2 * S j := by simp; ring
      _ ≤ _ := Finset.sum_le_sum fun _ he => (h he).1
  · calc
      _ ≤ ∑ _e ∈ range 4, (5 + (W : ℝ)) * H (j + 1) :=
        Finset.sum_le_sum fun _ he => (h he).2
      _ = _ := by simp; ring

/-- The concrete chronological assignment. -/
def nodeGen (S H : ℕ → ℝ) (p : ℕ → ℕ) : ℕ → ℕ :=
  generation (generationSteps S H p) (generationSteps_pos S H p)

theorem nodeGen_count (hS1 : ∀ j, 1 ≤ S j)
    (hS : Monotone S) (hH : Monotone H) (hSH : ∀ j, S j ≤ H j)
    (hp : ∀ m, incoming S H m ≤ p m ∧ p m ≤ incoming S H m + W)
    (F : Finset ℕ) (j : ℕ) :
    ((F.filter (fun s => nodeGen S H p s = j)).card : ℝ) ≤
      (4 * (5 + (W : ℝ))) * H (j + 1) := by
  exact (Nat.cast_le.mpr (generation_count (generationSteps_pos S H p) F j)).trans
    (generationSteps_bounds hS1 hS hH hSH hp j).2

theorem nodeGen_series (hS1 : ∀ j, 1 ≤ S j)
    (hS : Monotone S) (hH : Monotone H) (hSH : ∀ j, S j ≤ H j)
    (hp : ∀ m, incoming S H m ≤ p m ∧ p m ≤ incoming S H m + W)
    {w : ℕ → ℝ} (hw : ∀ j, 0 ≤ w j) (hs : Summable (fun j => H (j + 1) * w j)) :
    Summable (fun s => w (nodeGen S H p s)) ∧
    (∑' s, w (nodeGen S H p s)) ≤ (4 * (5 + (W : ℝ))) * ∑' j, H (j + 1) * w j :=
  node_series (fun n => nodeGen_count hS1 hS hH hSH hp (range n)) hw hs

end Damping.Waits
