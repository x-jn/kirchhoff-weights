module

public import Kirchhoff.Cascade.Trial
public import Kirchhoff.Cascade.Freeze
public import Kirchhoff.Cascade.Frequencies

@[expose] public section

/-!
# Freezing the terminal offsets in the trial set

We pass from finite tables to the edge and step indices in the freezing
estimate. A common value at a middle follows from the trial equalities.
No flow-matching hypothesis is used here.
-/

noncomputable section

namespace Kirchhoff.Cascade.Trial

variable {N : ℕ} {w : ℕ → ℕ} {E : Type*} [NormedAddCommGroup E]

/-- Evaluate a table as a chronological array, extending missing labels by zero.
In particular the value at `(4*N,0)` is the value at the final retained node. -/
def array (x : Table N w E) (m k : ℕ) (i : Label) : E :=
  if h : i.1 ≤ N then descend x (offset w m + k) (mode i h) else 0

theorem array_continuous (m k : ℕ) (i : Label) :
    Continuous (fun x : Table N w E => array x m k i) := by
  by_cases h : i.1 ≤ N
  · simp only [array, dite_eq_left h]
    exact (continuous_apply _).comp (descend_continuous _)
  · simp only [array, dite_eq_right h]
    exact continuous_const

theorem array_join (x : Table N w E) (m : ℕ) (i : Label) :
    array x m (length w m) i = array x (m+1) 0 i := by simp [array, offset_succ]

theorem array_node {D : Data N w E} {x : Table N w E} (hx : x ∈ D.box)
    {m k : ℕ} (hm : m < 4*N) (hk : k ≤ length w m) {i : Label} (hi : i.1 ≤ N) :
    array x m k i = x (node hm hk) (mode i hi) := by
  rw [array, dite_eq_left hi]
  exact congrFun (Data.descend_eq hx (node hm hk)) _

theorem array_terminal {D : Data N w E} {x : Table N w E} (hx : x ∈ D.box)
    (hN : 0 < N) (i : Mode N) :
    array x (4*N) 0 i.val = x (node (by omega : 4*N-1 < 4*N)
      (le_refl (length w (4*N-1)))) i := by
  have h := array_join x (4*N-1) i.val
  rw [Nat.sub_add_cancel (by omega : 1 ≤ 4*N)] at h
  rw [← h, array_node hx (by omega) le_rfl (mem_allLabels.mp i.property)]
  rfl


namespace Data

variable [NormedSpace ℝ E] {D : Data N w E}

/-- Scalar coordinates, for example the two components of a phase pair. -/
def component (P : E →L[ℝ] ℝ) (x : Table N w E) (m k : ℕ) (i : Label) :=
  P (array x m k i)

theorem component_continuous (P : E →L[ℝ] ℝ) (m k : ℕ) (i : Label) :
    Continuous (fun x : Table N w E => component P x m k i) :=
  P.continuous.comp (array_continuous ..)

/-- Only the labels strictly below generation `N` occur in this offset. -/
def terminal (P : E →L[ℝ] ℝ) (x : Table N w E) :=
  Freeze.terminal N (component P x (4*N) 0)

theorem terminal_continuous (P : E →L[ℝ] ℝ) :
    Continuous (fun x : Table N w E => terminal P x) :=
  continuous_finsetSum _ fun i _ => (component_continuous P _ _ i).pow _

/-- The actual trial constraints imply the three scalar hypotheses used to
estimate deviations of passive sums from the fixed terminal values. -/
theorem trialBounds {P : E →L[ℝ] ℝ} (hP : ∀ v, |P v| ≤ ‖v‖)
    {x : Table N w E} (hx : x ∈ D.box) {a C : ℝ}
    (hs : ∀ j i, D.C * D.ρ j i ≤ C * (a ^ i.1 / a ^ j)) :
    Freeze.TrialBounds N (length w) a C D.R (component P x) where
  bound m hm k hk i hi := by
    obtain ⟨hi, ha⟩ := mem_passiveLabels.mp hi
    rw [component, array_node hx hm hk hi]
    exact (hP _).trans (D.passive hx _ _ ha)
  slow m hm k hk i hi := by
    obtain ⟨hil, ha⟩ := mem_passiveLabels.mp (slow_passive hi le_rfl hm).1
    let j := mode i hil
    let s := node hm hk.le
    let t := node hm (show k + 1 ≤ length w m from hk)
    have ht : Step s t := ⟨rfl, rfl⟩
    have hr : 0 ≤ D.R i.1 := (norm_nonneg _).trans (D.passive hx s j ha)
    rw [component, component, array_node hx hm hk hil, array_node hx hm hk.le hil, ← map_sub]
    exact (hP _).trans ((hx.2.2.1 s t ht j hi).trans (mul_le_mul_of_nonneg_right
      (hs (m / 4) i) hr))
  join m _ i _ := congrArg P (array_join ..)


/-- Instantiate the slow estimate with the rounded, time-rescaled frequencies.
The new constant depends only on the original upper frequency bound and `D.C`. -/
theorem rounded_trialBounds {P : E →L[ℝ] ℝ} (hP : ∀ v, |P v| ≤ ‖v‖)
    {x : Table N w E} (hx : x ∈ D.box) {a L U : ℝ} {S : ℕ} {Ω : Label → ℝ}
    (ha : 0 < a) (hC : 0 ≤ D.C) (hρ : D.ρ = Frequencies.ρ S Ω a)
    (hΩ : Frequencies.Admissible S Ω) (hl : ∀ i : Label, L * a ^ i.1 ≤ Ω i)
    (hu : ∀ i : Label, Ω i ≤ U * a ^ i.1) :
    Freeze.TrialBounds N (length w) a (D.C * (3 * U / 2)) D.R (component P x) := by
  apply trialBounds hP hx
  intro j i
  rw [hρ, mul_assoc D.C]
  exact mul_le_mul_of_nonneg_left (hΩ.scaled_shape ha j i (hl i) (hu i)).2 hC

theorem offset_le {P : E →L[ℝ] ℝ} (hP : ∀ v, |P v| ≤ ‖v‖) {x : Table N w E}
    (hx : x ∈ D.box) {a C : ℝ}
    (hs : ∀ j i, D.C * D.ρ j i ≤ C * (a ^ i.1 / a ^ j))
    (hr : Summable (fun l => D.R l ^ 2)) :
    0 ≤ terminal P x ∧ terminal P x ≤ 2 * ∑' l, D.R l ^ 2 :=
  ⟨Freeze.terminal_nonneg .., (trialBounds hP hx hs).offset_bound hr⟩

end Data
end Kirchhoff.Cascade.Trial
