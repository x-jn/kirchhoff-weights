module

public import Kirchhoff.Certificate.Advance
public import Kirchhoff.Certificate.LongStep
public import Kirchhoff.Certificate.Nodes

@[expose] public section

/-!
# Taylor steps up to three sixty-fourths

The Euclidean bounds permit a longer real substep. The algorithm below uses
the same integer operations on jets. It accepts any truncation degree from
6 to 42, including the original degree 42, and any step sign. At degree 42
its rounded radius is exactly the one used in the shorter-step proof.
-/

namespace Kirchhoff.Certificate.LongStep

open Taylor Set Finset
open scoped ContDiff

/-- Radius in ticks for a local majorant `m` in ticks and Taylor degree `n`. -/
def tail (m : ℤ) (n : ℕ) : ℤ := m / 2 ^ (3 * n - 18) + 1

theorem tail_42 (m : ℤ) : tail m 42 = Certificate.tail m := rfl

/-- A polynomial evaluator with the indicated order, input and displacement. -/
abbrev Evaluator := State B → B → Bool → ℕ → State B

def advanceWith (p : Evaluator) (u : State B) (dt : B) (full : Bool) (n : ℕ) : State B :=
  (p u dt full n).inflate (tail (mass u full) n)

def stepsWith (p : Evaluator) (u : State B) (dt : B) (full : Bool) (n m : ℕ) : State B :=
  (fun v => advanceWith p v dt full n)^[m] u

def advance {σ : Type} (sch : Scheme σ) (u : State B) (dt : B) (full : Bool) (n : ℕ) :
    State B := advanceWith sch.polynomial u dt full n

def steps {σ : Type} (sch : Scheme σ) (u : State B) (dt : B) (full : Bool) (n m : ℕ) :
    State B := stepsWith sch.polynomial u dt full n m

/-- Eighty equal nominal substeps, computed from the frozen integer times. -/
def dt80 (i : Fin 91) : B := (B.coord (input i).t).divNat 80

theorem mem_dt80 (i : Fin 91) : (dt80 i).Mem (Section.trial i / 80) := by
  simpa only [dt80, Section.trial, Section.coord, Nat.cast_ofNat] using
    (B.mem_coord (input i).t).divNat (k := 80) (by decide)

theorem dt80_size : ∀ i, 64 * (dt80 i).size ≤ 3 * unit := by decide +kernel

variable {u : State B} {dt : B} {full : Bool} {n : ℕ} {s t h M : ℝ}
variable {q : Fin 8 → ℝ → ℝ} {f g : ℝ → ℝ}

theorem abs_le_H (hd : dt.Mem h) (hsize : 64 * dt.size ≤ 3 * unit) : |h| ≤ H := by
  have hs : (64 : ℝ) * dt.size ≤ 3 * unit := by exact_mod_cast hsize
  rw [H_eq]
  apply (mul_le_mul_iff_left₀ unit_pos_real).mp
  linarith only [hd.size_le, hs]

theorem substep_abs_le (hh : |h| ≤ H) (hs : s ∈ uIcc t (t + h)) : |s - t| ≤ H := by
  rw [abs_le] at hh ⊢
  rcases mem_uIcc.mp hs with hs | hs <;> constructor <;> linarith only [hh.1, hh.2, hs.1, hs.2]

/-- The unrounded error budget. -/
noncomputable def error (M : ℝ) (n : ℕ) : ℝ := 2 ^ 18 * M * (1/8)^n

theorem error_ticks (m : ℤ) (hn : 6 ≤ n) :
    error ((m : ℝ) / unit) n * unit = (m : ℝ) / 2 ^ (3 * n - 18) := by
  have he : (2 : ℝ) ^ (3 * n) = 2 ^ (3 * n - 18) * 2 ^ 18 := by
    rw [← pow_add, Nat.sub_add_cancel (by omega : 18 ≤ 3 * n)]
  have hr : ((1/8 : ℝ) ^ n) = 1 / 2 ^ (3 * n) := by
    rw [pow_mul, div_pow, one_pow]
    norm_num
  rw [error, hr, he]
  have hu := unit_pos_real.ne'
  field_simp

theorem error_lt_tail (m : ℤ) (hn : 6 ≤ n) :
    error ((m : ℝ) / unit) n * unit < tail m n := by
  have hm : m < tail m n * 2 ^ (3 * n - 18) :=
    (Int.ediv_lt_iff_lt_mul (show (0 : ℤ) < 2 ^ (3 * n - 18) by positivity)).mp
      (lt_add_of_pos_right _ (by decide : (0 : ℤ) < 1))
  rw [error_ticks m hn, div_lt_iff₀ (by positivity : (0 : ℝ) < 2 ^ (3 * n - 18))]
  have hc := (Int.cast_lt (R := ℝ)).mpr hm
  rw [Int.cast_mul, Int.cast_pow, Int.cast_ofNat] at hc
  exact hc

theorem mem_inflate_tail {m : ℤ} {a : B} {x y : ℝ} (hn : 6 ≤ n)
    (ha : a.Mem x) (he : |y - x| ≤ error ((m : ℝ) / unit) n) :
    (a.inflate (tail m n)).Mem y :=
  ha.inflate ((mul_le_mul_of_nonneg_right he unit_pos_real.le).trans (error_lt_tail m hn).le)


theorem pos_remainder (hf : ContDiff ℝ ∞ f) (hh : |h| ≤ H) (hM : 1 ≤ M)
    (hb : ∀ s ∈ uIcc t (t + h), |jet H s f (n + 1)| ≤ 2048 * M * (1/8)^(n + 1)) :
    |f (t + h) - ∑ k ∈ range (n + 1), jet h t f k| ≤ error M n := by
  refine (jet_remainder_le hf hh n hb).trans ?_
  have hm : 0 ≤ M * (1/8)^n := mul_nonneg (by linarith only [hM]) (by positivity)
  rw [pow_succ, error]
  linarith only [hm]

/-- Undo the length scaling on the physical derivative. At degree at most
42 the resulting factor is bounded by `2048 * 44 / (64 * H)`. -/
theorem deriv_jet_bound (hM : 1 ≤ M) (hn : n ≤ 42)
    (hb : |jet H s f (n + 2)| ≤ 2048 * M * (1/8)^(n + 2)) :
    |jet H s (deriv f) (n + 1)| ≤ error M n := by
  have ht : (n : ℝ) ≤ 42 := by exact_mod_cast hn
  have h₂ : 0 < (n : ℝ) + 1 + 1 := by positivity
  have hm : 0 ≤ M := by linarith only [hM]
  rw [jet_succ H s f (n + 1), Nat.cast_add, Nat.cast_one, abs_div, abs_mul,
    abs_of_pos H_pos, abs_of_pos h₂] at hb
  have h₁ := (div_le_iff₀ h₂).mp hb
  apply (mul_le_mul_iff_right₀ H_pos).mp
  refine h₁.trans ?_
  calc
    _ ≤ 2048 * M * (1/8)^(n + 2) * 44 :=
      mul_le_mul_of_nonneg_left (by linarith only [ht]) (by positivity)
    _ ≤ H * error M n := by
      have hmq : 0 ≤ M * (1/8)^n := by positivity
      rw [H_eq, error, pow_add]
      linarith only [hmq]

theorem deriv_remainder (hf : ContDiff ℝ ∞ f) (hh : |h| ≤ H) (hM : 1 ≤ M)
    (hn : n ≤ 42) (hb : ∀ s ∈ uIcc t (t + h), |jet H s f (n + 2)| ≤ 2048 * M * (1/8)^(n + 2)) :
    |deriv f (t + h) - (deriv f t +
      ∑ k ∈ range n, h * jet h t (deriv (deriv f)) k / ((k : ℝ) + 1))| ≤ error M n := by
  rw [← sum_jet_eq_initial_add]
  exact jet_remainder_le (contDiff_infty_iff_deriv.mp hf).2 hh n
    (fun s hs => deriv_jet_bound hM hn (hb s hs))

theorem integral_remainder (hg : ContDiff ℝ ∞ g) (hh : |h| ≤ H) (hM : 1 ≤ M)
    (hb : ∀ s ∈ uIcc t (t + h), |jet H s g n| ≤ 2 ^ 18 * (1/8)^n) (I : ℝ) :
    |(I + ∫ x in t..t + h, g x) -
      (I + ∑ k ∈ range n, h * jet h t g k / ((k : ℝ) + 1))| ≤ error M n := by
  refine (integral_jet_remainder_le hg hh I n hb).trans ?_
  have hpos : 0 ≤ (1/8 : ℝ)^n := by positivity
  have hsep : (1/8 : ℝ)^n ≤ M * (1/8)^n := le_mul_of_one_le_left hpos hM
  refine (div_le_self (mul_nonneg H_pos.le (by positivity))
    (by simp : (1 : ℝ) ≤ (n : ℝ) + 1)).trans ?_
  rw [H_eq, error]
  linarith only [hsep, hpos]

private theorem mem_inflate {v : State B} (e : Equations q full) (hh : |h| ≤ H)
    (hn : 6 ≤ n) (hn' : n ≤ 42)
    (hQ : ∀ i, active full i → ∀ s ∈ uIcc t (t + h), ∀ k,
      |jet H s (q i) k| ≤ 2048 * ((mass u full : ℝ) / unit) * (1/8)^k)
    (hI : ∀ j, ∀ s ∈ uIcc t (t + h), |jet H s (density q j) n| ≤ 2^18 * (1/8)^n)
    (hv : v.Mem (realPolynomial (state q t) h (fun i => jet h t (q i))
      (fun i => jet h t (deriv (deriv (q i)))) (fun j => jet h t (density q j)) n) full) :
    (v.inflate (tail (mass u full) n)).Mem (state q (t + h)) full := by
  have hm := one_le_scaled_of_unit_le (unit_le_mass u full)
  refine ⟨?_, ?_, ?_⟩
  · intro i hi
    exact mem_inflate_tail hn (hv.q i hi)
      (pos_remainder (e.smooth i hi) hh hm (fun s hs => hQ i hi s hs (n + 1)))
  · intro i hi
    exact mem_inflate_tail hn (hv.d i hi)
      (deriv_remainder (e.smooth i hi) hh hm hn' (fun s hs => hQ i hi s hs (n + 2)))
  · intro hf j
    have hg := e.contDiff_density j
    have hv' := integral_remainder hg hh hm (hI j) (∫ x in (0:ℝ)..t, density q j x)
    rw [intervalIntegral.integral_add_adjacent_intervals (hg.continuous.intervalIntegrable _ _)
      (hg.continuous.intervalIntegrable _ _)] at hv'
    exact mem_inflate_tail hn (hv.integ hf j) hv'

variable {σ : Type} {sch : Scheme σ} {arr : σ → Array B} {p : Evaluator}

theorem advance_42 (sch : Scheme σ) (u : State B) (dt : B) (full : Bool) :
    advance sch u dt full 42 = sch.advance u dt full := rfl

theorem steps_42 (sch : Scheme σ) (u : State B) (dt : B) (full : Bool) (m : ℕ) :
    steps sch u dt full 42 m = sch.steps u dt full m := rfl

theorem stepsWith_add (p : Evaluator) (u : State B) (dt : B) (full : Bool) (n j k : ℕ) :
    stepsWith p u dt full n (j + k) =
    stepsWith p (stepsWith p u dt full n j) dt full n k := by
  rw [Nat.add_comm j k]
  exact Function.iterate_add_apply _ _ _ _

theorem evaluator_eq (hp : ∀ u dt full n, p u dt full n = Taylor.polynomial u dt full n) :
    p = Taylor.polynomial :=
  funext fun u => funext fun dt => funext fun full => funext fun n => hp u dt full n

private theorem base_jets_at (e : Equations q full)
    (hE : EventBox.energy (state q 0) = 1001/2000) (s : ℝ) :
    (∀ k, |jet H s (q 0) k| ≤ (1/8)^k) ∧ (∀ k, |jet H s (q 1) k| ≤ (1/8)^k) :=
  LongStep.base_jets s (e.smooth _ (active_zero full)) (e.smooth _ (active_one full))
    e.low e.high (e.energy hE)

private theorem density_bound (hn : n ≤ 42) (e : Equations q full)
    (hE : EventBox.energy (state q 0) = 1001/2000) (j : Fin 2) (s : ℝ) :
    |jet H s (density q j) n| ≤ 2^18 * (1/8)^n := by
  obtain ⟨hx, hy⟩ := base_jets_at e hE s
  rw [show jet H s (density q j) n = _ from jet_integrand H s (1/2000)
    (e.smooth _ (active_zero full)) (e.smooth _ (active_one full))
    (e.smooth _ (active_base full j)) n]
  refine LongStep.integrand_bound n hn hx hy ?_
  fin_cases j
  · exact hx
  · exact hy

/-- At most the factor `2048 * M` is needed for any of the eight positions.
All auxiliaries are estimated from their actual incoming enclosures. -/
theorem jet_bound (e : Equations q full)
    (hE : EventBox.energy (state q 0) = 1001/2000) (hu : u.Mem (state q t) full)
    (hstep : |s - t| ≤ H) (i : Fin 8) (hi : active full i) :
    ∀ k, |jet H s (q i) k| ≤ 2048 * ((mass u full : ℝ) / unit) * (1/8)^k := by
  have hm := one_le_scaled_of_unit_le (unit_le_mass u full)
  by_cases hi' : i.val < 2
  · obtain ⟨hx, hy⟩ := base_jets_at e hE s
    intro k
    have hki : |jet H s (q i) k| ≤ (1/8)^k := by
      have : i = 0 ∨ i = 1 := by omega
      rcases this with rfl | rfl
      · exact hx k
      · exact hy k
    exact hki.trans (le_mul_of_one_le_left (by positivity) (by linarith only [hm]))
  have hf := hi.resolve_right hi'
  subst full
  have hx := e.smooth _ (active_zero true)
  have hy := e.smooth _ (active_one true)
  have hu' := hu.aux_bounds
  have h₂₃ := LongStep.variation_jets hstep hx hy e.low e.high (e.energy hE)
    (e.smooth 2 (.inl rfl)) (e.smooth 3 (.inl rfl)) (e.eqn 2 (.inl rfl)) (e.eqn 3 (.inl rfl))
    (hu' 2 (by decide)).1 (hu' 2 (by decide)).2 (hu' 3 (by decide)).1 (hu' 3 (by decide)).2
  have h₄₅ := LongStep.variation_jets hstep hx hy e.low e.high (e.energy hE)
    (e.smooth 4 (.inl rfl)) (e.smooth 5 (.inl rfl)) (e.eqn 4 (.inl rfl)) (e.eqn 5 (.inl rfl))
    (hu' 4 (by decide)).1 (hu' 4 (by decide)).2 (hu' 5 (by decide)).1 (hu' 5 (by decide)).2
  have h₆₇ := LongStep.passive_jets hstep hx hy e.low e.high (e.energy hE)
    (e.smooth 6 (.inl rfl)) (e.smooth 7 (.inl rfl)) (e.eqn 6 (.inl rfl)) (e.eqn 7 (.inl rfl))
    (hu' 6 (by decide)).1 (hu' 6 (by decide)).2 (hu' 7 (by decide)).1 (hu' 7 (by decide)).2
  have : i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl
  · exact h₂₃.1
  · exact h₂₃.2
  · exact h₄₅.1
  · exact h₄₅.2
  · exact h₆₇.1
  · exact h₆₇.2

/-- The longer substep is sound for any certified coefficient storage. -/
theorem mem_advance (hs : sch.Sound arr) (e : Equations q full)
    (hE : EventBox.energy (state q 0) = 1001/2000) (hu : u.Mem (state q t) full)
    (hd : dt.Mem h) (hsize : 64 * dt.size ≤ 3 * unit) (hn : 6 ≤ n) (hn' : n ≤ 42) :
    (advance sch u dt full n).Mem (state q (t + h)) full := by
  have hh := abs_le_H hd hsize
  have hp := hs.mem_polynomial hu hd (e.recurrence t h) n
  exact mem_inflate (u := u) e hh hn hn'
    (fun i hi _ hseg => jet_bound e hE hu (substep_abs_le hh hseg) i hi)
    (fun j s _ => density_bound hn' e hE j s) hp

theorem mem_steps (hs : sch.Sound arr) (e : Equations q full)
    (hE : EventBox.energy (state q 0) = 1001/2000) (hu : u.Mem (state q t) full)
    (hd : dt.Mem h) (hsize : 64 * dt.size ≤ 3 * unit) (hn : 6 ≤ n) (hn' : n ≤ 42) (m : ℕ) :
    (steps sch u dt full n m).Mem (state q (t + m * h)) full := by
  induction m with
  | zero =>
    rw [Nat.cast_zero, zero_mul, add_zero]
    exact hu
  | succ m ih =>
    have he : steps sch u dt full n (m + 1) =
        advance sch (steps sch u dt full n m) dt full n :=
      Function.iterate_succ_apply' (fun v => advance sch v dt full n) m u
    rw [he, Nat.cast_succ, add_mul, one_mul, ← add_assoc]
    exact mem_advance hs e hE ih hd hsize hn hn'

theorem mem_80 (hs : sch.Sound arr) (e : Equations q full)
    (hE : EventBox.energy (state q 0) = 1001/2000) (hu : u.Mem (state q 0) full)
    (hd : dt.Mem (h / 80)) (hsize : 64 * dt.size ≤ 3 * unit) (hn : 6 ≤ n) (hn' : n ≤ 42) :
    (steps sch u dt full n 80).Mem (state q h) full := by
  have hp := mem_steps hs e hE hu hd hsize hn hn' 80
  rw [show 0 + ((80 : ℕ) : ℝ) * (h / 80) = h by push_cast; ring] at hp
  exact hp

/-- A separately implemented polynomial evaluator may be substituted after
proving equality of its outputs, for both points and full boxes. -/
theorem mem_advanceWith (hp : ∀ u dt full n, p u dt full n = Taylor.polynomial u dt full n)
    (e : Equations q full) (hE : EventBox.energy (state q 0) = 1001/2000)
    (hu : u.Mem (state q t) full) (hd : dt.Mem h) (hsize : 64 * dt.size ≤ 3 * unit)
    (hn : 6 ≤ n) (hn' : n ≤ 42) :
    (advanceWith p u dt full n).Mem (state q (t + h)) full := by
  rw [evaluator_eq hp]
  exact mem_advance reference_sound e hE hu hd hsize hn hn'

theorem mem_stepsWith (hp : ∀ u dt full n, p u dt full n = Taylor.polynomial u dt full n)
    (e : Equations q full) (hE : EventBox.energy (state q 0) = 1001/2000)
    (hu : u.Mem (state q t) full) (hd : dt.Mem h) (hsize : 64 * dt.size ≤ 3 * unit)
    (hn : 6 ≤ n) (hn' : n ≤ 42) (m : ℕ) :
    (stepsWith p u dt full n m).Mem (state q (t + m * h)) full := by
  rw [evaluator_eq hp]
  exact mem_steps reference_sound e hE hu hd hsize hn hn' m

theorem mem_80With (hp : ∀ u dt full n, p u dt full n = Taylor.polynomial u dt full n)
    (e : Equations q full) (hE : EventBox.energy (state q 0) = 1001/2000)
    (hu : u.Mem (state q 0) full) (hd : dt.Mem (h / 80)) (hsize : 64 * dt.size ≤ 3 * unit)
    (hn : 6 ≤ n) (hn' : n ≤ 42) :
    (stepsWith p u dt full n 80).Mem (state q h) full := by
  rw [evaluator_eq hp]
  exact mem_80 reference_sound e hE hu hd hsize hn hn'

end Kirchhoff.Certificate.LongStep
