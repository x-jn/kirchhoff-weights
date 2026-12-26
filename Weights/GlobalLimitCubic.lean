module

public import Weights.GlobalLimitAnalytic

@[expose] public section

/-!
# The cubic velocity weight is strictly stronger

At each last integer of a plateau the exponential weight at radius one
is exactly that integer. Immediately to the right of this point the
height of the next plateau is at least the previous integer itself.
This forces divergence of the integral despite the sparse low values.
-/

noncomputable section
namespace Kirchhoff.Weights

open Set Filter Real MeasureTheory
open scoped Topology

namespace CubicExample

/-- In the paper the sequence starts at index one. -/
def N : ℕ → ℕ
  | 0 => 2
  | j+1 => ⌈exp (N j : ℝ)⌉₊

theorem step (j : ℕ) : exp (N j : ℝ) ≤ (N (j+1) : ℝ) := by
  rw [N]
  exact Nat.le_ceil _

theorem increasing : StrictMono N := by
  apply strictMono_nat_of_lt_succ
  intro j
  exact Nat.cast_lt (α := ℝ) |>.mp
    ((lt_add_one (N j : ℝ)).trans_le ((Real.add_one_le_exp _).trans (step j)))

theorem N_pos (j : ℕ) : 0 < (N j : ℝ) := by
  have h := increasing.monotone (Nat.zero_le j)
  rw [N] at h
  exact Nat.cast_pos.mpr (by omega)

theorem double (j : ℕ) : 2 * (N j : ℝ) ≤ (N (j+1) : ℝ) := by
  let r := (N j : ℝ) / 2
  have hr : 0 ≤ r := by unfold r; positivity
  have hs := pow_le_pow_left₀ (add_nonneg hr zero_le_one) (Real.add_one_le_exp r) 2
  rw [sq (exp _),← exp_add,show r+r = (N j : ℝ) by unfold r;ring] at hs
  apply le_trans _ (step j)
  unfold r at hs
  linarith only [hs,sq_nonneg ((N j:ℝ) / 2 - 1)]

theorem geometric (j : ℕ) : (2:ℝ)^j ≤ N j := by
  induction j with
  | zero => simp [N]
  | succ j h =>
    rw [pow_succ,mul_comm]
    exact (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 2)).trans (double j)

theorem N_ge (j : ℕ) : 1 ≤ (N j : ℝ) :=
  (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)).trans (geometric j)

theorem N_top : Tendsto (fun j => (N j : ℝ)) atTop atTop :=
  tendsto_atTop_mono geometric (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))

theorem exists_above (x : ℝ) : ∃ j, x ≤ (N j : ℝ) :=
  (N_top.eventually (eventually_ge_atTop x)).exists

open Classical in
def index (x : ℝ) := Nat.find (exists_above x)

theorem index_ge (x : ℝ) : x ≤ (N (index x) : ℝ) := by
  classical
  exact Nat.find_spec (exists_above x)

theorem index_le {x : ℝ} {j : ℕ} (h : x ≤ (N j : ℝ)) : index x ≤ j := by
  classical
  exact Nat.find_min' (exists_above x) h

def φ (x : ℝ) : ℝ := log (N (index x) : ℝ)

theorem weight : IsWeight φ := by
  refine ⟨fun _ _ => log_nonneg (N_ge _),?_⟩
  intro x _ y _ hxy
  exact Real.log_le_log (N_pos _) (Nat.cast_le.mpr
    (increasing.monotone (index_le (hxy.trans (index_ge y)))))

theorem plateau (j : ℕ) {x : ℝ} (hx : (N j:ℝ) < x) (hy : x ≤ (N (j+1):ℝ)) :
    φ x = log (N (j+1) : ℝ) := by
  have hl : j < index x := increasing.lt_iff_lt.mp (Nat.cast_lt.mp (hx.trans_le (index_ge x)))
  rw [φ, le_antisymm (index_le hy) (Nat.succ_le_of_lt hl)]

theorem endpoint (j : ℕ) : φ (N j : ℝ) = log (N j : ℝ) := by
  have h : j ≤ index (N j) := increasing.le_iff_le.mp (Nat.cast_le.mp (index_ge _))
  rw [φ, le_antisymm (index_le le_rfl) h]

theorem divergent : ¬ FiniteWeight φ := by
  intro hf
  have hu : Tendsto (fun j => (N j:ℝ)+1) atTop atTop :=
    tendsto_atTop_mono (fun j => (lt_add_one _).le) N_top
  obtain ⟨j,hj⟩ := ((hf.sublinear weight).comp hu |>.eventually
    (eventually_lt_nhds (by norm_num : (0:ℝ) < 1/2))).exists
  change φ ((N j:ℝ)+1) / ((N j:ℝ)+1) < 1 / 2 at hj
  have hx := Nat.cast_le (α := ℝ) |>.mpr (Nat.succ_le_of_lt (increasing (Nat.lt_succ_self j)))
  push_cast at hx
  have hlog := Real.log_le_log (exp_pos _) (step j)
  rw [log_exp] at hlog
  rw [plateau j (lt_add_one _) hx, div_lt_iff₀ (by positivity)] at hj
  linarith only [hj,hlog,N_ge j]

def modeIndex (j : ℕ) := N j - 1

theorem frequency (j : ℕ) : freq (modeIndex j) = N j := by
  have h : 1 ≤ N j := Nat.cast_pos.mp (N_pos j)
  unfold freq modeIndex
  rw [Nat.cast_sub h,Nat.cast_one,sub_add_cancel]

theorem modeIndex_injective : Function.Injective modeIndex := by
  intro j k he
  apply increasing.injective
  apply Nat.cast_injective (R := ℝ)
  rw [← frequency,← frequency,he]

open Classical in
def amplitude (n : ℕ) := (range modeIndex).indicator (fun m => √(1 / freq m ^ 3)) n

theorem vanishes {n : ℕ} (h : n ∉ range modeIndex) : amplitude n = 0 :=
  indicator_of_notMem h _

theorem amplitude_sq (j : ℕ) : amplitude (modeIndex j) ^ 2 = 1 / (N j : ℝ)^3 := by
  rw [amplitude,indicator_of_mem (mem_range_self j),frequency,Real.sq_sqrt (by positivity)]

theorem supported_sum :
    Summable (fun n => exp (φ (freq n)) * freq n * amplitude n ^ 2) := by
  refine (modeIndex_injective.summable_iff ?_).mp ?_
  · intro n hn
    simp [vanishes hn]
  refine Summable.of_nonneg_of_le (fun j => by
    have := freq_pos (modeIndex j)
    simp only [Function.comp_apply]
    positivity) (fun j => ?_) summable_geometric_two
  rw [Function.comp_apply,frequency,endpoint,exp_log (N_pos _),amplitude_sq,div_pow,one_pow]
  have h := N_pos j
  calc
    _ = 1 / (N j:ℝ) := by field_simp
    _ ≤ _ := one_div_le_one_div_of_le (by positivity) (geometric j)

theorem amplitude_summable : Summable (fun n => amplitude n ^ 2) := by
  refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun n => ?_) supported_sum
  have hn : 1 ≤ freq n := by simp [freq]
  exact le_mul_of_one_le_left (sq_nonneg _)
    (one_le_mul_of_one_le_of_one_le (one_le_exp (weight.1 _ hn)) hn)

theorem cubic_fails {r : ℝ} (hr : 0 < r) :
    ¬ Summable (fun n => exp (r * φ (freq n)) * freq n ^ 3 * amplitude n ^ 2) := by
  intro hs
  obtain ⟨j,hj⟩ := ((hs.comp_injective modeIndex_injective).tendsto_atTop_zero.eventually
    (eventually_lt_nhds zero_lt_one)).exists
  simp only [Function.comp_apply,frequency,amplitude_sq] at hj
  rw [mul_assoc,mul_one_div,div_self (pow_ne_zero _ (N_pos j).ne'),mul_one] at hj
  exact (one_le_exp (mul_nonneg hr.le (weight.1 _ (N_ge j)))).not_gt hj

end CubicExample

/-- Genuine real L² data in the global theorem at radius one, excluded
by the cubic velocity condition at *every* positive radius. -/
theorem cubic_velocity_strict :
    ∃ φ g : ℝ → ℝ, IsWeight φ ∧ ¬ FiniteWeight φ ∧
      InitialEnergy φ 1 (fun _ => 0) g ∧ GlobalString (fun _ => 0) g ∧
      ∀ r : ℝ, 0 < r → ¬ Summable (fun n =>
        exp (r * φ (freq n)) * freq n ^ 3 * coeff g n ^ 2) := by
  obtain ⟨g,hg,hc⟩ := exists_coeff CubicExample.amplitude_summable
  have he : InitialEnergy CubicExample.φ 1 (fun _ => 0) g := by
    refine ⟨MemLp.zero,hg,?_⟩
    have hz (n : ℕ) : coeff (fun _ => 0) n = 0 := by simp [coeff]
    simpa only [hc,hz,one_mul,show (0:ℝ)^2 = 0 by norm_num,
      mul_zero,zero_add] using CubicExample.supported_sum
  refine ⟨CubicExample.φ,g,CubicExample.weight,CubicExample.divergent,he,
    global_of_divergent CubicExample.weight CubicExample.divergent ⟨1,zero_lt_one,he⟩,?_⟩
  intro r hr
  simp only [hc]
  exact CubicExample.cubic_fails hr

end Kirchhoff.Weights

