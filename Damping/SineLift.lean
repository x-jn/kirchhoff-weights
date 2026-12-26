module

public import Damping.SineJets
public import Damping.SineLiftGraph

@[expose] public section

/-!
# A rapidly convergent cascade gives the count-measure solution

The two inputs are the actual differentiated displacement and velocity
coefficients. The conversion checks the graph topology, the unshifted
coefficient in the Kirchhoff term, and the modal equations at all times
on the half-open interval.
-/

noncomputable section
open Set Filter MeasureTheory Kirchhoff Kirchhoff.TimeJet
open scoped Topology

namespace Damping.String

variable {T t : ℝ} {a x v : ℝ → ℕ → ℝ} {γ : ℝ → ℝ}

@[simp] theorem positiveModes_slots (a : ℝ → ℕ → ℝ) : positiveModes (slots a) = a := rfl

@[simp] theorem unweight_zero (x : ℝ → ℕ → ℝ) (t : ℝ) : unweight x t 0 = 0 := rfl

@[simp] theorem unweight_succ (x : ℝ → ℕ → ℝ) (t : ℝ) (n : ℕ) :
    unweight x t (n+1) = x t n / freq n := rfl

theorem freq_mul_unweight (x : ℝ → ℕ → ℝ) (t : ℝ) (n : ℕ) :
    freq n * positiveModes (unweight x) t n = x t n :=
  mul_div_cancel₀ _ (freq_ne_zero n)

theorem stiffness_unweight (hx : RapidOn T x) (ht : t ∈ Ico 0 T) :
    stiffness (unweight x) t = 1 + modalStrain x t := by
  rw [stiffness_eq (u := unweight x) hx.div_freq ht]
  simp only [freq_mul_unweight]

/-- Unweighted coefficients already in sine normalization. -/
theorem solves_of_modes (hT : 0 < T) (ha : RapidOn T a) (hv : RapidOn T v)
    (hda : Derives T a v) (hdv : Derives T v (force γ a v)) :
    Solves γ (Ico 0 T) (slots a 0) (slots v 0) (slots a) (slots v) := by
  have hca (n : ℕ) : ContinuousOn (fun s => a s n) (Ico 0 T) :=
    fun _ ht => ((hda _ ht n).mono Ico_subset_Ici_self).continuousWithinAt
  have hcv (n : ℕ) : ContinuousOn (fun s => v s n) (Ico 0 T) :=
    fun _ ht => ((hdv _ ht n).mono Ico_subset_Ici_self).continuousWithinAt
  refine ⟨rfl, rfl, ⟨le_rfl, hT⟩, fun _ ht => Lift.domain ha hv ht,
    fun _ ht => Lift.graph_continuity ha hv hca hcv ht, Measure.ae_count_iff.mpr ?_⟩
  intro n
  refine ⟨rfl, rfl, ?_, ?_⟩
  · intro r hr
    cases n with
    | zero => exact hasDerivWithinAt_const _ _ _
    | succ i => exact (hda r hr i).mono Ico_subset_Ici_self
  · intro r hr
    cases n with
    | zero =>
      simp only [slots_zero, smul_zero, sub_zero]
      exact hasDerivWithinAt_const _ _ _
    | succ i =>
      change HasDerivWithinAt (fun s => v s i)
        ((-(↑(i+1 : ℕ) * stiffness (slots a) r)) • ((↑(i+1 : ℕ) : ℝ) • a r i) -
          (2 * γ ↑(i+1 : ℕ)) • v r i) _ _
      rw [freq_cast, stiffness_eq (u := slots a) ha hr, positiveModes_slots,
        smul_eq_mul, smul_eq_mul, smul_eq_mul]
      exact (hdv r hr i).mono Ico_subset_Ici_self

/-- Frequency-weighted displacement modes in normalized physical time. -/
theorem solves_of_weighted_modes (hT : 0 < T) (hx : RapidOn T x) (hv : RapidOn T v)
    (dx : ∀ t ∈ Ico 0 T, ∀ n, HasDerivWithinAt (fun s => x s n) (freq n * v t n) (Ici 0) t)
    (dv : ∀ t ∈ Ico 0 T, ∀ n, HasDerivWithinAt (fun s => v s n)
      (-(freq n * (1 + modalStrain x t)) * x t n - 2 * γ (freq n) * v t n) (Ici 0) t) :
    Solves γ (Ico 0 T) (unweight x 0) (slots v 0) (unweight x) (slots v) := by
  refine solves_of_modes hT hx.div_freq hv ?_ ?_
  · intro r hr n
    have h := (dx r hr n).div_const (freq n)
    rw [mul_div_cancel_left₀ _ (freq_ne_zero n)] at h
    exact h
  · intro r hr n
    simp only [force, mul_div_cancel₀ _ (freq_ne_zero _)]
    exact dv r hr n

end Damping.String
