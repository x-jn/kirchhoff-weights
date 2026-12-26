module

public import Damping.TerminalFamilyData
public import Damping.TerminalWeak

@[expose] public section

/-!
# The actual sine coefficients at integral frequencies

The physical basis is indexed by the frequency itself. The compactness
argument uses natural indices starting at zero for frequency one. The
calculation below includes the distinct rescalings of displacement and
velocity and preserves the full exponent of the initial estimate.
-/

noncomputable section
namespace Damping.Terminal

open Kirchhoff Kirchhoff.Cascade Damping.String Set MeasureTheory

/-- The normalized sine coefficient at integer frequency `n`, also zero
at the unused frequency zero. -/
def sineCoefficient (f : ℝ → ℝ) (n : ℕ) : ℝ :=
  ∫ x in Ioo 0 Real.pi, f x * basis n x

theorem sineCoefficient_zero (f : ℝ → ℝ) : sineCoefficient f 0 = 0 := by
  simp [sineCoefficient,basis]

theorem sineCoefficient_succ (f : ℝ → ℝ) (n : ℕ) :
    sineCoefficient f (n+1) = coeff f n := by
  simp only [sineCoefficient,basis_succ,coeff]

/-- Frequency locations and the exceptions at the start in the
coefficient estimate of the construction. -/
structure FrequencyData (ω : Label → ℕ) (R a L A μ C : ℝ) (H : ℕ → ℝ)
    (u₀ u₁ : ℝ → ℝ) : Prop where
  injective : Function.Injective ω
  positive : ∀ i, 1 ≤ ω i
  location : ∀ i, (L/2) * Waits.freq R a i.1 ≤ (ω i : ℝ) ∧
    (ω i : ℝ) ≤ A * Waits.freq R a i.1
  outside : ∀ n ∉ Set.range ω, sineCoefficient u₀ n = 0 ∧ sineCoefficient u₁ n = 0
  estimate : ∀ i : Label, 1 ≤ i.1 → i ≠ (1,.F) →
    |sineCoefficient u₀ (ω i)| + |sineCoefficient u₁ (ω i)| ≤
      C * Real.exp (-μ * H (i.1-1))

namespace Approximation.Trajectory

variable {β E R a L A μ C : ℝ} {g : ℝ → ℝ} {Q : Approximation β E g}
  {e : Label → ℕ} {H : ℕ → ℝ} (S : Q.Trajectory)

theorem fourier {t : ℝ} (ht : t ∈ Ico 0 S.time) :
    sineCoefficient (S.field t) = unweight S.displacement t ∧
    sineCoefficient (velocity S.field t) = slots S.speed t := by
  have h := S.solves.coefficients S.normalized.rapidX.div_freq S.normalized.rapidV ht
  constructor
  · funext n
    cases n with
    | zero => exact sineCoefficient_zero _
    | succ n => exact (sineCoefficient_succ _ n).trans (h n).1
  · funext n
    cases n with
    | zero => exact sineCoefficient_zero _
    | succ n => exact (sineCoefficient_succ _ n).trans (h n).2

theorem initial_bound (n : ℕ) :
    |sineCoefficient (S.field 0) (n+1)| + |sineCoefficient (velocity S.field 0) (n+1)| ≤
      (2 / β) * |Q.B n| := by
  have hb := Q.hβ.1
  have hs : β ≤ √β := Real.le_sqrt_of_sq_le (by nlinarith [Q.hβ.2])
  have hf : β ≤ √β * freq n := hs.trans
    (le_mul_of_one_le_right (Real.sqrt_nonneg _) (le_add_of_nonneg_left (Nat.cast_nonneg _)))
  have hx : |S.x 0 n| ≤ |Q.B n| := sq_le_sq.mp
    ((le_add_of_nonneg_right (sq_nonneg _)).trans (S.prepared n))
  have hv : |S.v 0 n| ≤ |Q.B n| := sq_le_sq.mp
    ((le_add_of_nonneg_left (sq_nonneg _)).trans (S.prepared n))
  obtain ⟨h₀,h₁⟩ := S.fourier (left_mem_Ico.mpr S.time_pos)
  rw [h₀,h₁,unweight_succ,slots_succ,displacement,speed,Rescale.X,Rescale.V,
    zero_div,div_div,abs_div,abs_div,abs_of_pos hb,abs_of_pos (hb.trans_le hf)]
  calc
    _ ≤ |Q.B n| / β + |Q.B n| / β := add_le_add
      (div_le_div₀ (abs_nonneg _) hx hb hf) (div_le_div_of_nonneg_right hv hb.le)
    _ = _ := by ring

theorem frequency_data (h : Q.LabelBound e R a L A μ C H) (hC : 0 ≤ C) :
    FrequencyData (fun i => e i + 1) R a L A μ ((2/β)*C) H (S.field 0) (velocity S.field 0) := by
  refine ⟨fun _ _ hij => h.1 (Nat.succ.inj hij),fun _ => Nat.succ_pos _,?_,?_,?_⟩
  · intro i
    rw [freq_cast]
    exact h.2.1 i
  · rintro (_|n) hn
    · exact ⟨sineCoefficient_zero _,sineCoefficient_zero _⟩
    have hn' : n ∉ Set.range e := by
      rintro ⟨i,rfl⟩
      exact hn ⟨i,rfl⟩
    have hu := S.initial_bound n
    rw [h.2.2.1 n hn',abs_zero,mul_zero] at hu
    exact ⟨abs_nonpos_iff.mp ((le_add_of_nonneg_right (abs_nonneg _)).trans hu),
      abs_nonpos_iff.mp ((le_add_of_nonneg_left (abs_nonneg _)).trans hu)⟩
  intro i hi hne
  have hB := sq_le_sq.mp (h.2.2.2 i hi hne)
  rw [abs_of_nonneg (mul_nonneg hC (Real.exp_pos _).le)] at hB
  rw [mul_assoc]
  exact (S.initial_bound _).trans (mul_le_mul_of_nonneg_left hB
    (div_nonneg (by norm_num) Q.hβ.1.le))

end Approximation.Trajectory
end Damping.Terminal
