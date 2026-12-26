module

public import Damping.TerminalData
public import Damping.SparseCriterion
public import Damping.SparseCaps
public import Damping.SineResult

@[expose] public section

/-!
# Weighted initial data before the compactness argument

The general interface accepts moments of the envelope itself. A separate
estimate supplies these moments for the concrete family of long waits.
The distinguished first label and the bottom generation are unrestricted.
-/

noncomputable section
namespace Damping.Terminal.Approximation

open Kirchhoff Filter
open scoped Topology
open Damping.String

variable {β E : ℝ} {γ φ : ℝ → ℝ}

/-- Weighted moments of the initial envelope, without any choice of waits. -/
def Moments (P : Approximation β E γ) (φ : ℝ → ℝ) : Prop :=
  ∀ Θ q : ℝ, 0 < Θ → 0 < q →
    Summable (fun n => Real.exp (Θ * φ (freq n)) * freq n ^ q * P.B n ^ 2)

/-- Location and size of the initial envelope for an arbitrary sequence H. -/
def LongBound (P : Approximation β E γ) (R a A μ C : ℝ) (H : ℕ → ℝ) : Prop :=
  ∃ (D : Type) (F : D) (e : ℕ × D → ℕ),
    (∀ i, freq (e i) ≤ A * Waits.freq R a i.1) ∧
    (∀ n ∉ Set.range e, P.B n = 0) ∧
    ∀ i : ℕ × D, 1 ≤ i.1 → i ≠ (1,F) →
      P.B (e i)^2 ≤ (C * Real.exp (-μ * H (i.1-1)))^2

/-- The concrete sequence used for the convergent integral criterion. -/
def SparseBound (P : Approximation β E γ) (φ : ℝ → ℝ) : Prop :=
  ∃ (R a A μ C : ℝ) (k : ℕ),
    1 ≤ R ∧ 1 < a ∧ 1 ≤ A ∧ 0 < μ ∧ 0 ≤ C ∧ 1 ≤ k ∧ A ≤ a ^ (k-1) ∧
    P.LongBound R a A μ C (Waits.long γ φ (Waits.tail γ φ) R a A k)

variable {P : Approximation β E γ}

theorem LongBound.moments {R a A μ C : ℝ} {H : ℕ → ℝ} {I : ℝ → ℝ}
    (h : P.LongBound R a A μ C H)
    (hR : 0 < R) (ha : 1 < a) (hA : 0 < A) (hμ : 0 < μ) (hC : 0 ≤ C)
    (hI : Tendsto I atTop (𝓝 0)) (hH : ∀ j, Real.log (Waits.freq R a j) ^ 2 ≤ H j)
    (hφ : ∀ l : ℕ, 1 ≤ l → ∀ n : ℝ, 1 ≤ n → n ≤ A * Waits.freq R a l →
      φ n ≤ Real.sqrt (I (Waits.freq R a l)) * H (l - 1)) : P.Moments φ := by
  obtain ⟨D,F,e,hcap,hoff,hcoeff⟩ := h
  let b := slots (fun _ => P.B) 0
  have hc : ∀ i, ((e i + 1 : ℕ) : ℝ) ≤ A * Waits.freq R a i.1 := by
    intro i
    simpa only [Nat.cast_add,Nat.cast_one,freq] using hcap i
  have ho : ∀ n, (¬ ∃ i, e i + 1 = n) → b n = 0 ∧ (0 : ℝ) = 0 := by
    rintro (_|n) hn
    · exact ⟨rfl,rfl⟩
    · exact ⟨hoff n (by rintro ⟨i,hi⟩; exact hn ⟨i,congrArg Nat.succ hi⟩),rfl⟩
  have hall : AllWeights φ b (fun _ => 0) := by
    refine Sparse.summable (ω := fun l d => e (l,d) + 1) (u₀ := b) (u₁ := fun _ => 0)
      (C := C) F hR ha hA hμ hI hH hφ (fun l d => hc (l,d)) ?_ ?_
    · intro n _ hn
      apply ho
      rintro ⟨⟨l,d⟩,hi⟩
      exact hn ⟨l,d,hi.symm⟩
    intro l d hi hne
    rw [abs_zero,add_zero]
    change |P.B (e (l,d))| ≤ _
    apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
    rw [sq_abs]
    exact hcoeff (l,d) hi hne
  intro Θ q hΘ hq
  simpa only [b,slots_succ,Nat.cast_add,Nat.cast_one,freq,show (0:ℝ)^2 = 0 by norm_num,
    add_zero] using (summable_nat_add_iff 1).mpr (hall Θ hΘ q hq)

theorem SparseBound.moments (h : P.SparseBound φ) (hγ : RegularDamping γ)
    (hφ : Weight φ) (hfin : Converges γ φ) : P.Moments φ := by
  obtain ⟨R,a,A,μ,C,k,hR,ha,hA,hμ,hC,hk,hshift,hlong⟩ := h
  have hi := Waits.density_integrable hγ.1 hγ.2.1 hφ.1 hφ.2 hfin
  exact hlong.moments (zero_lt_one.trans_le hR) ha (zero_lt_one.trans_le hA) hμ hC
    (Waits.tail_tendsto_zero hi) (Sparse.long_ge_log_sq hγ.2.1 hφ.2 hR ha hA)
    (Waits.weight_le_long hγ.2.1 hφ.1 hφ.2 (Waits.tail_antitone hγ.2.1 hφ.2 hi)
      (Waits.tail_pos hγ.2.1 hφ.2 hi) ha hA hk hshift hR)

/-- Pointwise control at time zero suffices to pass from an envelope to
the actual data after the two different amplitude rescalings. -/
theorem Moments.allWeights {x v : ℝ → ℕ → ℝ} (h : P.Moments φ)
    (hp : ∀ n, x 0 n ^ 2 + v 0 n ^ 2 ≤ P.B n ^ 2) :
    AllWeights φ (unweight (Rescale.X β x) 0) (slots (Rescale.V β v) 0) := by
  apply allWeights_of_positive
  intro Θ q hΘ hq
  have hb := P.hβ.1
  let M := β⁻¹ + (β ^ 2)⁻¹
  have hM : 0 ≤ M := by unfold M; positivity
  refine Summable.of_nonneg_of_le ?_ ?_ ((h Θ q hΘ hq).mul_left M)
  · intro n
    unfold freq
    positivity
  · intro n
    have hf : 1 ≤ freq n := le_add_of_nonneg_left (Nat.cast_nonneg _)
    have hf' := zero_lt_one.trans_le hf
    simp only [Rescale.X,Rescale.V,zero_div,div_div]
    rw [mul_left_comm M]
    exact mul_le_mul_of_nonneg_left
      ((Sparse.scaled_initial_pair_le hb hf _ _).trans
        (mul_le_mul_of_nonneg_left (hp n) hM)) (by positivity)

end Damping.Terminal.Approximation
