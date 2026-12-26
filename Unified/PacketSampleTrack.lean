module

public import Unified.PacketSampleAligned

@[expose] public section

/-!
# A single bound for duration, field and central pairs

The comparison holds on the entire fixed window, so either signal
may stop first.
-/

noncomputable section
namespace Damping.Transfer

open Damping.Arcs Set

variable {ι : Type*} {A : Finset ι} {ρ d η : ι → ℝ}
    {c b : ℝ → ℝ} {x v y w : ι → ℝ → ℝ}
    {H T m ε ν τ δ σ D S : ℝ} {i : ι}

def sampleTrack (H T m ν : ℝ) :=
  (activePair H T/ν + activeCoeff H T + activePair H T) * samplePrice H m

theorem sampleTrack_nonneg (hH : 0 ≤ H) (hT : 0 ≤ T) (hm : 0 < m) (hν : 0 ≤ ν) :
    0 ≤ sampleTrack H T m ν := by
  have hp := activePair_nonneg hH hT
  have hc := activeCoeff_nonneg hH hT
  have hs := zero_le_two.trans (samplePrice_two hH hm)
  unfold sampleTrack
  positivity

theorem sample_compare
    (a : Active A H T ρ d c x v) (a' : Active A H T η 0 b y w)
    (h : Aligned A T (samplePrice H m * ε) ρ d η 0 c b x v y w)
    (hi : i ∈ A)
    (hx : Hit T τ δ σ ν (ρ i) (x i) (v i) D)
    (hy : Hit T τ δ σ ν (η i) (y i) (w i) S) :
    |D-S| ≤ sampleTrack H T m ν * ε ∧
    (∀ t ∈ Icc 0 T, |c t - b t| ≤ sampleTrack H T m ν * ε) ∧
    (∀ t ∈ Icc 0 T, ∀ j ∈ A, amp (x j t - y j t) (v j t - w j t) ≤
      sampleTrack H T m ν * ε) := by
  have hp := activePair_nonneg a.control.pos.le a.control.time
  have hc := activeCoeff_nonneg a.control.pos.le a.control.time
  have ht := div_nonneg hp hx.margin.le
  simp only [sampleTrack,mul_assoc]
  exact ⟨(h.stop a a' hi hx hy).1.trans (mul_le_mul_of_nonneg_right
      (by linarith only [hp,hc]) h.nonneg),
    fun t hu => (h.coeff a a' hu).trans (mul_le_mul_of_nonneg_right
      (by linarith only [ht,hp]) h.nonneg),
    fun t hu j hj => (h.pair a a' hj hu).trans (mul_le_mul_of_nonneg_right
      (by linarith only [ht,hc]) h.nonneg)⟩

end Damping.Transfer
