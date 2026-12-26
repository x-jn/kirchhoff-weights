module

public import Unified.ZeroCriterion
public import Damping.TerminalMass
public import Damping.SineDissipation

@[expose] public section

/-!
# The spectral and physical strong trace tests

The counting-measure velocity retains the atom at zero. Its limit there
must be zero. The displacement of the dummy component drops out of the
energy seminorm, so it imposes no restriction on a proposed limit.
-/

noncomputable section
namespace Kirchhoff.Threshold.StringEndpoint

open Weights Set Filter
open Damping.String (Solves positiveModes wave unweight slots freq_mul_unweight
  AllWeights PhysicalSingularity)
open Damping.Terminal (mass StrongLimit)
open scoped Topology

variable {φ γ : ℝ → ℝ} {t T : ℝ} {p q U V : ℕ → ℝ} {u v : ℝ → ℕ → ℝ}

def asX (U : ℕ → ℝ) (n : ℕ) := freq n * U (n+1)
def asV (V : ℕ → ℝ) (n : ℕ) := V (n+1)

theorem shifted_mass (U V : ℕ → ℝ) (n : ℕ) :
    mass U V (n+1) = asX U n ^ 2 + asV V n ^ 2 := by
  simp only [mass,asX,asV,Nat.cast_succ,freq]

theorem shifted_gap (hs : Solves γ (Ico 0 T) p q u v)
    (ha : RapidOn T (positiveModes u)) (hb : RapidOn T (positiveModes v))
    (ht : t ∈ Ico 0 T) (U V : ℕ → ℝ) (n : ℕ) :
    mass (u t - U) (v t - V) (n+1) = energyDiff (wave u) t (asX U) (asV V) n := by
  obtain ⟨hx,hv⟩ := hs.coefficients ha hb ht n
  rw [shifted_mass,energyDiff,hx,hv]
  simp only [asX,asV,Pi.sub_apply,mul_sub]

theorem strongLimit_iff (hs : Solves γ (Ico 0 T) p q u v)
    (ha : RapidOn T (positiveModes u)) (hb : RapidOn T (positiveModes v)) :
    StrongLimit T u v U V ↔ V 0 = 0 ∧
      Summable (fun n => asX U n ^ 2 + asV V n ^ 2) ∧
      Tendsto (fun t => ∑' n, energyDiff (wave u) t (asX U) (asV V) n) (𝓝[<] T) (𝓝 0) := by
  have he (t : ℝ) (ht : t ∈ Ico 0 T) (hm : Summable (mass (u t - U) (v t - V))) :
      ∑' n, mass (u t - U) (v t - V) n =
        V 0 ^ 2 + ∑' n, energyDiff (wave u) t (asX U) (asV V) n := by
    rw [hm.tsum_eq_zero_add]
    exact congrArg₂ (· + ·) (by simp [mass,(hs.zero_slot ht).2])
      (tsum_congr (shifted_gap hs ha hb ht U V))
  constructor
  · rintro ⟨hi,hm,hl⟩
    have hv : V 0 ^ 2 ≤ 0 := by
      apply ge_of_tendsto hl
      filter_upwards [Ico_mem_nhdsLT hs.2.2.start.2,hm] with t ht h
      rw [he t ht h]
      exact le_add_of_nonneg_right (tsum_nonneg fun _ => add_nonneg (sq_nonneg _) (sq_nonneg _))
    have hz : V 0 = 0 := by nlinarith
    refine ⟨hz,((summable_nat_add_iff 1).mpr hi).congr (shifted_mass U V),hl.congr' ?_⟩
    filter_upwards [Ico_mem_nhdsLT hs.2.2.start.2,hm] with t ht h
    rw [he t ht h,hz,zero_pow (by decide : 2 ≠ 0),zero_add]
  · rintro ⟨hz,hi,hl⟩
    have hm (t : ℝ) (ht : t ∈ Ico 0 T) : Summable (mass (u t - U) (v t - V)) := by
      apply (summable_nat_add_iff 1).mp
      exact (summable_energyDiff (hs.all_domains ha hb ht (1/2)).1
        (hs.all_domains ha hb ht 0).2 hi).congr fun n => (shifted_gap hs ha hb ht U V n).symm
    refine ⟨(summable_nat_add_iff 1).mp (hi.congr fun n => (shifted_mass U V n).symm),
      ?_,hl.congr' ?_⟩
    · filter_upwards [Ico_mem_nhdsLT hs.2.2.start.2] with t ht using hm t ht
    filter_upwards [Ico_mem_nhdsLT hs.2.2.start.2] with t ht
    rw [he t ht (hm t ht),hz,zero_pow (by decide : 2 ≠ 0),zero_add]

theorem noTrace_iff_noStrongLimit (hs : Solves γ (Ico 0 T) p q u v)
    (ha : RapidOn T (positiveModes u)) (hb : RapidOn T (positiveModes v)) :
    NoStrongTrace (wave u) T ↔ ∀ U V, ¬ StrongLimit T u v U V := by
  constructor
  · intro hn U V h
    obtain ⟨_,hi,hl⟩ := (strongLimit_iff hs ha hb).mp h
    exact (hn _ _ hi).2 hl
  · intro hn a b hab
    refine ⟨fun _ ht => summable_energyDiff (hs.all_domains ha hb ht (1/2)).1
      (hs.all_domains ha hb ht 0).2 hab,?_⟩
    intro hl
    let U := unweight (fun _ => a) 0
    let V := slots (fun _ => b) 0
    have hx : asX U = a := funext (freq_mul_unweight (fun _ => a) 0)
    have hv : asV V = b := rfl
    apply hn U V
    rw [strongLimit_iff hs ha hb,hx,hv]
    exact ⟨rfl,hab,hl⟩

theorem singularity_iff_noStrongLimit (hγ : Damping.RegularDamping γ) (hw : IsWeight φ)
    (hd : AllWeights φ p q) (hs : Solves γ (Ico 0 T) p q u v) :
    (∃ c > 0, PhysicalSingularity γ φ T c (wave u)) ↔ ∀ U V, ¬ StrongLimit T u v U V := by
  obtain ⟨ha,hb⟩ := weighted_rapid hγ hw hd hs
  exact (singularity_iff_noTrace hγ hw hd hs).trans (noTrace_iff_noStrongLimit hs ha hb)

theorem breakdown_iff_noStrongLimit (hw : IsWeight φ) :
    Breakdown φ ↔ ∃ (p q : ℕ → ℝ) (T : ℝ) (u v : ℝ → ℕ → ℝ),
      AllWeights φ p q ∧ Solves (fun _ => 0) (Ico 0 T) p q u v ∧
      ∀ U V, ¬ StrongLimit T u v U V := by
  rw [breakdown_iff_spectral hw]
  constructor
  · rintro ⟨p,q,T,u,v,hd,hs,hn⟩
    obtain ⟨ha,hb⟩ := weighted_rapid zero_regular hw hd hs
    exact ⟨p,q,T,u,v,hd,hs,(noTrace_iff_noStrongLimit hs ha hb).mp hn⟩
  · rintro ⟨p,q,T,u,v,hd,hs,hn⟩
    obtain ⟨ha,hb⟩ := weighted_rapid zero_regular hw hd hs
    exact ⟨p,q,T,u,v,hd,hs,(noTrace_iff_noStrongLimit hs ha hb).mpr hn⟩

end Kirchhoff.Threshold.StringEndpoint

