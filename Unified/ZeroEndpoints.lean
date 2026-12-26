module

public import Damping.SineRetained
public import Weights.GlobalLimitEndpoint
public import Weights.GlobalLimitDefect

@[expose] public section

/-!
# Mode limits with damping

The accumulated dissipation changes the limiting nonlinear energy.
It does not affect the argument giving a limit for each fixed mode.
No spectral uniformity of the Lipschitz constants is needed.
-/

noncomputable section
namespace Kirchhoff.Threshold.StringEndpoint

open Weights Set Filter MeasureTheory
open Damping.String (Solves positiveModes wave power power_nonneg force)
open scoped Topology

variable {γ : ℝ → ℝ} {T t G : ℝ} {p q : ℕ → ℝ} {u v : ℝ → ℕ → ℝ}

def position (u : ℝ → ℕ → ℝ) (t : ℝ) (n : ℕ) := freq n * positiveModes u t n

theorem finite (ha : RapidOn T (positiveModes u)) (hb : RapidOn T (positiveModes v))
    (ht : t ∈ Ico 0 T) : Defect.Finite (position u t) (positiveModes v t) :=
  ⟨ha.mul_freq.square.summable ht,hb.square.summable ht⟩

theorem total_eq (hs : Solves γ (Ico 0 T) p q u v)
    (ha : RapidOn T (positiveModes u)) (hb : RapidOn T (positiveModes v))
    (ht : t ∈ Ico 0 T) :
    Defect.total (position u t) (positiveModes v t) = doubledEnergy (wave u) t := by
  rw [hs.energy_eq_modal ha hb ht,modalEnergy,one_mul]
  rfl

theorem total_bound (hs : Solves γ (Ico 0 T) p q u v)
    (ha : RapidOn T (positiveModes u)) (hb : RapidOn T (positiveModes v))
    (hG : 0 ≤ G) (hg : ∀ n, |γ (freq n)| ≤ G * freq n)
    (hγ : ∀ n, 0 ≤ γ (freq n)) (ht : t ∈ Ico 0 T) :
    Defect.total (position u t) (positiveModes v t) ≤ doubledEnergy (wave u) 0 := by
  have h : 0 ≤ ∫ s in (0 : ℝ)..t, power γ (wave u) s :=
    intervalIntegral.integral_nonneg ht.1 (fun s _ => power_nonneg hγ (wave u) s)
  rw [total_eq hs ha hb ht,← (hs.energy_balance ha hb hG hg ht).2]
  exact le_add_of_nonneg_right (by positivity)

theorem uniform (ha : RapidOn T (positiveModes u)) (hb : RapidOn T (positiveModes v))
    (ht : t ∈ Ico 0 T)
    (h : Defect.total (position u t) (positiveModes v t) ≤ doubledEnergy (wave u) 0)
    (n : ℕ) :
    |position u t n| ≤ 1 + doubledEnergy (wave u) 0 ∧
    |positiveModes v t n| ≤ 1 + doubledEnergy (wave u) 0 ∧
    |1 + modalStrain (position u) t| ≤ 1 + doubledEnergy (wave u) 0 := by
  have hi := ((finite ha hb ht).bound {n}).trans h
  simp only [Defect.cut,Defect.core,Defect.mass,Finset.sum_singleton] at hi
  refine ⟨?_,?_,?_⟩
  · nlinarith only [hi,sq_nonneg (positiveModes v t n),sq_nonneg (position u t n ^ 2),
      sq_abs (position u t n),sq_nonneg (|position u t n| - 1/2)]
  · nlinarith only [hi,sq_nonneg (position u t n),sq_nonneg (position u t n ^ 2),
      sq_abs (positiveModes v t n),sq_nonneg (|positiveModes v t n| - 1/2)]
  · have hx : 0 ≤ modalStrain (position u) t := tsum_nonneg fun _ => sq_nonneg _
    have hv : 0 ≤ ∑' i, positiveModes v t i ^ 2 := tsum_nonneg fun _ => sq_nonneg _
    rw [abs_of_nonneg (add_nonneg zero_le_one hx)]
    change (∑' i, positiveModes v t i ^ 2) + modalStrain (position u) t +
      (modalStrain (position u) t)^2/2 ≤ _ at h
    linarith only [h,hv,sq_nonneg (modalStrain (position u) t)]

theorem limits (hs : Solves γ (Ico 0 T) p q u v)
    (ha : RapidOn T (positiveModes u)) (hb : RapidOn T (positiveModes v))
    (hG : 0 ≤ G) (hg : ∀ n, |γ (freq n)| ≤ G * freq n)
    (hγ : ∀ n, 0 ≤ γ (freq n)) :
    ∃ a b : ℕ → ℝ, (∀ n, Tendsto (fun t => position u t n) (𝓝[<] T) (𝓝 (a n))) ∧
      ∀ n, Tendsto (fun t => positiveModes v t n) (𝓝[<] T) (𝓝 (b n)) := by
  let C := 1 + doubledEnergy (wave u) 0
  have hT : 0 < T := hs.2.2.start.2
  have H (t : ℝ) (ht : t ∈ Ico 0 T) := uniform ha hb ht (total_bound hs ha hb hG hg hγ ht)
  have h₀ : 0 ≤ C := (abs_nonneg _).trans (H 0 hs.2.2.start 0).1
  obtain ⟨du,dv⟩ := hs.eqns ha
  have hx (n : ℕ) : ∃ y, Tendsto (fun t => position u t n) (𝓝[<] T) (𝓝 y) := by
    refine ClassicalModes.endpoint_of_bound hT (M := freq n * C)
      (d := fun t => freq n * positiveModes v t n)
      (fun _ ht => (du _ ht n).const_mul _) ?_
    intro r hr
    rw [abs_mul,abs_of_pos (freq_pos n)]
    exact mul_le_mul_of_nonneg_left (H r hr n).2.1 (freq_pos n).le
  have hv (n : ℕ) : ∃ y, Tendsto (fun t => positiveModes v t n) (𝓝[<] T) (𝓝 y) := by
    refine ClassicalModes.endpoint_of_bound hT (M := freq n * C * C + |2*γ (freq n)| * C)
      (d := fun t => force γ (positiveModes u) (positiveModes v) t n)
      (fun _ ht => dv _ ht n) ?_
    intro r hr
    have h := H r hr n
    have hn := (freq_pos n).le
    rw [force]
    apply (abs_sub _ _).trans
    rw [abs_mul,abs_neg,abs_mul,abs_of_nonneg hn,abs_mul (2*γ (freq n))]
    exact add_le_add (mul_le_mul (mul_le_mul_of_nonneg_left h.2.2 hn)
      h.1 (abs_nonneg _) (mul_nonneg hn h₀)) (mul_le_mul_of_nonneg_left h.2.1 (abs_nonneg _))
  choose a ha' using hx
  choose b hb' using hv
  exact ⟨a,b,ha',hb'⟩

end Kirchhoff.Threshold.StringEndpoint

