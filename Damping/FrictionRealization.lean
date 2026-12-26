module

public import Damping.FrictionVector
public import Damping.SineJets

@[expose] public section

/-!
# Constructing the Dirichlet graph vectors

The scalar data use all natural slots whereas the sine expansion uses
the strictly positive frequencies only. The omitted slot is proved zero
along the complete solution before taking the expansion.
-/

noncomputable section
open Set Damping.String Kirchhoff.Dirichlet

namespace Damping.Friction

variable {ε T k : ℝ} {u₀ v₀ : ℕ → ℝ} {u v : ℝ → ℕ → ℝ}

/-- The same majorants are valid up to the rescaled compact endpoint. -/
theorem rapid_time (hk : 0 < k)
    (h : Kirchhoff.RapidOn T (positiveModes u)) :
    Kirchhoff.RapidOn (T/k) (positiveModes (posAt k u)) := by
  intro τ hτ b
  obtain ⟨M,hM,hb⟩ := h (k*τ) (maps_interval hk T hτ) b
  refine ⟨M, hM, ?_⟩
  intro r hr n
  exact hb (k*r) ⟨mul_nonneg hk.le hr.1, mul_le_mul_of_nonneg_left hr.2 hk.le⟩ n

theorem rapid_velocity (hk : 0 < k)
    (h : Kirchhoff.RapidOn T (positiveModes v)) :
    Kirchhoff.RapidOn (T/k) (positiveModes (velAt k v)) :=
  (rapid_time hk h).const_mul k

private theorem expand_slots (h : Kirchhoff.RapidOn T (positiveModes u))
    (hzero : ∀ t ∈ Ico 0 T, u t 0 = 0) (t : ℝ) (ht : t ∈ Ico 0 T) :
    ⇑(sineCoord (expand (positiveModes u) t)) = u t := by
  funext n
  cases n with
  | zero => exact (hzero _ ht).symm
  | succ n => exact expand_coeff h ht n

private theorem expand_half {a : ℝ → ℕ → ℝ} (h : Kirchhoff.RapidOn T a)
    {t : ℝ} (ht : t ∈ Ico 0 T) :
    Power (1/2) (expand a t)
      (expand (fun s n => Kirchhoff.freq n * a s n) t) := by
  intro n
  rw [expand_coeff h.mul_freq ht, expand_coeff h ht,
    show (2:ℝ)*(1/2) = 1 by norm_num, Real.rpow_one]

private theorem expand_full {a : ℝ → ℕ → ℝ} (h : Kirchhoff.RapidOn T a)
    {t : ℝ} (ht : t ∈ Ico 0 T) :
    Power 1 (expand a t)
      (expand (fun s n => Kirchhoff.freq n * (Kirchhoff.freq n * a s n)) t) := by
  intro n
  rw [expand_coeff h.mul_freq.mul_freq ht, expand_coeff h ht, mul_one,
    Real.rpow_two, sq, mul_assoc]

private theorem accel_cont {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {J : Set ℝ} {V D A : ℝ → E}
    (hv : ContinuousOn V J) (hd : ContinuousOn D J) (ha : ContinuousOn A J)
    (ε : ℝ) : ContinuousOn (fun t => -ε⁻¹ • (V t + (1 + ‖D t‖^2) • A t)) J :=
  by
  have hc : ContinuousOn (fun t => 1 + ‖D t‖^2) J :=
    continuousOn_const.add (hd.norm.pow 2)
  have hm : ContinuousOn (fun t => (1 + ‖D t‖^2) • A t) J := hc.smul ha
  exact continuousOn_const.smul (hv.add hm)

private theorem accel_eq (he : 0 < ε) (v d a : StringSpace) :
    ε • (-ε⁻¹ • (v + (1 + ‖d‖^2) • a)) + v + (1 + ‖d‖^2) • a = 0 := by
  rw [smul_smul, mul_neg, mul_inv_cancel₀ he.ne', neg_one_smul, add_assoc, neg_add_cancel]

theorem Physical.realize (he : 0 < ε) (h : Physical ε (Ico 0 T) u₀ v₀ u v)
    (hu : Kirchhoff.RapidOn T (positiveModes u))
    (hv : Kirchhoff.RapidOn T (positiveModes v)) :
    ∃ U V W D B A : ℝ → StringSpace,
      Strong sineCoord ε (Ico 0 T) u₀ v₀ U V W D B A ∧
      (∀ t ∈ Ico 0 T, ⇑(sineCoord (U t)) = u t ∧ ⇑(sineCoord (V t)) = v t) := by
  let U : ℝ → StringSpace := expand (positiveModes u)
  let V : ℝ → StringSpace := expand (positiveModes v)
  let D : ℝ → StringSpace := expand (fun s n => Kirchhoff.freq n * positiveModes u s n)
  let B : ℝ → StringSpace := expand (fun s n => Kirchhoff.freq n * positiveModes v s n)
  let A : ℝ → StringSpace := expand (fun s n => Kirchhoff.freq n * (Kirchhoff.freq n * positiveModes u s n))
  let W : ℝ → StringSpace := fun t => -ε⁻¹ • (V t + (1 + ‖D t‖^2) • A t)
  have hU : ∀ t ∈ Ico 0 T, ⇑(sineCoord (U t)) = u t :=
    expand_slots hu (fun s hs => (h.zero s hs).1)
  have hV : ∀ t ∈ Ico 0 T, ⇑(sineCoord (V t)) = v t :=
    expand_slots hv (fun s hs => (h.zero s hs).2)
  have hcu (n : ℕ) : ContinuousOn (fun s => positiveModes u s n) (Ico 0 T) :=
    fun s hs => ((physical_modes he h (n+1)).2.2 s hs).1.continuousWithinAt
  have hcv (n : ℕ) : ContinuousOn (fun s => positiveModes v s n) (Ico 0 T) := by
    intro s hs
    obtain ⟨_,hd,_⟩ := ((physical_modes he h (n+1)).2.2 s hs).2
    exact hd.continuousWithinAt
  have hcV : ContinuousOn V (Ico 0 T) := expand_cont hv hcv
  have hcD : ContinuousOn D (Ico 0 T) :=
    expand_cont hu.mul_freq (fun n => continuousOn_const.mul (hcu n))
  have hcB : ContinuousOn B (Ico 0 T) :=
    expand_cont hv.mul_freq (fun n => continuousOn_const.mul (hcv n))
  have hcA : ContinuousOn A (Ico 0 T) :=
    expand_cont hu.mul_freq.mul_freq
      (fun n => continuousOn_const.mul (continuousOn_const.mul (hcu n)))
  have hcW : ContinuousOn W (Ico 0 T) := accel_cont hcV hcD hcA ε
  refine ⟨U, V, W, D, B, A, h.toStrong he hU hV ?_ hcV hcW hcB hcA ?_,
    fun t ht => ⟨hU _ ht, hV _ ht⟩⟩
  · exact fun _ ht => diagonal_iff.mpr
      ⟨expand_half hu ht, expand_half hv ht, expand_full hu ht⟩
  · exact fun t _ => accel_eq he (V t) (D t) (A t)

end Damping.Friction
