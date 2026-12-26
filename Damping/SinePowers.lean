module

public import Damping.SinePhysical
public import Damping.FrictionLift

@[expose] public section

/-!
# Strong time differentiation in each real Dirichlet power domain

The requested power is applied to a real L² vector. Differentiation
with that power fixed uses the common rapid majorants and the completeness
of the normalized sine system.
-/

noncomputable section
open MeasureTheory Set Filter Kirchhoff Kirchhoff.TimeJet
open scoped Topology ContDiff

namespace Damping.String

variable {a b : ℝ → ℕ → ℝ} {T t : ℝ}

def powered (q : ℝ) (a : ℝ → ℕ → ℝ) (r : ℝ) (n : ℕ) :=
  freq n ^ (2 * q) * a r n

theorem powered_rapid (ha : RapidOn T a) (q : ℝ) : RapidOn T (powered q a) := by
  intro τ hτ k
  obtain ⟨l, hl⟩ := exists_nat_ge ((k : ℝ) + 2 * q)
  obtain ⟨M, hm, he⟩ := ha τ hτ l
  refine ⟨M, hm, fun r hr n => ?_⟩
  have h := Real.rpow_le_rpow_of_exponent_le
    (show 1 ≤ freq n from le_add_of_nonneg_left (Nat.cast_nonneg _)) hl
  rw [Real.rpow_add (freq_pos n), Real.rpow_natCast, Real.rpow_natCast] at h
  rw [powered, abs_mul, abs_of_nonneg (Real.rpow_nonneg (freq_pos n).le _), ← mul_assoc]
  exact (mul_le_mul_of_nonneg_right h (abs_nonneg _)).trans (he r hr n)

theorem powered_derives (hd : Derives T a b) (q : ℝ) :
    Derives T (powered q a) (powered q b) :=
  fun r hr n => (hd r hr n).const_mul _

/-- As a function of time this is A^q applied to the actual real field
with the indicated sine coefficients. -/
def powerPath (a : ℝ → ℕ → ℝ) (r q : ℝ) : Dirichlet.H :=
  Friction.expand (powered q a) r

theorem powerPath_coeff (ha : RapidOn T a) (ht : t ∈ Ico 0 T) (q : ℝ) (n : ℕ) :
    sineBasis.repr (powerPath a t q) n = freq n ^ (2*q) * a t n :=
  Friction.expand_coeff (powered_rapid ha q) ht n

theorem powerPath_zero (ha : RapidOn T a) (ht : t ∈ Ico 0 T) (n : ℕ) :
    sineBasis.repr (powerPath a t 0) n = a t n := by
  rw [powerPath_coeff ha ht, mul_zero, Real.rpow_zero, one_mul]

theorem powerPath_family (ha : RapidOn T a) (ht : t ∈ Ico 0 T) :
    Dirichlet.PowerFamily (sineSeries (a t)) (powerPath a t) := by
  constructor
  · have hl := memLp_sineSeries (ha.summable ht)
    have he : powerPath a t 0 = hl.toLp (sineSeries (a t)) := by
      apply sineBasis.repr.injective
      refine lp.ext (funext fun n => ?_)
      rw [powerPath_zero ha ht, sineBasis_repr_toLp, coeff_sineSeries (ha.summable ht)]
    rw [he]
    exact hl.coeFn_toLp
  · intro s _ n
    rw [powerPath_coeff ha ht, powerPath_zero ha ht]

theorem powerPath_derivative (ha : RapidOn T a) (hb : RapidOn T b) (hd : Derives T a b)
    (hc : ∀ n, ContinuousOn (fun r => b r n) (Ico 0 T))
    (q : ℝ) (ht : t ∈ Ico 0 T) :
    HasDerivWithinAt (fun r => powerPath a r q) (powerPath b t q) (Ici 0) t := by
  have hv : ContinuousOn (fun r => powerPath b r q) (Ico 0 T) :=
    Friction.expand_cont (powered_rapid hb q) fun n => continuousOn_const.mul (hc n)
  have hmem : Ico (0 : ℝ) T ∈ 𝓝[Ici 0] t := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds ht.2)]
      with r hr hrT using ⟨hr, hrT⟩
  refine (Friction.strong_derivative hv ?_ ht).mono_of_mem_nhdsWithin hmem
  intro r hr n
  rw [powerPath_coeff hb hr]
  exact ((powered_derives hd q r hr n).mono Ico_subset_Ici_self).congr
    (fun s hs => powerPath_coeff ha hs q n) (powerPath_coeff ha hr q n)

theorem powerPath_smooth (ha : ∀ k, Jet T k a) (q : ℝ) :
    ContDiffOn ℝ ∞ (fun r => powerPath a r q) (Ico 0 T) := by
  obtain ⟨F, hF, hr, hd⟩ := derivative_tower ha
  have hc (k n : ℕ) : ContinuousOn (fun r => F k r n) (Ico 0 T) :=
    fun _ ht => ((hd k _ ht n).mono Ico_subset_Ici_self).continuousWithinAt
  have H (k : ℕ) (r : ℝ) (ht : r ∈ Ico 0 T) :
      HasDerivWithinAt (fun s => powerPath (F k) s q)
        (powerPath (F (k+1)) r q) (Ico 0 T) r :=
    (powerPath_derivative (hr k) (hr _) (hd k) (hc _) q ht).mono Ico_subset_Ici_self
  rw [← hF, contDiffOn_infty]
  intro m
  suffices ∀ k, ContDiffOn ℝ m (fun r => powerPath (F k) r q) (Ico 0 T) from this 0
  induction m with
  | zero =>
    intro k
    rw [Nat.cast_zero, contDiffOn_zero]
    exact fun r ht => (H k r ht).continuousWithinAt
  | succ m ih =>
    intro k
    rw [Nat.cast_succ, contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Ico 0 T)]
    refine ⟨fun r ht => (H k r ht).differentiableWithinAt, by simp, ?_⟩
    exact (ih (k+1)).congr fun r ht =>
      (H k r ht).derivWithin (uniqueDiffOn_Ico 0 T r ht)

end Damping.String
