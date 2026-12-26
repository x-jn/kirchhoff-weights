module

public import Weights.GlobalLimitSmooth

@[expose] public section

/-!
# Spectral consequences of a classical solution

For every classical string, projection of the equation gives the modal
ODE without using higher power domains. The compact-interval comparison
propagates the full family of weighted series, with no restriction on
the ratio of the weights at neighboring frequencies. This recovers the
power-domain and conservation clauses in the definition of breakdown.
-/

noncomputable section
namespace Kirchhoff.Weights

open Set Filter Real MeasureTheory
open scoped Topology

variable {φ f g : ℝ → ℝ} {u : ℝ → ℝ → ℝ} {T t : ℝ}

namespace ClassicalModes
open Kirchhoff.Comparison

theorem derivatives (hu : SmoothSolution u T f g) (ht : t ∈ Ico 0 T) (n : ℕ) :
    HasDerivWithinAt (fun s => coeff (u s) n) (coeff (velocity u t) n) (Ici 0) t ∧
    HasDerivWithinAt (fun s => coeff (velocity u s) n)
      (-stiffness T u t * freq n ^ 2 * coeff (u t) n) (Ici 0) t := by
  have hc : ContinuousOn (fun z : ℝ × ℝ => sine n z.2) (Strip.rect T) :=
    ((continuous_sine n).comp continuous_snd).continuousOn
  have hx := hu.smooth.continuousOn.fun_mul hc
  have hv := hu.continuousOn_velocity.fun_mul hc
  have ha := hu.continuousOn_acceleration.fun_mul hc
  constructor
  · refine hasDerivWithinAt_spaceIntegral (u := fun s x => u s x * sine n x)
      (v := fun s x => velocity u s x * sine n x) hx hv ?_ ht
    intro s hs x h
    exact (hu.time s hs x (Ioo_subset_Icc_self h)).1.mul_const _
  have hd : HasDerivWithinAt (fun s => coeff (velocity u s) n)
      (coeff (acceleration u t) n) (Ici 0) t := by
    refine hasDerivWithinAt_spaceIntegral (u := fun s x => velocity u s x * sine n x)
      (v := fun s x => acceleration u s x * sine n x) hv ha ?_ ht
    intro s hs x h
    exact (hu.time s hs x (Ioo_subset_Icc_self h)).2.mul_const _
  apply hd.congr_deriv
  rw [mul_assoc, ← coeff_laplacian (hu.spatial_C2 ht) (hu.boundary t ht).1 (hu.boundary t ht).2 n,
    stiffness_eq hu ht]
  unfold coeff
  rw [← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro x h
  linarith only [congrArg (fun z => z * sine n x) (hu.equation t ht x h)]

/-- A comparison constant depending on the time slice but common to all
frequencies. No bound as t tends to T is claimed. -/
theorem compact_bound (hu : SmoothSolution u T f g) (ht : t ∈ Ico 0 T) :
    ∃ L : ℝ, 0 < L ∧ ∀ r ∈ Icc 0 t, ∀ n,
      coeff (u r) n ^ 2 + coeff (velocity u r) n ^ 2 ≤
        L * (freq n ^ 2 * (coeff f n ^ 2 + coeff g n ^ 2)) := by
  let c := stiffness T u
  let d := stiffness' T u
  have hc (s : ℝ) : 1 ≤ c s := stiffness_ge_one T u s
  have hd : ContinuousOn d (Icc 0 t) :=
    (continuousOn_const.fun_mul (continuousOn_pair (continuousOn_dx hu.smooth)
      (continuousOn_dx (Strip.smooth_velocity hu.smooth)))).mono (Icc_subset_Ico_right ht.2)
  obtain ⟨K,hK⟩ := isCompact_Icc.exists_bound_of_continuousOn hd
  have h0 := zero_lt_one.trans_le (hc 0)
  have hK0 := (norm_nonneg _).trans (hK 0 ⟨le_rfl,ht.1⟩)
  refine ⟨c 0 * exp (K*t),mul_pos h0 (exp_pos _),?_⟩
  intro r hr n
  let X (s : ℝ) := freq n * coeff (u s) n
  let V (s : ℝ) := coeff (velocity u s) n
  let E (s : ℝ) := V s ^ 2 + c s * X s ^ 2
  have strong (s : ℝ) : V s ^ 2 + X s ^ 2 ≤ E s :=
    add_le_add le_rfl (le_mul_of_one_le_left (sq_nonneg _) (hc s))
  have pos (s : ℝ) : 0 ≤ E s := (add_nonneg (sq_nonneg _) (sq_nonneg _)).trans (strong s)
  have der (s : ℝ) (hs : s ∈ Ico 0 T) :
      HasDerivWithinAt E (d s * X s ^ 2) (Ici 0) s := by
    obtain ⟨dx,dv⟩ := derivatives hu hs n
    apply ((dv.fun_pow 2).fun_add ((stiffness_hasDeriv hu hs).fun_mul
      ((dx.const_mul (freq n)).fun_pow 2))).congr_deriv
    unfold X d
    push_cast
    ring
  have hE : ContinuousOn E (Icc 0 t) :=
    fun s hs => (der s (Icc_subset_Ico_right ht.2 hs)).continuousWithinAt.mono Icc_subset_Ici_self
  have hbound (s : ℝ) (hs : s ∈ Ico 0 t) :
      ‖d s * X s ^ 2‖ ≤ K * ‖E s‖ + 0 := by
    rw [norm_mul,norm_of_nonneg (sq_nonneg _),norm_of_nonneg (pos _),add_zero]
    exact mul_le_mul (hK s (Ico_subset_Icc_self hs))
      ((le_add_of_nonneg_left (sq_nonneg _)).trans (strong s)) (sq_nonneg _) hK0
  have hcomp := norm_le_gronwallBound_of_norm_deriv_right_le hE
    (f' := fun s => d s * X s ^ 2)
    (fun s hs => (der s (Ico_subset_Ico_right ht.2.le hs)).mono (Ici_subset_Ici.mpr hs.1))
    (le_refl ‖E 0‖) hbound r hr
  rw [sub_zero] at hcomp
  have hcomp' := hcomp.trans (gronwallBound_mono (norm_nonneg _) le_rfl hK0 hr.2)
  rw [gronwallBound_ε0,norm_of_nonneg (pos r),norm_of_nonneg (pos 0)] at hcomp'
  have hn : 1 ≤ freq n ^ 2 := one_le_pow₀ (by simp [freq])
  have hu₀ : coeff (u 0) n = coeff f n :=
    setIntegral_congr_fun measurableSet_Ioo fun x hx =>
      congrArg (· * sine n x) (hu.initial x (Ioo_subset_Icc_self hx)).1
  have hv₀ : coeff (velocity u 0) n = coeff g n :=
    setIntegral_congr_fun measurableSet_Ioo fun x hx =>
      congrArg (· * sine n x) (hu.initial x (Ioo_subset_Icc_self hx)).2
  calc
    _ ≤ V r ^ 2 + X r ^ 2 := by
      rw [add_comm]
      unfold V X
      rw [mul_pow]
      exact add_le_add le_rfl (le_mul_of_one_le_left (sq_nonneg _) hn)
    _ ≤ E 0 * exp (K*t) := (strong r).trans hcomp'
    _ ≤ _ := by
      rw [mul_right_comm (c 0)]
      refine mul_le_mul_of_nonneg_right ?_ (exp_pos _).le
      unfold E V X
      rw [hu₀,hv₀,mul_pow,mul_add,mul_add,add_comm]
      exact add_le_add le_rfl (le_mul_of_one_le_left (sq_nonneg _) hn |>.trans
        (le_mul_of_one_le_left (by positivity) (hc 0)))

theorem bound (hu : SmoothSolution u T f g) (ht : t ∈ Ico 0 T) :
    ∃ L : ℝ, 0 < L ∧ ∀ n,
      coeff (u t) n ^ 2 + coeff (velocity u t) n ^ 2 ≤
        L * (freq n ^ 2 * (coeff f n ^ 2 + coeff g n ^ 2)) := by
  obtain ⟨L,hL,hl⟩ := compact_bound hu ht
  exact ⟨L,hL,hl t ⟨ht.1,le_rfl⟩⟩

end ClassicalModes

/-- The same all-weights condition holds at each pre-terminal time. -/
theorem AllData.propagate (hd : AllData φ f g) (hu : SmoothSolution u T f g)
    (ht : t ∈ Ico 0 T) : AllData φ (u t) (velocity u t) := by
  obtain ⟨L,hL,hl⟩ := ClassicalModes.bound hu ht
  intro Θ q hΘ hq
  refine Summable.of_nonneg_of_le (fun n => by have := freq_pos n; positivity)
    (fun n => ?_) ((hd Θ (q+2) hΘ (by positivity)).mul_left L)
  have hn := freq_pos n
  refine (mul_le_mul_of_nonneg_left (hl n) (by positivity)).trans_eq ?_
  rw [Real.rpow_add hn,Real.rpow_two]
  ring

theorem AllData.domains (hd : AllData φ f g) (hw : IsWeight φ)
    (hf : MemLp f 2 stringMeasure) (hg : MemLp g 2 stringMeasure)
    (q : ℝ) (hq : 0 ≤ q) : InDomain q f ∧ InDomain q g := by
  have hs : Summable (fun n => mode q f n ^ 2 + mode q g n ^ 2) := by
    refine Summable.of_nonneg_of_le (fun _ => by positivity)
      (fun n => ?_) (hd 1 (4*q+1) zero_lt_one (by positivity))
    have hn : 1 ≤ freq n := by simp [freq]
    have hp := freq_pos n
    rw [mode,mode,mul_pow,mul_pow,← mul_add,← Real.rpow_mul_natCast hp.le,
      show 2 * q * ((2:ℕ):ℝ) = 4*q by push_cast; ring,Real.rpow_add hp,Real.rpow_one]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    exact (le_mul_of_one_le_right (by positivity) hn).trans
      (le_mul_of_one_le_left (by positivity) (one_le_exp (mul_nonneg zero_le_one (hw.1 _ hn))))
  exact ⟨⟨hf,Summable.of_nonneg_of_le (fun _ => sq_nonneg _)
    (fun _ => le_add_of_nonneg_right (sq_nonneg _)) hs⟩,
    ⟨hg,Summable.of_nonneg_of_le (fun _ => sq_nonneg _)
    (fun _ => le_add_of_nonneg_left (sq_nonneg _)) hs⟩⟩

/-- The explicit spectral power and energy clauses in Breakdown follow
from the shorter classical statement of the theorem. -/
theorem breakdown_iff (hw : IsWeight φ) :
    Breakdown φ ↔ ∃ (T : ℝ) (f g : ℝ → ℝ) (u : ℝ → ℝ → ℝ),
      0 < T ∧ AllData φ f g ∧ SmoothSolution u T f g ∧ NoStrongTrace u T ∧
      ∀ σ : ℝ, 0 < σ →
        Tendsto (fun t => normSq (1 / 2 + σ) (u t) + normSq σ (velocity u t)) (𝓝[<] T) atTop := by
  constructor
  · rintro ⟨T,f,g,u,hT,hd,hu,_,_,ht,hb⟩
    exact ⟨T,f,g,u,hT,hd,hu,ht,hb⟩
  rintro ⟨T,f,g,u,hT,hd,hu,ht,hb⟩
  refine ⟨T,f,g,u,hT,hd,hu,?_,fun _ h => hu.conserved h,ht,hb⟩
  intro t h
  obtain ⟨hf,hg⟩ := hu.energy_domains t h
  exact (hd.propagate hu h).domains hw hf.1 hg.1

end Kirchhoff.Weights

