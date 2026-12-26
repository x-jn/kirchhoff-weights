module

public import Weights.ClusterBalance

@[expose] public section

/-!
# Packet moments and their time derivatives

The first derivative of the stiffness is the sum of the integrated
fluxes. For the energy of a particular packet the mixed terms cancel
before integration, including at points outside the spectral support.
-/

noncomputable section

namespace Kirchhoff.Weights.Cluster

open Set MeasureTheory Finset

variable {ι : Type*} {Ω : ι → Type*}
  [∀ j, TopologicalSpace (Ω j)] [∀ j, CompactSpace (Ω j)]
  [∀ j, MeasurableSpace (Ω j)] [∀ j, OpensMeasurableSpace (Ω j)]
  (ν : ∀ j, Measure (Ω j)) [∀ j, IsProbabilityMeasure (ν j)]

def position2 (z : Curves Ω) (j : ι) := average (ν j) (first (z j) * first (z j))

def velocity2 (z : Curves Ω) (j : ι) := average (ν j) (second (z j) * second (z j))

def damping2 (p z : Curves Ω) (j : ι) :=
  average (ν j) (second (p j) * (second (z j) * second (z j)))

def fluxAt (p z : Curves Ω) (j : ι) :=
  slope ν j (first (z j)) (first (p j) * second (z j))

theorem position2_nonneg (z : Curves Ω) (j : ι) : 0 ≤ position2 ν z j := by
  rw [position2,average_apply]
  exact integral_nonneg fun q => mul_self_nonneg (z j q).1

theorem velocity2_nonneg (z : Curves Ω) (j : ι) : 0 ≤ velocity2 ν z j := by
  rw [velocity2,average_apply]
  exact integral_nonneg fun q => mul_self_nonneg (z j q).2

theorem damping2_nonneg {p : Curves Ω} (hp : dissipative ν p) (z : Curves Ω) (j : ι) :
    0 ≤ damping2 ν p z j := by
  rw [damping2,average_apply]
  exact integral_nonneg_of_ae ((hp j).mono fun q hq => mul_nonneg hq (mul_self_nonneg (z j q).2))

theorem average_domination {S : Type*} [TopologicalSpace S] [CompactSpace S]
    [MeasurableSpace S] [OpensMeasurableSpace S] (μ : Measure S) [IsProbabilityMeasure μ]
    (f g : C(S,ℝ)) (h : ∀ᵐ q ∂μ, |f q| ≤ g q) : |average μ f| ≤ average μ g := by
  rw [← Real.norm_eq_abs, average_apply, average_apply]
  refine (norm_integral_le_integral_norm _).trans
    (integral_mono_ae (integrable_curve μ f).norm (integrable_curve μ g) ?_)
  filter_upwards [h] with q hq
  exact (Real.norm_eq_abs _).trans_le hq

theorem packet_domination (z : Curves Ω) (j : ι) (f : C(Ω j,ℝ)) (A : ℝ)
    (h : ∀ᵐ q ∂ν j, |f q| ≤ A * ((z j q).1^2 + (z j q).2^2)) :
    |average (ν j) f| ≤ A * (position2 ν z j + velocity2 ν z j) := by
  rw [position2,velocity2,← map_add,← smul_eq_mul,← map_smul]
  apply average_domination
  filter_upwards [h] with q hq
  simp only [sq] at hq
  exact hq

theorem fluxAt_bound (p z : Curves Ω) (j : ι) {A : ℝ}
    (h : ∀ᵐ q ∂ν j, |(p j q).1| ≤ A) :
    |fluxAt ν p z j| ≤ A * (position2 ν z j + velocity2 ν z j) := by
  unfold fluxAt slope
  apply packet_domination
  filter_upwards [h] with q hq
  change |(p j q).1 * (z j q).2 * (z j q).1 + (z j q).1 * ((p j q).1 * (z j q).2)| ≤ _
  rw [show (p j q).1 * (z j q).2 * (z j q).1 + (z j q).1 * ((p j q).1 * (z j q).2) =
    (p j q).1 * (2*(z j q).1*(z j q).2) by ring,abs_mul]
  refine mul_le_mul hq (abs_le.mpr ?_) (abs_nonneg _) ((abs_nonneg _).trans hq)
  constructor
  · linarith [sq_nonneg ((z j q).1 + (z j q).2)]
  linarith [sq_nonneg ((z j q).1 - (z j q).2)]

theorem damping2_bound (p z : Curves Ω) (j : ι) {A : ℝ}
    (h : ∀ᵐ q ∂ν j, |(p j q).2| ≤ A) :
    |damping2 ν p z j| ≤ A * (position2 ν z j + velocity2 ν z j) := by
  unfold damping2
  apply packet_domination
  filter_upwards [h] with q hq
  change |(p j q).2 * ((z j q).2 * (z j q).2)| ≤ _
  rw [← sq,abs_mul,abs_of_nonneg (sq_nonneg (z j q).2)]
  exact mul_le_mul hq (le_add_of_nonneg_left (sq_nonneg _)) (sq_nonneg _)
    ((abs_nonneg _).trans hq)

variable [Fintype ι]

def flux (p z : Curves Ω) := ∑ j, fluxAt ν p z j

theorem sum_position2 (z : Curves Ω) : ∑ j, position2 ν z j = strain ν 0 z :=
  (strain_zero ν z).symm

theorem sum_velocity2 (z : Curves Ω) : ∑ j, velocity2 ν z j = kinetic ν 0 z :=
  (kinetic_zero ν z).symm

theorem first_field (β : ℝ) (p z : Curves Ω) (j : ι) :
    first (field ν β p z j) = first (p j) * second (z j) := by
  apply ContinuousMap.ext
  intro q
  change (frozen p _ z j q).1 = _
  rw [frozen_apply]
  rfl

variable {ν} {β t : ℝ} {p : Curves Ω} {Z : ℝ → Curves Ω} {J : Set ℝ}

theorem OnArc.position2_deriv (h : OnArc ν β p Z J) (ht : t ∈ J) (j : ι) :
    HasDerivWithinAt (fun u => position2 ν (Z u) j) (fluxAt ν p (Z t) j) J t := by
  unfold fluxAt
  rw [← first_field ν β]
  exact slope_deriv ν ((first (Ω := Ω j)).hasFDerivAt.comp_hasDerivWithinAt t
    (h.at_label ht j))

theorem OnArc.velocity2_deriv (h : OnArc ν β p Z J) (ht : t ∈ J) (j : ι) :
    HasDerivWithinAt (fun u => velocity2 ν (Z u) j)
      (-coefficient ν β (Z t) * fluxAt ν p (Z t) j - 2*damping2 ν p (Z t) j) J t := by
  have hv := slope_deriv ν ((second (Ω := Ω j)).hasFDerivAt.comp_hasDerivWithinAt t
    (h.at_label ht j))
  have hc := slope_cancel ν β p (Z t) j
  rw [first_field] at hc
  refine hv.congr_deriv ?_
  unfold fluxAt damping2
  simp only [Function.comp_apply]
  linarith

theorem OnArc.coefficient_deriv (h : OnArc ν β p Z J) (ht : t ∈ J) :
    HasDerivWithinAt (fun u => coefficient ν β (Z u)) (flux ν p (Z t)) J t := by
  have hd : HasDerivWithinAt (fun u => ∑ j, position2 ν (Z u) j) (flux ν p (Z t)) J t :=
    HasDerivWithinAt.fun_sum (A := fun j u => position2 ν (Z u) j)
      (fun j _ => h.position2_deriv ht j)
  simp_rw [sum_position2] at hd
  exact hd.const_add β

theorem OnArc.packet_energy_deriv (h : OnArc ν β p Z J) (ht : t ∈ J) (j : ι) :
    HasDerivWithinAt (fun u => coefficient ν β (Z u) * position2 ν (Z u) j +
        velocity2 ν (Z u) j)
      (flux ν p (Z t) * position2 ν (Z t) j - 2*damping2 ν p (Z t) j) J t := by
  exact (((h.coefficient_deriv ht).mul (h.position2_deriv ht j)).add
    (h.velocity2_deriv ht j)).congr_deriv (by ring)

end Kirchhoff.Weights.Cluster
