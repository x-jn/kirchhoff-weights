module

public import Weights.ClusterFlux
public import Damping.ArcsProfile

@[expose] public section

/-!
# Uniform stiffness control from initial spectral moments

The weight may vanish on the active packets. A scalar differential
inequality bounds the weighted energy until the end of the prescribed
time window. The assumptions concern the spectral parameters and the
initial state.
-/

noncomputable section

namespace Kirchhoff.Weights.Cluster

open Set MeasureTheory Finset
open Damping.Arcs (quadratic_growth_bound Control boost ceiling_ge ceiling_upper)

variable {ι : Type*} [Fintype ι] {Ω : ι → Type*}
  [∀ j, TopologicalSpace (Ω j)] [∀ j, CompactSpace (Ω j)]
  [∀ j, MeasurableSpace (Ω j)] [∀ j, OpensMeasurableSpace (Ω j)]
  (ν : ∀ j, Measure (Ω j)) [∀ j, IsProbabilityMeasure (ν j)]

def load (β : ℝ) (W : ι → ℝ) (z : Curves Ω) :=
  ∑ j, W j * (coefficient ν β z * position2 ν z j + velocity2 ν z j)

def loadRate (p : Curves Ω) (W : ι → ℝ) (z : Curves Ω) :=
  ∑ j, W j * (flux ν p z * position2 ν z j - 2*damping2 ν p z j)

/-- Frequency and coercivity bounds for one generation. -/
structure Profile (β H T : ℝ) (W : ι → ℝ) (p : Curves Ω) : Prop where
  one : 1 ≤ H
  time : 0 ≤ T
  beta : 0 < β
  upper : β ≤ H
  lower : 1 ≤ H*β
  weight : ∀ j, 0 ≤ W j
  freq : ∀ j, ∀ᵐ q ∂ν j, |(p j q).1| ≤ H + W j
  damp : dissipative ν p

variable {ν} {β H T t : ℝ} {p : Curves Ω} {Z : ℝ → Curves Ω}
  {W : ι → ℝ} {z : Curves Ω}

theorem OnArc.load_deriv (h : OnArc ν β p Z (Icc 0 T)) (W : ι → ℝ) (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt (fun u => load ν β W (Z u)) (loadRate ν p W (Z t)) (Icc 0 T) t := by
  unfold load loadRate
  refine HasDerivWithinAt.fun_sum (A := fun j u => W j * (coefficient ν β (Z u) *
    position2 ν (Z u) j + velocity2 ν (Z u) j)) ?_
  exact fun j _ => (h.packet_energy_deriv ht j).const_mul (W j)

namespace Profile

omit [Fintype ι] [∀ j, CompactSpace (Ω j)] [∀ j, OpensMeasurableSpace (Ω j)]
  [∀ j, IsProbabilityMeasure (ν j)] in
theorem pos (b : Profile ν β H T W p) : 0 < H := zero_lt_one.trans_le b.one

theorem base (b : Profile ν β H T W p) (z : Curves Ω) :
    β ≤ coefficient ν β z ∧ 1 ≤ H * coefficient ν β z := by
  have hg : β ≤ coefficient ν β z := le_add_of_nonneg_right (strain_nonneg ν 0 z)
  exact ⟨hg,b.lower.trans (mul_le_mul_of_nonneg_left hg b.pos.le)⟩

theorem load_nonneg (b : Profile ν β H T W p) (z : Curves Ω) : 0 ≤ load ν β W z :=
  sum_nonneg fun j _ => mul_nonneg (b.weight j)
    (add_nonneg (mul_nonneg (b.beta.le.trans (b.base z).1) (position2_nonneg ν z j))
      (velocity2_nonneg ν z j))

theorem total (b : Profile ν β H T W p) (he : energy ν β 0 z ≤ H) :
    strain ν 0 z + kinetic ν 0 z ≤ H*H := by
  have h₀ := b.pos.le
  refine le_trans ?_ (mul_le_mul_of_nonneg_left he h₀)
  rw [energy_zero]
  linarith [mul_le_mul_of_nonneg_right b.lower (strain_nonneg ν 0 z),
    mul_le_mul_of_nonneg_right b.one (kinetic_nonneg ν 0 z),
    mul_nonneg h₀ (sq_nonneg (strain ν 0 z))]

theorem coeff_le (b : Profile ν β H T W p) (he : energy ν β 0 z ≤ H) :
    coefficient ν β z ≤ Damping.Arcs.ceiling H :=
  (add_le_add b.upper ((le_add_of_nonneg_right (kinetic_nonneg ν 0 z)).trans
    (b.total he))).trans (ceiling_upper b.one)

theorem weighted (b : Profile ν β H T W p) (z : Curves Ω) :
    (∑ j, W j * (position2 ν z j + velocity2 ν z j)) ≤ H * load ν β W z := by
  unfold load
  rw [Finset.mul_sum]
  refine sum_le_sum ?_
  intro j _
  rw [mul_left_comm H (W j)]
  refine mul_le_mul_of_nonneg_left ?_ (b.weight j)
  linarith [mul_le_mul_of_nonneg_right (b.base z).2 (position2_nonneg ν z j),
    mul_le_mul_of_nonneg_right b.one (velocity2_nonneg ν z j)]

theorem shifted (b : Profile ν β H T W p) (he : energy ν β 0 z ≤ H) :
    (∑ j, (H + W j) * (position2 ν z j + velocity2 ν z j)) ≤ H * (H*H + load ν β W z) := by
  simp_rw [add_mul H]
  rw [sum_add_distrib, ← Finset.mul_sum, sum_add_distrib, sum_position2, sum_velocity2,
    mul_add H (H*H)]
  exact add_le_add (mul_le_mul_of_nonneg_left (b.total he) b.pos.le) (b.weighted z)

theorem flux_bound (b : Profile ν β H T W p) (he : energy ν β 0 z ≤ H) :
    |flux ν p z| ≤ H * (H*H + load ν β W z) :=
  (abs_sum_le_sum_abs ..).trans ((sum_le_sum fun j _ => fluxAt_bound ν p z j
    (b.freq j)).trans (b.shifted he))

theorem rate_bound (b : Profile ν β H T W p) (z : Curves Ω) :
    loadRate ν p W z ≤ |flux ν p z| * (H * load ν β W z) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (b.weighted z) (abs_nonneg _))
  unfold loadRate
  rw [Finset.mul_sum]
  refine sum_le_sum ?_
  intro j _
  rw [mul_left_comm |flux ν p z|]
  refine mul_le_mul_of_nonneg_left ?_ (b.weight j)
  refine (sub_le_self _ (mul_nonneg zero_le_two (damping2_nonneg ν b.damp z j))).trans ?_
  exact mul_le_mul (le_abs_self _) (le_add_of_nonneg_right (velocity2_nonneg ν z j))
    (position2_nonneg ν z j) (abs_nonneg _)

theorem rate_quadratic (b : Profile ν β H T W p) (he : energy ν β 0 z ≤ H) :
    loadRate ν p W z ≤ H^2 * (H*H+1) * (1+load ν β W z) * load ν β W z := by
  have hw := b.load_nonneg z
  have hH := b.pos.le
  have hl : H*H + load ν β W z ≤ (H*H+1)*(1+load ν β W z) := by
    linarith [mul_nonneg (mul_self_nonneg H) hw]
  exact (b.rate_bound z).trans ((mul_le_mul_of_nonneg_right
    ((b.flux_bound he).trans (mul_le_mul_of_nonneg_left hl hH))
    (mul_nonneg hH hw)).trans_eq (by ring))

theorem load_bound (b : Profile ν β H T W p) (h : OnArc ν β p Z (Icc 0 T))
    (he : energy ν β 0 (Z 0) ≤ H) (hw : boost H T * load ν β W (Z 0) ≤ 1)
    (ht : t ∈ Icc 0 T) : load ν β W (Z t) ≤ boost H T * load ν β W (Z 0) := by
  have hH := b.pos.le
  have hf := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2
    (show 0 ≤ H^2 * (H*H+1) by positivity))
  have hh := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hf zero_le_two)
    (b.load_nonneg (Z 0))
  refine le_trans ?_ hh
  exact quadratic_growth_bound (P := fun s => load ν β W (Z s))
    (Q := fun s => loadRate ν p W (Z s))
    (fun _ hs => h.load_deriv W hs) (fun _ _ => b.load_nonneg _)
    (fun _ hs => b.rate_quadratic ((h.energy_le b.damp hs).trans he)) ht (hh.trans hw)

theorem control (b : Profile ν β H T W p) (h : OnArc ν β p Z (Icc 0 T))
    (he : energy ν β 0 (Z 0) ≤ H) (hw : boost H T * load ν β W (Z 0) ≤ 1) :
    Control (Damping.Arcs.ceiling H) T (fun s => coefficient ν β (Z s)) := by
  have hC := ceiling_ge b.pos.le
  refine ⟨b.one.trans hC,b.time,fun _ hs => b.coeff_le ((h.energy_le b.damp hs).trans he),?_,?_⟩
  · intro s _
    exact (b.base (Z s)).2.trans
      (mul_le_mul_of_nonneg_right hC (b.beta.le.trans (b.base (Z s)).1))
  intro s hs
  refine ⟨_,h.coefficient_deriv hs,?_⟩
  exact (b.flux_bound ((h.energy_le b.damp hs).trans he)).trans
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl ((b.load_bound h he hw hs).trans hw))
      b.pos.le)

end Profile

end Kirchhoff.Weights.Cluster
