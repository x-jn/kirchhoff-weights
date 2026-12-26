module

public import Damping.SinePowers
public import Damping.SineMultiplier

@[expose] public section

/-!
# Strong equations on the real Dirichlet power domains

U, V, W and D represent the displacement, velocity, acceleration and
damping term. Their second argument is the exponent of the Dirichlet
Laplacian. At q = 0 the strong equation lies in L²(0,π). The same
equation after applying A^q holds for every q ≥ 0, including at time zero.
-/

noncomputable section
open MeasureTheory Set Filter Kirchhoff Kirchhoff.TimeJet
open scoped Topology ContDiff

namespace Damping.String

abbrev OperatorPath := ℝ → ℝ → Dirichlet.H

structure StrongWave (γ : ℝ → ℝ) (w : ℝ → ℝ → ℝ) (T : ℝ)
    (U V W D : OperatorPath) : Prop where
  powers : ∀ t ∈ Ico 0 T, Dirichlet.PowerFamily (w t) (U t) ∧
    Dirichlet.PowerFamily (velocity w t) (V t) ∧
    Dirichlet.PowerFamily (acceleration w t) (W t) ∧
    Dirichlet.PowerFamily (dampedVelocity γ (velocity w t)) (D t)
  multiplier : ∀ t ∈ Ico 0 T, ∀ q : ℝ, 0 ≤ q → ∀ n,
    sineBasis.repr (D t q) n = γ (freq n) * sineBasis.repr (V t q) n
  smooth : ∀ q : ℝ, 0 ≤ q →
    ContDiffOn ℝ ∞ (fun r => U r q) (Ico 0 T) ∧ ContDiffOn ℝ ∞ (fun r => V r q) (Ico 0 T) ∧
    ContDiffOn ℝ ∞ (fun r => W r q) (Ico 0 T) ∧ ContDiffOn ℝ ∞ (fun r => D r q) (Ico 0 T)
  time : ∀ t ∈ Ico 0 T, ∀ q : ℝ, 0 ≤ q →
    HasDerivWithinAt (fun r => U r q) (V t q) (Ici 0) t ∧
    HasDerivWithinAt (fun r => V r q) (W t q) (Ici 0) t
  equation : ∀ t ∈ Ico 0 T, ∀ q : ℝ, 0 ≤ q →
    W t q + (2 : ℝ) • D t q + (1 + ‖U t (1/2)‖ ^ 2) • U t (q+1) = 0
  energy : ∀ t ∈ Ico 0 T, doubledEnergy w t = Dirichlet.energy (U t) (V t)

variable {a b u v : ℝ → ℕ → ℝ} {u₀ v₀ : ℕ → ℝ} {γ : ℝ → ℝ} {T t G : ℝ}

theorem powerPath_norm (ha : RapidOn T a) (ht : t ∈ Ico 0 T) (q : ℝ) :
    ‖powerPath a t q‖ ^ 2 = ∑' n, (freq n ^ (2*q) * a t n) ^ 2 := by
  rw [← (Dirichlet.hasSum_repr_sq sineBasis (powerPath a t q)).tsum_eq]
  exact tsum_congr fun n => congrArg (fun z : ℝ => z ^ 2) (powerPath_coeff ha ht q n)

theorem powerPath_half (ha : RapidOn T a) (ht : t ∈ Ico 0 T) :
    ‖powerPath a t (1/2)‖ ^ 2 = modalStrain (fun s n => freq n * a s n) t := by
  rw [powerPath_norm ha ht]
  simp only [show (2 : ℝ)*(1/2) = 1 by norm_num, Real.rpow_one, modalStrain]

def dampingModes (γ : ℝ → ℝ) (b : ℝ → ℕ → ℝ) (r : ℝ) (n : ℕ) := γ (freq n) * b r n

theorem powerPath_equation (ha : RapidOn T a) (hb : RapidOn T b)
    (hG : 0 ≤ G) (hg : ∀ n, |γ (freq n)| ≤ G * freq n)
    (ht : t ∈ Ico 0 T) (q : ℝ) :
    powerPath (force γ a b) t q + (2 : ℝ) • powerPath (dampingModes γ b) t q +
      (1 + ‖powerPath a t (1/2)‖ ^ 2) • powerPath a t (q+1) = 0 := by
  have hd : RapidOn T (dampingModes γ b) := rapid_damping hb hG hg
  have hw : RapidOn T (force γ a b) := (jet_force (k := 0) ha hb hG hg).rapid
  rw [powerPath_half ha ht]
  apply sineBasis.repr.injective
  refine lp.ext (funext fun n => ?_)
  simp only [map_add, map_smul, map_zero, FunLike.coe_add, FunLike.coe_smul,
    FunLike.coe_zero, Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul]
  rw [powerPath_coeff hw ht, powerPath_coeff hd ht, powerPath_coeff ha ht,
    mul_add (2 : ℝ) q 1, mul_one, Real.rpow_add (freq_pos n), Real.rpow_two]
  unfold force dampingModes
  ring

theorem Solves.acceleration_eq (hs : Solves γ (Ico 0 T) u₀ v₀ u v)
    (ha : RapidOn T (positiveModes u)) (hb : RapidOn T (positiveModes v))
    (hG : 0 ≤ G) (hg : ∀ n, |γ (freq n)| ≤ G * freq n)
    (ht : t ∈ Ico 0 T) :
    acceleration (wave u) t = sineSeries (force γ (positiveModes u) (positiveModes v) t) := by
  have hw := (jet_force (k := 0) ha hb hG hg).rapid
  funext x
  apply HasDerivWithinAt.derivWithin _ (uniqueDiffOn_Ici 0 t ht.1)
  refine (derivative_sineSeries hb hw (hs.eqns ha).2 ht x).congr_of_eventuallyEq_of_mem ?_ ht.1
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds ht.2)]
    with r hr hrT using congrFun (hs.velocity_eq ha hb (t := r) ⟨hr, hrT⟩) x

theorem Solves.strong_wave (hs : Solves γ (Ico 0 T) u₀ v₀ u v)
    (ha : RapidOn T (positiveModes u)) (hb : RapidOn T (positiveModes v))
    (hG : 0 ≤ G) (hg : ∀ n, |γ (freq n)| ≤ G * freq n) :
    StrongWave γ (wave u) T
      (powerPath (positiveModes u)) (powerPath (positiveModes v))
      (powerPath (force γ (positiveModes u) (positiveModes v)))
      (powerPath (dampingModes γ (positiveModes v))) := by
  obtain ⟨hu, hv⟩ := hs.eqns ha
  have hj := damped_jets ha hb hu hv hG hg
  have hw (k : ℕ) : Jet T k (force γ (positiveModes u) (positiveModes v)) :=
    jet_force (hj k).1 (hj k).2 hG hg
  have hd (k : ℕ) : Jet T k (dampingModes γ (positiveModes v)) :=
    jet_damping (hj k).2 hG hg
  refine ⟨?_, ?_, ?_, ?_, fun _ ht q _ => powerPath_equation ha hb hG hg ht q, ?_⟩
  · intro r hr
    rw [hs.acceleration_eq ha hb hG hg hr, hs.multiplier_eq ha hb hr, hs.velocity_eq ha hb hr]
    exact ⟨powerPath_family ha hr, powerPath_family hb hr, powerPath_family (hw 0).rapid hr,
      powerPath_family (hd 0).rapid hr⟩
  · intro r hr q _ n
    rw [powerPath_coeff (hd 0).rapid hr, powerPath_coeff hb hr, dampingModes, mul_left_comm]
  · intro q _
    exact ⟨powerPath_smooth (fun k => (hj k).1) q, powerPath_smooth (fun k => (hj k).2) q,
      powerPath_smooth hw q, powerPath_smooth hd q⟩
  · intro r hr q _
    exact ⟨powerPath_derivative ha hb hu
      (fun n => (contDiffOn_component (fun k => (hj k).2) n).continuousOn) q hr,
      powerPath_derivative hb (hw 0).rapid hv
        (fun n => (contDiffOn_component hw n).continuousOn) q hr⟩
  · intro r hr
    rw [hs.energy_eq_modal ha hb hr, Dirichlet.energy, powerPath_half ha hr,
      powerPath_norm hb hr, modalEnergy]
    simp only [mul_zero, Real.rpow_zero, one_mul, modalStrain]

end Damping.String
