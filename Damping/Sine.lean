module

public import Damping.RegularityStrain
public import Damping.SineEquation
public import Damping.Sparse

@[expose] public section

/-!
# Smooth solutions of the damped Dirichlet string

This module contains the passage from a spectral solution in the graph
topology to the classical string. There is no assumption about the
continuity of the multiplier as a function of frequency.
-/

noncomputable section
open MeasureTheory Set Filter Kirchhoff
open scoped Topology ContDiff

namespace Damping.String

variable {u v : ℝ → ℕ → ℝ} {u₀ v₀ : ℕ → ℝ} {γ φ : ℝ → ℝ} {T t G : ℝ}

theorem Solves.stiffness_control (hs : Solves γ (Ico 0 T) u₀ v₀ u v) :
    ∀ τ ∈ Ico 0 T, ContinuousOn (stiffness u) (Icc 0 τ) ∧
      ∃ K, 0 ≤ K ∧ UpperSlope (stiffness u) τ K := by
  intro τ hτ
  have hsub : Icc (0 : ℝ) τ ⊆ Ico 0 T := fun _ h => ⟨h.1, h.2.trans_lt hτ.2⟩
  have hm : Measurable (fun n : ℕ => (n : ℝ)) := measurable_of_countable _
  have h := hs.2.2
  let F := fun r => Local.strainRate Measure.count (fun n : ℕ => (n : ℝ)) (u r) (v r)
  have hF : ContinuousOn F (Icc 0 τ) :=
    (h.continuousOn_strainRate Nat.cast_nonneg hm).mono hsub
  have hd : ∀ r ∈ Icc (0 : ℝ) τ,
      HasDerivWithinAt (stiffness u) (F r) (Icc 0 τ) r := by
    intro r hr
    exact ((h.hasDerivWithinAt_strain ordConnected_Ico Nat.cast_nonneg hm
      (hsub hr)).mono hsub).const_add 1
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn hF
  have h0 := hK 0 (left_mem_Icc.mpr hτ.1)
  refine ⟨fun r hr => (hd r hr).continuousWithinAt, K, (norm_nonneg _).trans h0, ?_⟩
  intro r hr s hs'
  have hsr : s ∈ Icc (0 : ℝ) τ := ⟨hr.1.trans hs'.1, hs'.2⟩
  have hbound := (convex_Icc (0 : ℝ) τ).norm_image_sub_le_of_norm_hasDerivWithin_le
    hd hK hr hsr
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hs'.1)] at hbound
  exact (le_abs_self _).trans hbound

theorem damping_bound (hγ : ∀ n : ℕ, 0 ≤ γ n)
    (hG : 0 ≤ G) (hγG : ∀ n : ℕ, γ n ≤ G * (1 + (n : ℝ))) :
    ∀ n, |γ (freq n)| ≤ (2 * G) * freq n := by
  intro n
  have hn : 1 ≤ freq n := le_add_of_nonneg_left (Nat.cast_nonneg n)
  have h0 := hγ (n+1)
  have h1 := hγG (n+1)
  rw [freq_cast] at h0 h1
  rw [abs_of_nonneg h0]
  linarith only [h1, mul_le_mul_of_nonneg_left hn hG]

/-- Smooth spectral data and graph continuity of the solution suffice for
joint smoothness up to the initial time and the two endpoints. -/
theorem Solves.smooth (hs : Solves γ (Ico 0 T) u₀ v₀ u v)
    (hγ : ∀ n : ℕ, 0 ≤ γ n)
    (hG : 0 ≤ G) (hγG : ∀ n : ℕ, γ n ≤ G * (1 + (n : ℝ)))
    (hu : SmoothData u₀) (hv : SmoothData v₀) :
    SmoothRealization T u v := by
  obtain ⟨ha, hb⟩ := hs.rapid hγ hu hv hs.stiffness_control
  exact hs.smooth_of_rapid ha hb (by positivity) (damping_bound hγ hG hγG)

/-- A version of the regularity conclusion suited to the universal-weight
initial estimates in the blow-up construction. -/
theorem Solves.smooth_of_allWeights (hs : Solves γ (Ico 0 T) u₀ v₀ u v)
    (hγ : ∀ n : ℕ, 0 ≤ γ n)
    (hG : 0 ≤ G) (hγG : ∀ n : ℕ, γ n ≤ G * (1 + (n : ℝ)))
    (hφ : ∀ x ≥ 1, 0 ≤ φ x) (hd : AllWeights φ u₀ v₀) :
    SmoothRealization T u v :=
  hs.smooth hγ hG hγG (fun q hq => (Sparse.smooth_of_data hφ hd q hq.le).1)
    (fun q hq => (Sparse.smooth_of_data hφ hd q hq.le).2)

/-- Pointwise equation with the spectral damping of the physical velocity.
The Fourier series for that term is explicitly summable. -/
theorem Solves.wave_equation (hs : Solves γ (Ico 0 T) u₀ v₀ u v)
    (hγ : ∀ n : ℕ, 0 ≤ γ n)
    (hG : 0 ≤ G) (hγG : ∀ n : ℕ, γ n ≤ G * (1 + (n : ℝ)))
    (hu : SmoothData u₀) (hv : SmoothData v₀)
    (ht : t ∈ Ico 0 T) (x : ℝ) :
    HasDerivWithinAt (fun s => wave u s x) (wave v t x) (Ici 0) t ∧
    HasSum (fun n => γ (freq n) * coeff (wave v t) n * sine n x)
      (dampedVelocity γ (wave v t) x) ∧
    HasDerivWithinAt (fun s => wave v s x)
      (-(1 + Kirchhoff.strain (wave u t)) * laplacian (wave u t) x
        - 2 * dampedVelocity γ (wave v t) x) (Ici 0) t := by
  obtain ⟨ha, hb⟩ := hs.rapid hγ hu hv hs.stiffness_control
  exact hs.wave_equation_of_rapid ha hb (by positivity) (damping_bound hγ hG hγG) ht x

end Damping.String
