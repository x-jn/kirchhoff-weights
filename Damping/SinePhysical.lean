module

public import Damping.Sine
public import Kirchhoff.PDE.Reconstruction

@[expose] public section

/-!
# The physical Dirichlet problem with damping

Use the normalized sine basis with frequencies 1, 2, ... . The time
derivatives below are computed from the field, from the right at time zero.
The series defining damping is certified summable independently of the
pointwise equation.
-/

noncomputable section
open MeasureTheory Set Filter Kirchhoff Kirchhoff.TimeJet
open scoped Topology ContDiff

namespace Damping.String

/-- Classical damped dynamics on the real string, including the endpoints. -/
structure Classical (γ : ℝ → ℝ) (w : ℝ → ℝ → ℝ) (T : ℝ) (f g : ℝ → ℝ) : Prop where
  smooth : ContDiffOn ℝ ∞ (Function.uncurry w) (Ico 0 T ×ˢ Icc 0 Real.pi)
  smoothVelocity : ContDiffOn ℝ ∞ (Function.uncurry (velocity w)) (Ico 0 T ×ˢ Icc 0 Real.pi)
  initial : ∀ x ∈ Icc 0 Real.pi, w 0 x = f x ∧ velocity w 0 x = g x
  boundary : ∀ t ∈ Ico 0 T, w t 0 = 0 ∧ w t Real.pi = 0
  time : ∀ t ∈ Ico 0 T, ∀ x ∈ Icc 0 Real.pi,
    HasDerivWithinAt (fun r => w r x) (velocity w t x) (Ici 0) t ∧
    HasDerivWithinAt (fun r => velocity w r x) (acceleration w t x) (Ici 0) t
  space : ∀ t ∈ Ico 0 T, ∀ x ∈ Ioo 0 Real.pi,
    HasDerivAt (w t) (deriv (w t) x) x ∧
    HasDerivAt (deriv (w t)) (deriv (deriv (w t)) x) x
  integrable : ∀ t ∈ Ico 0 T,
    IntegrableOn (fun x => deriv (w t) x ^ 2) (Ioo 0 Real.pi) ∧
    IntegrableOn (fun x => velocity w t x ^ 2) (Ioo 0 Real.pi)
  damping : ∀ t ∈ Ico 0 T, ∀ x ∈ Icc 0 Real.pi,
    HasSum (fun n => γ (freq n) * coeff (velocity w t) n * sine n x)
      (dampedVelocity γ (velocity w t) x)
  equation : ∀ t ∈ Ico 0 T, ∀ x ∈ Ioo 0 Real.pi,
    acceleration w t x + 2 * dampedVelocity γ (velocity w t) x +
      (1 + Kirchhoff.strain (w t)) * laplacian (w t) x = 0

variable {u v : ℝ → ℕ → ℝ} {u₀ v₀ : ℕ → ℝ} {γ φ : ℝ → ℝ} {T t G : ℝ}

/-- The derivative taken from the physical displacement has the prescribed
velocity coefficients, including at the initial time. -/
theorem Solves.velocity_eq (hs : Solves γ (Ico 0 T) u₀ v₀ u v)
    (ha : RapidOn T (positiveModes u)) (hb : RapidOn T (positiveModes v))
    (ht : t ∈ Ico 0 T) : velocity (wave u) t = wave v t := by
  have hd := (hs.eqns ha).1
  funext x
  exact (derivative_sineSeries ha hb hd ht x).derivWithin (uniqueDiffOn_Ici 0 t ht.1)

/-- Recovery of both coefficient families from the actual field. -/
theorem Solves.coefficients (hs : Solves γ (Ico 0 T) u₀ v₀ u v)
    (ha : RapidOn T (positiveModes u)) (hb : RapidOn T (positiveModes v))
    (ht : t ∈ Ico 0 T) (n : ℕ) :
    coeff (wave u t) n = u t (n+1) ∧ coeff (velocity (wave u) t) n = v t (n+1) := by
  rw [hs.velocity_eq ha hb ht]
  exact ⟨coeff_wave ha ht n, coeff_wave hb ht n⟩

theorem wave_domain (ha : RapidOn T (positiveModes u))
    (ht : t ∈ Ico 0 T) (s : ℝ) : InDomain s (wave u t) := by
  refine ⟨memLp_sineSeries (ha.summable ht), ?_⟩
  apply (ha.summable_rpow_sq ht (2 * s)).congr
  intro n
  rw [mode, coeff_wave ha ht n]
  rfl

/-- Membership in all real power domains at all times strictly before T. -/
theorem Solves.all_domains (hs : Solves γ (Ico 0 T) u₀ v₀ u v)
    (ha : RapidOn T (positiveModes u)) (hb : RapidOn T (positiveModes v))
    (ht : t ∈ Ico 0 T) (s : ℝ) :
    InDomain s (wave u t) ∧ InDomain s (velocity (wave u) t) := by
  rw [hs.velocity_eq ha hb ht]
  exact ⟨wave_domain ha ht s, wave_domain hb ht s⟩

theorem Solves.velocity_derivative (hs : Solves γ (Ico 0 T) u₀ v₀ u v)
    (ha : RapidOn T (positiveModes u)) (hb : RapidOn T (positiveModes v))
    (hG : 0 ≤ G) (hg : ∀ n, |γ (freq n)| ≤ G * freq n)
    (ht : t ∈ Ico 0 T) (x : ℝ) :
    HasDerivWithinAt (fun s => velocity (wave u) s x)
      (-(1 + Kirchhoff.strain (wave u t)) * laplacian (wave u t) x
        - 2 * dampedVelocity γ (velocity (wave u) t) x) (Ici 0) t := by
  have h := (hs.wave_equation_of_rapid ha hb hG hg ht x).2.2
  rw [hs.velocity_eq ha hb ht]
  refine h.congr_of_eventuallyEq_of_mem ?_ ht.1
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds ht.2)]
    with s hs₀ hsT
  exact congrFun (hs.velocity_eq ha hb (t := s) ⟨hs₀, hsT⟩) x

theorem Solves.classical_of_rapid (hs : Solves γ (Ico 0 T) u₀ v₀ u v)
    (ha : RapidOn T (positiveModes u)) (hb : RapidOn T (positiveModes v))
    (hG : 0 ≤ G) (hg : ∀ n, |γ (freq n)| ≤ G * freq n) :
    Classical γ (wave u) T (sineSeries (fun n => u₀ (n+1))) (sineSeries (fun n => v₀ (n+1))) := by
  have hj := damped_jets ha hb (hs.eqns ha).1 (hs.eqns ha).2 hG hg
  refine ⟨wave_smooth (fun k => (hj k).1), ?_, ?_, fun t _ => wave_boundary u t,
    ?_, ?_, ?_, ?_, ?_⟩
  · refine (wave_smooth (fun k => (hj k).2)).congr ?_
    exact fun p hp => congrFun (hs.velocity_eq ha hb hp.1) p.2
  · intro x _
    rw [hs.velocity_eq ha hb hs.2.2.start, hs.wave_initial.1, hs.wave_initial.2]
    exact ⟨rfl, rfl⟩
  · intro r hr x _
    have hu := uniqueDiffOn_Ici 0 r hr.1
    have h₁ := (hs.wave_equation_of_rapid ha hb hG hg hr x).1
    have h₂ := hs.velocity_derivative ha hb hG hg hr x
    exact ⟨h₁.congr_deriv (h₁.derivWithin hu).symm, h₂.congr_deriv (h₂.derivWithin hu).symm⟩
  · intro r hr x _
    rw [wave_eq_displacement u r]
    have h₁ := hasDerivAt_displacement (ha.mul_freq.summable hr) x
    have h₂ := hasDerivAt_deriv_displacement (ha.mul_freq.summable hr)
      (ha.mul_freq.mul_freq.summable hr) x
    exact ⟨h₁.congr_deriv h₁.deriv.symm, h₂.congr_deriv h₂.deriv.symm⟩
  · intro r hr
    rw [hs.velocity_eq ha hb hr]
    exact wave_integrable ha hb hr
  · intro r hr x _
    rw [hs.velocity_eq ha hb hr]
    exact (hs.wave_equation_of_rapid ha hb hG hg hr x).2.1
  · intro r hr x _
    have hd := (hs.velocity_derivative ha hb hG hg hr x).derivWithin (uniqueDiffOn_Ici 0 r hr.1)
    change acceleration (wave u) r x = _ at hd
    rw [hd]
    ring

theorem Solves.classical (hs : Solves γ (Ico 0 T) u₀ v₀ u v)
    (hγ : ∀ n : ℕ, 0 ≤ γ n)
    (hG : 0 ≤ G) (hγG : ∀ n : ℕ, γ n ≤ G * (1 + (n : ℝ)))
    (hu : SmoothData u₀) (hv : SmoothData v₀) :
    Classical γ (wave u) T (sineSeries (fun n => u₀ (n+1))) (sineSeries (fun n => v₀ (n+1))) := by
  obtain ⟨ha, hb⟩ := hs.rapid hγ hu hv hs.stiffness_control
  exact hs.classical_of_rapid ha hb (by positivity) (damping_bound hγ hG hγG)

theorem Classical.undamped {w : ℝ → ℝ → ℝ} {f g : ℝ → ℝ}
    (h : Classical (fun _ => 0) w T f g) : SmoothSolution w T f g := by
  refine ⟨h.smooth, h.initial, h.boundary, h.time, h.space, h.integrable, ?_⟩
  intro r hr x hx
  simpa [dampedVelocity, sineSeries] using h.equation r hr x hx

end Damping.String
