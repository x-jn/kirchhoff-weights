module

public import Damping.FrictionWave
public import Damping.FrictionBasis
public import Damping.SineTrace

@[expose] public section

/-!
# Classical solutions of the positive-mass equation

The functions appearing here are real fields. The coefficient of the
Laplacian is obtained by spatial integration, and both initial functions
are the sine series of the data. The acceleration is computed by twice
differentiating the field, including one-sided derivatives at zero.
-/

noncomputable section
open MeasureTheory Set Filter Kirchhoff
open scoped Topology ContDiff

namespace Damping.Friction

open Damping.String

variable {u₀ v₀ : ℕ → ℝ} {u v : ℝ → ℕ → ℝ} {ε T t : ℝ}

/-- The smooth physical-space solution, including all its power domains. -/
structure ClassicalString (ε T : ℝ) (w : ℝ → ℝ → ℝ) (f g : ℝ → ℝ) : Prop where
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
  domains : ∀ t ∈ Ico 0 T, ∀ q : ℝ, InDomain q (w t) ∧ InDomain q (velocity w t)
  equation : ∀ t ∈ Ico 0 T, ∀ x ∈ Ioo 0 Real.pi,
    ε * acceleration w t x + velocity w t x +
      (1 + Kirchhoff.strain (w t)) * laplacian (w t) x = 0

/-- The sine series of a candidate initial vector. -/
def initialField (x : ℕ → ℝ) : ℝ → ℝ := sineSeries (fun n => x (n+1))

theorem Physical.wave_initial (he : 0 < ε)
    (h : Physical ε (Ico 0 T) u₀ v₀ u v)
    (hu : RapidOn T (positiveModes u)) (hv : RapidOn T (positiveModes v)) :
    wave u 0 = initialField u₀ ∧ velocity (wave u) 0 = initialField v₀ := by
  have hx : u 0 = u₀ := funext fun n => (physical_modes he h n).1
  have hy : v 0 = v₀ := funext fun n => (physical_modes he h n).2.1
  rw [h.wave_velocity he hu hv h.2.2.start]
  rw [← hx, ← hy]
  exact ⟨rfl,rfl⟩

theorem Physical.wave_domains (he : 0 < ε)
    (h : Physical ε (Ico 0 T) u₀ v₀ u v)
    (hu : RapidOn T (positiveModes u)) (hv : RapidOn T (positiveModes v))
    (ht : t ∈ Ico 0 T) (q : ℝ) :
    InDomain q (wave u t) ∧ InDomain q (velocity (wave u) t) := by
  rw [h.wave_velocity he hu hv ht]
  exact ⟨wave_domain hu ht q, wave_domain hv ht q⟩

theorem Physical.classical (he : 0 < ε)
    (h : Physical ε (Ico 0 T) u₀ v₀ u v)
    (hu : RapidOn T (positiveModes u)) (hv : RapidOn T (positiveModes v))
    (hs : SmoothRealization T u v) :
    ClassicalString ε T (wave u) (initialField u₀) (initialField v₀) := by
  obtain ⟨U,V,hU,hV,hs⟩ := hs
  refine ⟨hU.congr ?_, hV.congr ?_, ?_, fun t _ => wave_boundary u t,
    ?_, ?_, ?_, fun _ ht => h.wave_domains he hu hv ht,
    fun _ ht x _ => h.wave_equation he hu hv ht x⟩
  · exact fun p hp => (wave_hasSum hu hp.1 p.2).unique ((hs _ hp.1).2.2 p.2 hp.2).2.1
  · intro p hp
    change velocity (wave u) p.1 p.2 = V p
    rw [h.wave_velocity he hu hv hp.1]
    exact (wave_hasSum hv hp.1 p.2).unique ((hs _ hp.1).2.2 p.2 hp.2).2.2
  · intro x _
    obtain ⟨h₁,h₂⟩ := h.wave_initial he hu hv
    exact ⟨congrFun h₁ x, congrFun h₂ x⟩
  · intro r hr x _
    have hd := uniqueDiffOn_Ici 0 r hr.1
    have h₁ := (h.wave_derivatives he hu hv hr x).1
    have h₂ := h.wave_acceleration he hu hv hr x
    exact ⟨h₁.congr_deriv (h₁.derivWithin hd).symm,
      h₂.congr_deriv (h₂.derivWithin hd).symm⟩
  · intro r hr x _
    rw [wave_eq_displacement u r]
    have h₁ := hasDerivAt_displacement (hu.mul_freq.summable hr) x
    have h₂ := hasDerivAt_deriv_displacement (hu.mul_freq.summable hr)
      (hu.mul_freq.mul_freq.summable hr) x
    exact ⟨h₁.congr_deriv h₁.deriv.symm, h₂.congr_deriv h₂.deriv.symm⟩
  · intro r hr
    rw [h.wave_velocity he hu hv hr]
    exact wave_integrable hu hv hr

/-- Identify any vector with the prescribed sine coordinates. The equality
is in the real Lebesgue space, with the smooth series as representative. -/
theorem wave_represents {x : StringSpace}
    (hu : RapidOn T (positiveModes u)) (ht : t ∈ Ico 0 T)
    (hx : ⇑(sineCoord x) = u t) : x =ᵐ[stringMeasure] wave u t := by
  have hf := (wave_domain hu ht 0).1
  have hx' : x = hf.toLp (wave u t) := by
    apply sineBasis.repr.injective
    apply lp.ext
    funext n
    rw [sineBasis_repr_toLp, coeff_wave hu ht]
    exact congrFun hx (n+1)
  rw [hx']
  exact hf.coeFn_toLp

theorem Physical.wave_blowup (he : 0 < ε)
    (h : Physical ε (Ico 0 T) u₀ v₀ u v)
    (hu : RapidOn T (positiveModes u)) (hv : RapidOn T (positiveModes v))
    (hb : Blowup T u v) :
    ∀ b : ℝ, 0 < b →
      Tendsto (fun t => normSq (1/2 + b) (wave u t) + normSq b (velocity (wave u) t))
        (𝓝[<] T) atTop :=
  (blowup_iff_of_velocity hb.1 (fun _ ht => h.wave_velocity he hu hv ht) hu hv).mp hb

end Damping.Friction
