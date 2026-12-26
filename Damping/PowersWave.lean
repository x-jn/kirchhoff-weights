module

public import Damping.GluePaste
public import Damping.SineEnergy
public import Damping.Dini
public import Damping.Statement
public import Damping.PowersString
public import Damping.Powers

@[expose] public section

/-!
# One physical wave on the whole time ray

A global spectral solution with smooth string data reconstructs a single
smooth wave. The series, derivatives, boundary values and the Kirchhoff
equation below are all evaluated on the same functions.
-/

noncomputable section

open Set Filter MeasureTheory Kirchhoff
open scoped ContDiff Topology

namespace Damping.String

variable {γ : ℝ → ℝ} {G T : ℝ} {a b : ℕ → ℝ} {u v : ℝ → ℕ → ℝ}

/-- Any finite interval starting at zero carries the restriction of the
same solution. -/
theorem Solves.finite_interval (hs : Solves γ (Ici 0) a b u v) (hT : 0 < T) :
    Solves γ (Ico 0 T) a b u v :=
  ⟨hs.1, hs.2.1, hs.2.2.restrictTo Ico_subset_Ici_self (left_mem_Ico.mpr hT)⟩

private theorem contDiff_ray {f : ℝ × ℝ → ℝ}
    (h : ∀ A > (0 : ℝ), ContDiffOn ℝ ∞ f (Ico 0 A ×ˢ Icc 0 Real.pi)) :
    ContDiffOn ℝ ∞ f (Ici 0 ×ˢ Icc 0 Real.pi) := by
  intro p hp
  let A := p.1 + 1
  have hp₁ : 0 ≤ p.1 := hp.1
  have hpA : p.1 < A := lt_add_one _
  refine (h A (hp₁.trans_lt hpA) p ⟨⟨hp₁,hpA⟩,hp.2⟩).mono_of_mem_nhdsWithin ?_
  have hl : ∀ᶠ q : ℝ × ℝ in 𝓝 p, q.1 < A :=
    continuous_fst.continuousAt.tendsto (gt_mem_nhds hpA)
  filter_upwards [self_mem_nhdsWithin, hl.filter_mono nhdsWithin_le_nhds] with q hq hqA
  exact ⟨⟨hq.1,hqA⟩,hq.2⟩

/-- These requirements involve the reconstructed functions and their
actual sine coefficients. In particular the high-frequency damping series
is a convergent series at every time. -/
def GlobalWave (γ : ℝ → ℝ) (a b : ℕ → ℝ) (u v : ℝ → ℕ → ℝ) : Prop :=
  Solves γ (Ici 0) a b u v ∧
  (∀ T > (0 : ℝ), Classical γ (wave u) T
    (sineSeries (fun n => a (n+1))) (sineSeries (fun n => b (n+1)))) ∧
  ContDiffOn ℝ ∞ (Function.uncurry (wave u)) (Ici 0 ×ˢ Icc 0 Real.pi) ∧
  ContDiffOn ℝ ∞ (Function.uncurry (wave v)) (Ici 0 ×ˢ Icc 0 Real.pi) ∧
  (∀ n, coeff (wave u 0) n = a (n+1) ∧ coeff (wave v 0) n = b (n+1)) ∧
  ∀ t ≥ (0 : ℝ),
    velocity (wave u) t = wave v t ∧
    (∀ q : ℝ, InDomain q (wave u t) ∧ InDomain q (velocity (wave u) t)) ∧
    (Summable (fun n => γ (freq n) * coeff (velocity (wave u) t) n ^ 2) ∧
      HasDerivWithinAt (doubledEnergy (wave u)) (-4 * power γ (wave u) t) (Ici 0) t ∧
      IntervalIntegrable (power γ (wave u)) volume 0 t ∧
      doubledEnergy (wave u) t + 4 * (∫ r in (0 : ℝ)..t, power γ (wave u) r) =
        doubledEnergy (wave u) 0) ∧
    (wave u t 0 = 0 ∧ wave u t Real.pi = 0) ∧
    (wave v t 0 = 0 ∧ wave v t Real.pi = 0) ∧
    (IntegrableOn (fun x => deriv (wave u t) x ^ 2) (Ioo 0 Real.pi) ∧
     IntegrableOn (fun x => wave v t x ^ 2) (Ioo 0 Real.pi)) ∧
    (∀ n, coeff (wave u t) n = u t (n+1) ∧ coeff (wave v t) n = v t (n+1)) ∧
    ∀ x : ℝ,
      HasSum (fun n => u t n * basis n x) (wave u t x) ∧
      HasSum (fun n => v t n * basis n x) (wave v t x) ∧
      HasDerivWithinAt (fun s => wave u s x) (wave v t x) (Ici 0) t ∧
      HasSum (fun n => γ (freq n) * coeff (wave v t) n * sine n x)
        (dampedVelocity γ (wave v t) x) ∧
      HasDerivWithinAt (fun s => wave v s x)
        (-(1 + Kirchhoff.strain (wave u t)) * laplacian (wave u t) x
          - 2 * dampedVelocity γ (wave v t) x) (Ici 0) t

theorem Solves.global_wave (hs : Solves γ (Ici 0) a b u v)
    (hγ : ∀ n : ℕ, 0 ≤ γ n) (hG : 0 ≤ G) (hg : ∀ n : ℕ, γ n ≤ G * (1+(n:ℝ)))
    (ha : SmoothData a) (hb : SmoothData b) :
    GlobalWave γ a b u v := by
  have hc (A : ℝ) (hA : 0 < A) :
      ContDiffOn ℝ ∞ (Function.uncurry (wave u)) (Ico 0 A ×ˢ Icc 0 Real.pi) ∧
      ContDiffOn ℝ ∞ (Function.uncurry (wave v)) (Ico 0 A ×ˢ Icc 0 Real.pi) := by
    have h := hs.finite_interval hA
    obtain ⟨hu,hv⟩ := h.rapid hγ ha hb h.stiffness_control
    obtain ⟨hdu,hdv⟩ := h.eqns hu
    have hj := damped_jets hu hv hdu hdv (by positivity) (damping_bound hγ hG hg)
    exact ⟨wave_smooth (fun k => (hj k).1), wave_smooth (fun k => (hj k).2)⟩
  refine ⟨hs, fun T hT => (hs.finite_interval hT).classical hγ hG hg ha hb,
    contDiff_ray (fun A hA => (hc A hA).1),
    contDiff_ray (fun A hA => (hc A hA).2), ?_, ?_⟩
  · have h := hs.finite_interval zero_lt_one
    obtain ⟨hu,hv⟩ := h.rapid hγ ha hb h.stiffness_control
    intro n
    have h0 := Measure.ae_count_iff.mp hs.2.2.modes (n+1)
    exact ⟨(coeff_wave hu (left_mem_Ico.mpr zero_lt_one) n).trans h0.initialU,
      (coeff_wave hv (left_mem_Ico.mpr zero_lt_one) n).trans h0.initialV⟩
  · intro t ht
    have ht' : t ∈ Ico 0 (t+1) := ⟨ht,lt_add_one _⟩
    have h := hs.finite_interval (ht.trans_lt ht'.2)
    obtain ⟨hu,hv⟩ := h.rapid hγ ha hb h.stiffness_control
    have hG' : 0 ≤ 2 * G := by positivity
    have hg' := damping_bound hγ hG hg
    exact ⟨h.velocity_eq hu hv ht', h.all_domains hu hv ht',
      ⟨h.power_summable hu hv hG' hg' ht', h.energy_derivative hu hv hG' hg' ht',
        h.energy_balance hu hv hG' hg' ht'⟩,
      wave_boundary u t, wave_boundary v t, wave_integrable hu hv ht',
      fun n => ⟨coeff_wave hu ht' n,coeff_wave hv ht' n⟩,
      fun x => ⟨wave_hasSum hu ht' x, wave_hasSum hv ht' x,
        h.wave_equation hγ hG hg ha hb ht' x⟩⟩

end Damping.String

namespace Damping.Powers

def EverySmoothWave (γ : ℝ → ℝ) : Prop :=
  ∀ a b : ℕ → ℝ, a 0 = 0 → b 0 = 0 →
    String.SmoothData a → String.SmoothData b →
      ∃ u v, String.GlobalWave γ a b u v

theorem wave_iff_global {γ : ℝ → ℝ} {G : ℝ}
    (hγ : ∀ n : ℕ, 0 ≤ γ n) (hG : 0 ≤ G) (hg : ∀ n : ℕ, γ n ≤ G * (1+(n:ℝ))) :
    EverySmoothWave γ ↔ EverySmoothGlobal γ := by
  constructor
  · intro h a b ha0 hb0 ha hb
    obtain ⟨u,v,hs⟩ := h a b ha0 hb0 ha hb
    exact ⟨u,v,hs.1⟩
  · intro h a b ha0 hb0 ha hb
    obtain ⟨u,v,hs⟩ := h a b ha0 hb0 ha hb
    exact ⟨u,v,hs.global_wave hγ hG hg ha hb⟩

theorem regular_wave_iff_global {γ : ℝ → ℝ} (hγ : RegularDamping γ) :
    EverySmoothWave γ ↔ EverySmoothGlobal γ := by
  obtain ⟨hm,hn,θ,hθ,hq⟩ := hγ
  exact wave_iff_global (fun n => hn n (Nat.cast_nonneg _))
    (add_nonneg zero_le_one (hn 1 zero_le_one))
    (fun n => Dini.damping_linear_bound hm hn hθ hq n (Nat.cast_nonneg _))

theorem power_wave_iff_global {δ σ : ℝ} (hδ : 0 < δ) (hσ : 0 ≤ σ) (hlt : σ ≤ 1/2) :
    EverySmoothWave (power δ σ) ↔ EverySmoothGlobal (power δ σ) :=
  wave_iff_global (fun n => power_nonneg hδ.le σ (Nat.cast_nonneg n)) hδ.le
    (fun n => power_growth hδ.le hσ hlt (Nat.cast_nonneg n))

end Damping.Powers
