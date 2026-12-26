module

public import Damping.PowersDirichlet
public import Damping.SineCounterexample

@[expose] public section

/-!
# The power-damped string in every Dirichlet graph norm

The functions representing the four operator terms are chosen before
the time horizon. In particular, the smoothness and strong equation at
the initial instant use right derivatives of the same Hilbert curves.
-/

noncomputable section

open Set Filter MeasureTheory Kirchhoff Kirchhoff.Threshold.Zero
open scoped ContDiff Topology

namespace Damping.String

private theorem smooth_on_ray {f : ℝ → Dirichlet.H}
    (h : ∀ T > (0 : ℝ), ContDiffOn ℝ ∞ f (Ico 0 T)) :
    ContDiffOn ℝ ∞ f (Ici 0) := by
  intro t ht
  have h₀ : 0 ≤ t := ht
  refine (h (t+1) (h₀.trans_lt (lt_add_one t)) t ⟨ht,lt_add_one _⟩).mono_of_mem_nhdsWithin ?_
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (Iio_mem_nhds (lt_add_one t))] with r hr hr' using ⟨hr,hr'⟩

variable {f g γ : ℝ → ℝ} {u v : ℝ → ℕ → ℝ}

theorem GlobalWave.smooth_traces (h : GlobalWave γ (data f) (data g) u v) :
    SmoothData (data f) ∧ SmoothData (data g) := by
  obtain ⟨_,_,_,_,hc,hp⟩ := h
  have h₀ := hp 0 le_rfl
  have hf : data (wave u 0) = data f := by
    funext n
    cases n with
    | zero => rfl
    | succ n => exact (hc n).1
  have hg : data (velocity (wave u) 0) = data g := by
    rw [h₀.1]
    funext n
    cases n with
    | zero => rfl
    | succ n => exact (hc n).2
  rw [← hf,← hg]
  exact ⟨(smoothData_iff (h₀.2.1 0).1.1).mpr (fun q _ => (h₀.2.1 q).1),
    (smoothData_iff (h₀.2.1 0).2.1).mpr (fun q _ => (h₀.2.1 q).2)⟩

/-- The series of every mixed derivative converges uniformly on
compact time intervals, including both endpoints of the string. -/
theorem GlobalWave.strong_on_ray (h : GlobalWave γ (data f) (data g) u v)
    {G : ℝ} (hγ : ∀ n : ℕ, 0 ≤ γ n) (hG : 0 ≤ G)
    (hg : ∀ n : ℕ, γ n ≤ G * (1+(n:ℝ))) :
    ∃ U V W D : OperatorPath,
      (∀ T > (0 : ℝ), MixedExpansion T u ∧ MixedExpansion T v ∧ StrongWave γ (wave u) T U V W D) ∧
      (∀ q : ℝ, 0 ≤ q → ContDiffOn ℝ ∞ (fun r => U r q) (Ici 0) ∧
        ContDiffOn ℝ ∞ (fun r => V r q) (Ici 0) ∧
        ContDiffOn ℝ ∞ (fun r => W r q) (Ici 0) ∧
        ContDiffOn ℝ ∞ (fun r => D r q) (Ici 0)) ∧
      ∀ t ≥ (0 : ℝ),
        (U t 0, U t 1) ∈ closure Dirichlet.classicalGraph ∧
        derivWithin (derivWithin (fun r => U r 0) (Ici 0)) (Ici 0) t +
          (2 : ℝ) • D t 0 + (1 + ‖U t (1/2)‖ ^ 2) • U t 1 = 0 ∧
        IntervalIntegrable (spatialPower γ (wave u)) volume 0 t ∧
        Dirichlet.energy (U t) (V t) + 4 * (∫ r in (0 : ℝ)..t, spatialPower γ (wave u) r) =
          Dirichlet.energy (U 0) (V 0) := by
  obtain ⟨ha,hb⟩ := h.smooth_traces
  have hT (T : ℝ) (hT : 0 < T) := (h.1.finite_interval hT).strong_realization hγ hG hg ha hb
  let U := powerPath (positiveModes u)
  let V := powerPath (positiveModes v)
  let W := powerPath (force γ (positiveModes u) (positiveModes v))
  let D := powerPath (dampingModes γ (positiveModes v))
  have hS (T : ℝ) (ht : 0 < T) : StrongWave γ (wave u) T U V W D := (hT T ht).2.2.2.1
  refine ⟨U,V,W,D,fun T ht => ⟨(hT T ht).2.1,(hT T ht).2.2.1,hS T ht⟩,?_,?_⟩
  · intro q hq
    exact ⟨smooth_on_ray fun T ht => ((hS T ht).smooth q hq).1,
      smooth_on_ray fun T ht => ((hS T ht).smooth q hq).2.1,
      smooth_on_ray fun T ht => ((hS T ht).smooth q hq).2.2.1,
      smooth_on_ray fun T ht => ((hS T ht).smooth q hq).2.2.2⟩
  · intro t ht
    have h₁ := ht.trans_lt (lt_add_one t)
    have h₂ : t ∈ Ico 0 (t+1) := ⟨ht,lt_add_one _⟩
    have hs := hS _ h₁
    have he := ((hT _ h₁).2.2.2.2.1 t h₂).2.2
    refine ⟨hs.dirichlet h₂,hs.equation_L2 h₂,he.1,?_⟩
    rw [← hs.energy t h₂,← hs.energy 0 (left_mem_Ico.mpr h₁)]
    exact he.2

end Damping.String

namespace Damping.Powers

open Damping.String

/-- The two data regimes use exactly the same strong solution space.
The common pair of Hilbert curves realizes the prescribed L² data. -/
theorem strong_dirichlet {δ σ : ℝ} {f g : ℝ → ℝ}
    (hδ : 0 < δ) (hσ : 0 ≤ σ) (hle : σ ≤ 1/2)
    (hd : (1/4 ≤ σ ∧ ∀ q : ℝ, 0 < q → InDomain q f ∧ InDomain q g) ∨
      (σ < 1/4 ∧ MemLp f 2 stringMeasure ∧ MemLp g 2 stringMeasure ∧
        ∃ r > (0 : ℝ), LogWeights.Moment f g (critical σ) r)) :
    ∃ (u v : ℝ → ℕ → ℝ) (U V W D : OperatorPath),
      GlobalWave (power δ σ) (data f) (data g) u v ∧
      wave u 0 =ᵐ[stringMeasure] f ∧ velocity (wave u) 0 =ᵐ[stringMeasure] g ∧
      (∀ T > (0 : ℝ), MixedExpansion T u ∧ MixedExpansion T v ∧
        StrongWave (power δ σ) (wave u) T U V W D) ∧
      (∀ q : ℝ, 0 ≤ q → ContDiffOn ℝ ∞ (fun r => U r q) (Ici 0) ∧
        ContDiffOn ℝ ∞ (fun r => V r q) (Ici 0) ∧
        ContDiffOn ℝ ∞ (fun r => W r q) (Ici 0) ∧
        ContDiffOn ℝ ∞ (fun r => D r q) (Ici 0)) ∧
      ∀ t ≥ (0 : ℝ),
        (U t 0, U t 1) ∈ closure Dirichlet.classicalGraph ∧
        derivWithin (derivWithin (fun r => U r 0) (Ici 0)) (Ici 0) t +
          (2 : ℝ) • D t 0 + (1 + ‖U t (1/2)‖ ^ 2) • U t 1 = 0 ∧
        IntervalIntegrable (spatialPower (power δ σ) (wave u)) volume 0 t ∧
        Dirichlet.energy (U t) (V t) +
          4 * (∫ r in (0 : ℝ)..t, spatialPower (power δ σ) (wave u) r) =
            Dirichlet.energy (U 0) (V 0) := by
  have h : DirichletSolution (power δ σ) f g := by
    rcases hd with ⟨hs,hd⟩ | ⟨hs,hf,hg,hm⟩
    · exact smooth_dirichlet hδ hs hle f g (fun q hq => (hd q hq).1) (fun q hq => (hd q hq).2)
    · exact critical_dirichlet hδ hσ hs f g hf hg hm
  obtain ⟨u,v,hw,hf,hg⟩ := h
  obtain ⟨U,V,W,D,hs⟩ := hw.strong_on_ray (fun n => power_nonneg hδ.le σ (Nat.cast_nonneg n))
    hδ.le (fun n => power_growth hδ.le hσ hle (Nat.cast_nonneg n))
  exact ⟨u,v,U,V,W,D,hw,hf,hg,hs⟩

end Damping.Powers
