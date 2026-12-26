module

public import Damping.PowersApplications
public import Unified.ZeroData
public import Weights.GlobalSine

@[expose] public section

/-!
# Physical Dirichlet data and their spectral coefficients

The equivalences use equality of the two initial traces in L². They do
not impose pointwise conditions on a choice of representatives of the
data. The reconstructed wave is smooth up to the boundary.
-/

noncomputable section

open Set Real MeasureTheory Kirchhoff Kirchhoff.Threshold.Zero

namespace Damping.String

variable {f g : ℝ → ℝ} {a b : ℕ → ℝ} {γ : ℝ → ℝ} {u v : ℝ → ℕ → ℝ}

private theorem data_moment (f : ℝ → ℝ) (q : ℝ) (n : ℕ) :
    mode q f n ^ 2 = ((n+1 : ℕ) : ℝ)^(4*q) * (data f (n+1))^2 := by
  rw [mode,mul_pow,← Real.rpow_mul_natCast (freq_pos n).le,
    show 2*q*(↑(2:ℕ):ℝ) = 4*q by ring, data_succ, freq_cast]

theorem smoothData_iff (hf : MemLp f 2 stringMeasure) :
    SmoothData (data f) ↔ ∀ q : ℝ, 0 < q → InDomain q f := by
  constructor
  · intro h q hq
    exact ⟨hf, ((summable_nat_add_iff 1).mpr (h q hq)).congr
      (fun n => (data_moment f q n).symm)⟩
  · intro h q hq
    exact (summable_nat_add_iff 1).mp ((h q hq).2.congr (data_moment f q))

theorem SmoothData.realize (ha : SmoothData a) (h₀ : a 0 = 0) :
    ∃ f : ℝ → ℝ, data f = a ∧ ∀ q : ℝ, 0 < q → InDomain q f := by
  have hs : Summable a := (ha.absolute 0).of_norm_bounded (fun n => by simp)
  have h := (summable_nat_add_iff 1).mpr hs
  let f := sineSeries (fun n => a (n+1))
  have he : data f = a := by
    funext n
    cases n with
    | zero => exact h₀.symm
    | succ n => exact coeff_sineSeries h n
  exact ⟨f,he,(smoothData_iff (memLp_sineSeries h)).mp (by rw [← he] at ha; exact ha)⟩

theorem GlobalWave.initial_ae (h : GlobalWave γ (data f) (data g) u v)
    (hf : MemLp f 2 stringMeasure) (hg : MemLp g 2 stringMeasure) :
    wave u 0 =ᵐ[stringMeasure] f ∧ velocity (wave u) 0 =ᵐ[stringMeasure] g := by
  obtain ⟨_,_,_,_,hc,hp⟩ := h
  have h₀ := hp 0 le_rfl
  have hd := h₀.2.1 0
  refine ⟨Weights.ae_of_coeff_eq hd.1.1 hf (fun n => (hc n).1),
    Weights.ae_of_coeff_eq hd.2.1 hg ?_⟩
  intro n
  rw [h₀.1]
  exact (hc n).2

end Damping.String

namespace Damping.LogWeights

private theorem smaller_radius {a : ℕ → ℝ} {r ρ s : ℝ} (h : r ≤ ρ)
    (ha : Summable (fun n : ℕ => exp (2*ρ*(n:ℝ)^(1/s)) * (a n)^2)) :
    Summable (fun n : ℕ => exp (2*r*(n:ℝ)^(1/s)) * (a n)^2) := by
  refine Summable.of_nonneg_of_le (fun n => by positivity) ?_ ha
  exact fun n => mul_le_mul_of_nonneg_right (exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h zero_le_two)
      (Real.rpow_nonneg (Nat.cast_nonneg _) _))) (sq_nonneg _)

theorem exists_moment_iff {f g : ℝ → ℝ} {s : ℝ} :
    (∃ r > (0 : ℝ), Moment f g s r) ↔
      String.Gevrey s (data f) ∧ String.Gevrey s (data g) := by
  have hc (n : ℕ) : coeff f n = data f (n+1) ∧ coeff g n = data g (n+1) := ⟨rfl,rfl⟩
  constructor
  · rintro ⟨r,hr,h⟩
    exact h.gevrey hr hc
  · rintro ⟨⟨r,hr,hf⟩,⟨ρ,hρ,hg⟩⟩
    refine ⟨min r ρ,lt_min hr hρ,(moment_iff hc).mpr ?_⟩
    exact ((smaller_radius (min_le_left r ρ) hf).add
      (smaller_radius (min_le_right r ρ) hg)).congr (fun n => (mul_add _ _ _).symm)

end Damping.LogWeights

namespace Damping.Powers

variable {γ : ℝ → ℝ} {δ σ s : ℝ}

/-- One smooth wave with both traces agreeing with the given L² data. -/
def DirichletSolution (γ : ℝ → ℝ) (f g : ℝ → ℝ) : Prop :=
  ∃ u v, String.GlobalWave γ (data f) (data g) u v ∧
    String.wave u 0 =ᵐ[stringMeasure] f ∧ velocity (String.wave u) 0 =ᵐ[stringMeasure] g

def EverySmoothDirichlet (γ : ℝ → ℝ) : Prop :=
  ∀ f g : ℝ → ℝ, (∀ q : ℝ, 0 < q → InDomain q f) →
    (∀ q : ℝ, 0 < q → InDomain q g) → DirichletSolution γ f g

def EveryGevreyDirichlet (γ : ℝ → ℝ) (s : ℝ) : Prop :=
  ∀ f g : ℝ → ℝ, MemLp f 2 stringMeasure → MemLp g 2 stringMeasure →
    (∃ r > (0 : ℝ), LogWeights.Moment f g s r) → DirichletSolution γ f g

theorem smooth_dirichlet_iff_wave : EverySmoothDirichlet γ ↔ EverySmoothWave γ := by
  constructor
  · intro h a b ha0 hb0 ha hb
    obtain ⟨f,hf,hfa⟩ := ha.realize ha0
    obtain ⟨g,hg,hgb⟩ := hb.realize hb0
    obtain ⟨u,v,hs,_⟩ := h f g hfa hgb
    rw [hf,hg] at hs
    exact ⟨u,v,hs⟩
  · intro h f g hf hg
    have hf₂ := (hf 1 one_pos).1
    have hg₂ := (hg 1 one_pos).1
    obtain ⟨u,v,hs⟩ := h (data f) (data g) rfl rfl
      ((String.smoothData_iff hf₂).mpr hf) ((String.smoothData_iff hg₂).mpr hg)
    exact ⟨u,v,hs,hs.initial_ae hf₂ hg₂⟩

theorem gevrey_dirichlet_iff_wave (hs : 0 < s) :
    EveryGevreyDirichlet γ s ↔ EveryGevreyWave γ s := by
  constructor
  · intro h a b ha0 hb0 ha hb
    obtain ⟨f,hf,hfa⟩ := (Friction.smooth_of_gevrey hs ha).realize ha0
    obtain ⟨g,hg,hgb⟩ := (Friction.smooth_of_gevrey hs hb).realize hb0
    obtain ⟨u,v,hsol,_⟩ := h f g (hfa 1 one_pos).1 (hgb 1 one_pos).1
      (LogWeights.exists_moment_iff.mpr (by rw [hf,hg]; exact ⟨ha,hb⟩))
    rw [hf,hg] at hsol
    exact ⟨u,v,hsol⟩
  · intro h f g hf hg hmoment
    obtain ⟨ha,hb⟩ := LogWeights.exists_moment_iff.mp hmoment
    obtain ⟨u,v,hsol⟩ := h (data f) (data g) rfl rfl ha hb
    exact ⟨u,v,hsol,hsol.initial_ae hf hg⟩

theorem smooth_dirichlet (hδ : 0 < δ) (hσ : 1/4 ≤ σ) (hle : σ ≤ 1/2) :
    EverySmoothDirichlet (power δ σ) :=
  smooth_dirichlet_iff_wave.mpr (smooth_wave hδ hσ hle)

theorem critical_dirichlet (hδ : 0 < δ) (hσ : 0 ≤ σ) (hlt : σ < 1/4) :
    EveryGevreyDirichlet (power δ σ) (critical σ) :=
  (gevrey_dirichlet_iff_wave (zero_lt_one.trans_le (critical_range hσ hlt).1)).mpr
    (critical_wave hδ hσ hlt)

theorem smooth_dirichlet_iff_of_negative (hδ : 0 < δ) (hσ : 0 ≤ σ) (hle : σ ≤ 1/2)
    (hneg : σ < 1/4 → NegativeCase (power δ σ) (LogWeights.weight σ)) :
    EverySmoothDirichlet (power δ σ) ↔ 1/4 ≤ σ :=
  smooth_dirichlet_iff_wave.trans (smooth_wave_iff_of_negative hδ hσ hle hneg)

theorem gevrey_dirichlet_iff_of_negative
    (hδ : 0 < δ) (hσ : 0 ≤ σ) (hlt : σ < 1/4) (hs : 0 < s)
    (hneg : critical σ < s → NegativeCase (power δ σ) (LogWeights.weight σ)) :
    EveryGevreyDirichlet (power δ σ) s ↔ s ≤ critical σ :=
  (gevrey_dirichlet_iff_wave hs).trans (gevrey_wave_iff_of_negative hδ hσ hlt hs hneg)

end Damping.Powers
