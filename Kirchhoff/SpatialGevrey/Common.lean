module

public import Kirchhoff.SpatialGevrey.Equivalence
public import Kirchhoff.Gevrey.Main
public import Mathlib.MeasureTheory.Measure.OpenPos

@[expose] public section

/-!
# Pointwise spatial Gevrey data for the singular string

The odd periodic functions are fixed before quantifying over the
orders and the derivative constants. At order one even a single
positive common derivative base is impossible.
-/

noncomputable section
namespace Kirchhoff.SpatialGevrey

open Real Set MeasureTheory
open Gevrey.Scale
open scoped ContDiff

variable {f F q v : ℝ → ℝ} {p : ℝ}

theorem Extension.pointwise (h : Extension f F) (hf : ContinuousOn f (Icc 0 π)) :
    EqOn F f (Icc 0 π) := by
  apply Measure.eqOn_Icc_of_ae_eq volume pi_pos.ne _ h.smooth.continuous.continuousOn hf
  rw [← restrict_Ioo_eq_restrict_Icc]
  exact h.agrees

/-- All spatial assertions hold for the same odd periodic representatives. -/
structure CommonPair (q v : ℝ → ℝ) : Prop where
  displacement : Extension q (canonical q)
  speed : Extension v (canonical v)
  pointwise : EqOn (canonical q) q (Icc 0 π) ∧ EqOn (canonical v) v (Icc 0 π)
  compatible : Compatible (canonical q) ∧ Compatible (canonical v)
  bounds : ∀ s > 1, ∀ D > 0,
    Bounds s D univ (canonical q) ∧ Bounds s D univ (canonical v)
  spectral : ∀ s > 1, ∀ r > 0, GevreyData s r q v
  endpoint : ¬ ∃ D > 0, Segment 1 D q ∧ Segment 1 D v

theorem common_pair (hp : 1 < p) (hq : ContinuousOn q (Icc 0 π))
    (hv : ContinuousOn v (Icc 0 π)) (hex : ExactOrder p q v)
    (hg : ∀ s > 1, ∀ r > 0, GevreyData s r q v) : CommonPair q v := by
  have hQ := Dirichlet.memLp_of_continuousOn hq
  have hV := Dirichlet.memLp_of_continuousOn hv
  have H (s : ℝ) (hs : 1 < s) := (every_iff hs.le hQ hV).mp (hg s hs)
  obtain ⟨⟨A,_⟩,B,_⟩ := H 2 (by norm_num)
  refine ⟨A,B,⟨A.pointwise hq,B.pointwise hv⟩,⟨A.compatible,B.compatible⟩,
    fun s hs D hD => ⟨(H s hs).1.2 D hD,(H s hs).2.2 D hD⟩,hg,?_⟩
  intro h
  obtain ⟨r,hr,hg'⟩ := positive_segment le_rfl h
  have hphi : PhiData 0 r q v := by
    simpa only [PhiData, phi, GevreyData, div_one, Real.rpow_zero, Real.rpow_one] using hg'
  exact (not_le_of_gt (zero_lt_one.trans hp)) ((hex 0).1.mp ⟨r,hr,hphi⟩)

/-- The trajectory has the spatial regularity on the initial pair, every
time slice and the weak trace. This is a single simultaneous conclusion. -/
theorem spatial_family (p : ℝ) (hp : 1 < p) :
    ∃ (T : ℝ) (u₀ u₁ : ℝ → ℝ) (u : ℝ → ℝ → ℝ)
      (h : SmoothBreakdown T u₀ u₁ u) (f g : ℝ → ℝ),
      FixedTerminal.Profile (1/2000) (1001/2000) T u f g h.smooth.energy_domains ∧
      LogRate p T u ∧ ExactOrder p u₀ u₁ ∧ CommonPair u₀ u₁ ∧
      (∀ t ∈ Ico 0 T, ExactOrder p (u t) (velocity u t) ∧
        CommonPair (u t) (velocity u t)) ∧ ExactOrder p f g ∧ CommonPair f g := by
  obtain ⟨T,u₀,u₁,u,h,f,g,hf,ht,hg,h₀,h₁,h₂,_⟩ := gevrey_exact_order p hp
  have hzero : 0 ∈ Ico 0 T := ⟨le_rfl,h.positive⟩
  have hq : ContinuousOn u₀ (Icc 0 π) :=
    (h.smooth.spatial_C2 hzero).continuousOn.congr (fun x hx => (h.smooth.initial x hx).1.symm)
  have hv : ContinuousOn u₁ (Icc 0 π) :=
    (continuousOn_spaceSlice h.smooth.continuousOn_velocity hzero).congr
      (fun x hx => (h.smooth.initial x hx).2.symm)
  refine ⟨T,u₀,u₁,u,h,f,g,hf,ht,h₀,common_pair hp hq hv h₀
    (fun s hs r hr => (hg s hs r hr).1),?_,h₂,?_⟩
  · intro t hmem
    exact ⟨h₁ t hmem, common_pair hp (h.smooth.spatial_C2 hmem).continuousOn
      (continuousOn_spaceSlice h.smooth.continuousOn_velocity hmem) (h₁ t hmem)
      (fun s hs r hr => (hg s hs r hr).2.1 t hmem)⟩
  · exact common_pair hp hf.smooth.1.continuous.continuousOn hf.smooth.2.continuous.continuousOn
      h₂ (fun s hs r hr => (hg s hs r hr).2.2)

/-- A spatial common-data form with no auxiliary parameters. -/
theorem spatial_blowup :
    ∃ (T : ℝ) (u₀ u₁ : ℝ → ℝ) (u : ℝ → ℝ → ℝ),
      SmoothBreakdown T u₀ u₁ u ∧ CommonPair u₀ u₁ := by
  obtain ⟨T,u₀,u₁,u,h,_,_,_,_,_,hw,_⟩ := spatial_family 4 (by norm_num)
  exact ⟨T,u₀,u₁,u,h,hw⟩

#print axioms common_pair
#print axioms spatial_family
#print axioms spatial_blowup

end Kirchhoff.SpatialGevrey
