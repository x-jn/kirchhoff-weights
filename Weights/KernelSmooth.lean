module

public import Weights.KernelSmoothCurry
public import Weights.KernelSmoothLp
public import Weights.DomainProfile
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Tactic.Linarith

/-!
# Joint regularity of smooth kernels paired with L² data

Near each parameter one closed ball contains the supports of every
nearby kernel. Currying into the continuous functions on this ball
preserves differentiability in the uniform norm. Extension by zero
and the Hilbert pairing then give the ordinary integral.
-/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric
open scoped ContDiff Topology ENat InnerProductSpace

namespace Kirchhoff.Weights.KernelSmooth

/-- Joint smoothness for locally supported kernels. The data may vary
in the full L² space and need no pointwise differentiable representatives. -/
theorem contDiff_pair {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [MeasurableSpace X] [BorelSpace X]
    {ν : Measure X} {n : ℕ∞} {K : P × X → ℝ} {u : P → Lp ℝ 2 ν}
    (hK : ContDiff ℝ n K) (hu : ContDiff ℝ n u)
    (hlocal : ∀ p : P, ∃ s : Set X, IsCompact s ∧ ν s ≠ ⊤ ∧
      ∀ᶠ q in 𝓝 p, ∀ y ∉ s, K (q,y) = 0) :
    ContDiff ℝ n (fun p => ∫ y, K (p,y) * u p y ∂ν) := by
  rw [contDiff_iff_contDiffAt]
  intro p
  obtain ⟨s, hs, hν, hv⟩ := hlocal p
  let _ : CompactSpace s := isCompact_iff_compactSpace.mp hs
  let ι : C(↥s, X) := ⟨Subtype.val, continuous_subtypeVal⟩
  have hc := contDiff_compactCurry hK ι
  have hL := (localL2 hs.measurableSet hν).contDiff.comp hc
  have hp := hL.inner ℝ hu
  refine (hp.contDiffAt (x := p)).congr_of_eventuallyEq ?_
  filter_upwards [hv] with q hq
  exact (localL2_pair hs.measurableSet hν (compactCurry hK.continuous ι q)
    (u q) (fun y => K (q,y)) (fun _ => rfl) hq).symm

end Kirchhoff.Weights.KernelSmooth

namespace Kirchhoff.Weights.Domains.Radial

variable {d : ℕ} {Ω : Set (Space d)} {n : ℕ∞}

/-- A continuous bound on the support radius suffices, even on an
unbounded open set. -/
theorem contDiff_pair_of_radius {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {K : P × Space d → ℝ} {u : P → H Ω} {x : P → Space d} {r : P → ℝ}
    (hK : ContDiff ℝ n K) (hu : ContDiff ℝ n u) (hx : Continuous x) (hr : Continuous r)
    (hvan : ∀ p y, r p ≤ ‖y - x p‖ → K (p,y) = 0) :
    ContDiff ℝ n (fun p => ∫ y, K (p,y) * u p y ∂μ Ω) := by
  refine KernelSmooth.contDiff_pair hK hu ?_
  intro p
  let L := r p + ‖x p‖ + 1
  let B := closedBall (0 : Space d) L
  have hB : IsCompact B := isCompact_closedBall _ _
  have hf : μ Ω B ≠ ⊤ :=
    ((Measure.restrict_apply_le (μ := volume) Ω B).trans_lt
      (hB.measure_lt_top (μ := volume))).ne
  refine ⟨B, hB, hf, ?_⟩
  have ht : ∀ᶠ q in 𝓝 p, r q + ‖x q‖ < L :=
    (hr.add hx.norm).continuousAt.eventually (gt_mem_nhds (show r p + ‖x p‖ < L from lt_add_one _))
  filter_upwards [ht] with q hq y hy
  have hy' : L < ‖y‖ := by simpa only [B, mem_closedBall, dist_zero_right, not_le] using hy
  apply hvan
  linarith only [hq, hy', norm_sub_norm_le y (x q)]

/-- A continuous radius bound may depend on the kernel parameter. -/
theorem contDiff_kernelPair_bound (K : ℝ × Space d × Space d → ℝ) (hK : ContDiff ℝ n K)
    {ρ : ℝ → ℝ} (hρ : Continuous ρ)
    (hvan : ∀ r x y, ρ r ≤ ‖y - x‖ → K (r,x,y) = 0) :
    ContDiff ℝ n (fun p : (H Ω × Space d) × ℝ =>
      ∫ y, K (p.2,p.1.2,y) * p.1.1 y ∂μ Ω) := by
  refine contDiff_pair_of_radius
    (K := fun q : ((H Ω × Space d) × ℝ) × Space d => K (q.1.2,q.1.1.2,q.2))
    (u := fun p => p.1.1) (x := fun p => p.1.2) (r := fun p => ρ p.2) ?_
    (by fun_prop) (by fun_prop) (hρ.comp continuous_snd) (fun _ _ => hvan _ _ _)
  exact hK.comp (f := fun q : ((H Ω × Space d) × ℝ) × Space d => (q.1.2,q.1.1.2,q.2)) (by fun_prop)

/-- Joint differentiability in the L² value, space and radius, with
the support bound allowed to grow with the radius. -/
theorem contDiff_kernelPair (K : ℝ × Space d × Space d → ℝ) (hK : ContDiff ℝ n K)
    (hvan : ∀ r x y, r ≤ ‖y - x‖ → K (r,x,y) = 0) :
    ContDiff ℝ n (fun p : (H Ω × Space d) × ℝ =>
      ∫ y, K (p.2,p.1.2,y) * p.1.1 y ∂μ Ω) :=
  contDiff_kernelPair_bound K hK (ρ := id) continuous_id hvan

/-- Version with a fixed uniform support radius. -/
theorem contDiff_kernelPair_fixed (K : ℝ × Space d × Space d → ℝ) (hK : ContDiff ℝ n K)
    {R : ℝ} (hvan : ∀ r x y, R ≤ ‖y - x‖ → K (r,x,y) = 0) :
    ContDiff ℝ n (fun p : (H Ω × Space d) × ℝ =>
      ∫ y, K (p.2,p.1.2,y) * p.1.1 y ∂μ Ω) :=
  contDiff_kernelPair_bound K hK (ρ := fun _ => R) continuous_const hvan

/-- A smooth positive scale and a smooth centre may depend on the same
parameter as the L² datum. -/
theorem contDiff_average_comp {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (θ : Profile) {u : P → H Ω} {x : P → Space d} {r : P → ℝ}
    (hu : ContDiff ℝ n u) (hx : ContDiff ℝ n x) (hr : ContDiff ℝ n r)
    (hp : ∀ p, 0 < r p) :
    ContDiff ℝ n (fun p => average θ (r p) (x p) (u p)) := by
  refine contDiff_pair_of_radius
    (K := fun q : P × Space d => kernel θ (r q.1) (x q.1) q.2)
    ?_ hu hx.continuous hr.continuous (fun p => kernel_zero θ (hp p) (x p))
  have hs : ContDiff ℝ n (fun q : P × Space d => r q.1) := hr.comp contDiff_fst
  have hz : ContDiff ℝ n (fun q : P × Space d => ‖q.2 - x q.1‖ ^ 2) :=
    (contDiff_snd.sub (hx.comp contDiff_fst)).norm_sq ℝ
  have ht : ContDiff ℝ n θ.f := θ.smooth.of_le (by simp)
  exact ((hs.pow d).inv (fun q => pow_ne_zero _ (hp q.1).ne')).mul
    (ht.comp (hz.div (hs.pow 2) (fun q => pow_ne_zero _ (hp q.1).ne')))

theorem contDiff_average (θ : Profile) {r : ℝ} (hr : 0 < r) :
    ContDiff ℝ ∞ (fun p : H Ω × Space d => average θ r p.2 p.1) :=
  contDiff_average_comp (n := ⊤) θ contDiff_fst contDiff_snd contDiff_const (fun _ => hr)

/-- Full joint smoothness, including the scale as a variable on the
positive half-line. The log chart avoids extending through scale zero. -/
theorem contDiffOn_average (θ : Profile) :
    ContDiffOn ℝ ∞ (fun p : (H Ω × Space d) × ℝ => average θ p.2 p.1.2 p.1.1)
      (univ ×ˢ Ioi 0) := by
  have hh := contDiff_average_comp (n := ⊤) (P := (H Ω × Space d) × ℝ) θ
    (u := fun p => p.1.1) (x := fun p => p.1.2) (r := fun p => Real.exp p.2)
    (by fun_prop) (by fun_prop) contDiff_snd.exp (fun _ => Real.exp_pos _)
  have hl : ContDiffOn ℝ ∞ (fun p : (H Ω × Space d) × ℝ => (p.1,Real.log p.2))
      (univ ×ˢ Ioi 0) :=
    contDiff_fst.contDiffOn.prodMk
      (contDiff_snd.contDiffOn.log fun p hp => (show 0 < p.2 from hp.2).ne')
  refine (hh.fun_comp_contDiffOn hl).congr ?_
  intro p hp
  simp only [Real.exp_log (show 0 < p.2 from hp.2)]

/-- Time regularity up to the boundary of an interval is preserved
jointly with space and positive scale. -/
theorem contDiffOn_average_curve (θ : Profile) {J : Set ℝ} {u : ℝ → H Ω}
    (hu : ContDiffOn ℝ n u J) :
    ContDiffOn ℝ n (fun p : (ℝ × Space d) × ℝ => average θ p.2 p.1.2 (u p.1.1))
      ((J ×ˢ univ) ×ˢ Ioi 0) := by
  have hf : ContDiffOn ℝ n (fun p : (ℝ × Space d) × ℝ => u p.1.1)
      ((J ×ˢ univ) ×ˢ Ioi 0) :=
    hu.comp (s := (J ×ˢ (univ : Set (Space d))) ×ˢ Ioi (0 : ℝ))
      (f := fun p : (ℝ × Space d) × ℝ => p.1.1) (by fun_prop) (fun _ hp => hp.1.1)
  have h := (contDiffOn_average (Ω := Ω) θ).of_le (show (n : WithTop ℕ∞) ≤ ∞ by simp)
  exact h.comp ((hf.prodMk (contDiff_snd.comp contDiff_fst).contDiffOn).prodMk
    contDiff_snd.contDiffOn) (fun _ hp => ⟨mem_univ _,hp.2⟩)

end Kirchhoff.Weights.Domains.Radial
