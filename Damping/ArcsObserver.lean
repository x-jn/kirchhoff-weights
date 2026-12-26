module

public import Damping.ArcsSmooth
public import Damping.ArcsSample

@[expose] public section

/-!
# Smooth dependence of the actual stopped finite system

We carry an arbitrary observed column in addition to the physical
coordinates. The observed column is driven by the common coefficient
and makes no contribution to that coefficient. This also treats a zero
initial pair of the physical label whose transfer is being observed.
-/

noncomputable section

namespace Damping.Arcs

open Set Filter Kirchhoff
open Kirchhoff.Cascade.PassiveTransfer (Op Pair)
open scoped ContDiff Topology

variable {ι : Type*}

def observerField [Fintype ι] (β : ℝ) (ρ d : ι → ℝ) (R k : ℝ)
    (w : Modal.State ι × Pair) : Modal.State ι × Pair :=
  (motion ρ d (Modal.coeff β w.1) w.1, R * w.2.2,
    -R * Modal.coeff β w.1 * w.2.1 - 2 * (R*k) * w.2.2)

theorem observer_smooth [Fintype ι] (β : ℝ) (ρ d : ι → ℝ) (R k : ℝ) :
    ContDiff ℝ ∞ (observerField β ρ d R k) := by
  have hf : ContDiff ℝ ∞ (friction d) := by
    unfold friction
    fun_prop
  have hh := (Modal.contDiff_field β ρ ∞).add hf
  have hc : ContDiff ℝ ∞ (fun w : Modal.State ι × Pair => Modal.coeff β w.1) :=
    (Modal.contDiff_coeff β ∞).comp contDiff_fst
  exact (hh.comp contDiff_fst).prodMk
    ((contDiff_const.mul contDiff_snd.snd).prodMk
      (((contDiff_const.mul hc).mul contDiff_snd.fst).sub (contDiff_const.mul contDiff_snd.snd)))

def observed (I : Finset ι) (β T R k : ℝ) (z : Pair)
    (x v : ι → ℝ → ℝ) (t : ℝ) : Modal.State ↥I × Pair :=
  (sample I x v t, Oop k (curve I β T x) R t z)

variable {I A : Finset ι} {β H T r R k t s τ a σ m : ℝ}
  {W ρ d : ι → ℝ} {x v : ι → ℝ → ℝ}

theorem sample_coeff_beta (I : Finset ι) (x v : ι → ℝ → ℝ) (β t : ℝ) :
    Modal.coeff β (sample I x v t) = stiffness I β x t := by
  unfold Modal.coeff stiffness
  exact congrArg (β + ·) (Finset.sum_coe_sort I (fun i => x i t ^ 2))

theorem Bounded.observer (h : Bounded I β H T r W ρ d x v) (R k : ℝ) (z : Pair) :
    Solves (observerField β (onSet I ρ) (onSet I d) R k) (observed I β T R k z x v)
      (Icc 0 T) := by
  intro t ht
  have hf := h.signals.track t ht
  have hc := Oop.solves h.continuous (rfl : R*k = R*k) T z t ht
  have hu := hf.prodMk (hc.1.prodMk hc.2)
  refine hu.congr_deriv ?_
  simp only [observerField, observed, sample_coeff_beta, curve, extend_eq _ ht]


theorem Bounded.observer_bound (h : Bounded I β H T r W ρ d x v)
    (hk : 0 ≤ R*k) (z : Pair) (ht : t ∈ Icc 0 T) :
    ‖observed I β T R k z x v t‖ ≤ H + gain H T * ‖z‖ := by
  have hH := h.toWindow.pos.le
  have hg : 0 ≤ gain H T := factor_nonneg (hH.trans (ceiling_ge hH)) T
  rw [observed, Prod.norm_def]
  refine max_le ?_ ?_
  · refine le_trans ?_ (le_add_of_nonneg_right (mul_nonneg hg (norm_nonneg z)))
    apply Cascade.ShortArcs.state_le hH
    intro i
    have hh := h.amp_le i.property ht
    exact ⟨(le_amp_fst _ _).trans hh, (le_amp_snd _ _).trans hh⟩
  · have hh := h.curve_control.original h.continuous ht hk
    exact ((Oop k (curve I β T x) R t).le_opNorm z).trans
      ((mul_le_mul_of_nonneg_right hh (norm_nonneg _)).trans (le_add_of_nonneg_left hH))

theorem Bounded.observer_zero (h : Bounded I β H T r W ρ d x v)
    (R k : ℝ) (z : Pair) : observed I β T R k z x v 0 = (sample I x v 0, z) := by
  rw [observed, Oop.zero h.continuous]
  rfl

theorem Hit.derivAt {i : ι} (h : Hit T τ a σ m (ρ i) (x i) (v i) s)
    (hx : IsArc I β ρ d x v (Icc 0 T)) (hi : i ∈ I) :
    HasDerivAt (x i) (ρ i * v i s) s :=
  (hx _ h.mem _ hi).1.hasDerivAt (Icc_mem_nhds h.duration.1 h.duration.2)

variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
  {X V : Z → ι → ℝ → ℝ} {D : Z → ℝ} {p : Z} {i : ι}

structure LocalArc (I : Finset ι) (β H T r : ℝ) (W ρ d : ι → ℝ) (i : ι) (τ a σ m : ℝ)
    (X V : Z → ι → ℝ → ℝ) (D : Z → ℝ) (p : Z) : Prop where
  member : i ∈ I
  start : ContDiffAt ℝ ∞ (fun q => sample I (X q) (V q) 0) p
  nearby : ∀ᶠ q in 𝓝 p, Bounded I β H T r W ρ d (X q) (V q) ∧
    Hit T τ a σ m (ρ i) (X q i) (V q i) (D q)


theorem LocalArc.smooth (h : LocalArc I β H T r W ρ d i τ a σ m X V D p)
    (hk : 0 ≤ R*k) (z : Pair) :
    ContDiffAt ℝ ∞ D p ∧ ContDiffAt ℝ ∞
      (fun q => observed I β T R k z (X q) (V q) (D q)) p := by
  let g : Modal.State ↥I × Pair → ℝ := fun u => u.1.1 ⟨i, h.member⟩
  have hg : ContDiff ℝ ∞ g := by unfold g; fun_prop
  have hi : ContDiffAt ℝ ∞ (fun q => observed I β T R k z (X q) (V q) 0) p := by
    apply (h.start.prodMk (contDiffAt_const (c := z))).congr_of_eventuallyEq
    filter_upwards [h.nearby] with q hq
    exact hq.1.observer_zero R k z
  obtain ⟨hb, hc⟩ := h.nearby.self_of_nhds
  have hw : Ioo (τ-a) (τ+a) ⊆ Ioo (0:ℝ) T := Ioo_subset_Icc_self.trans hc.toGate.inside
  have hd := hc.derivAt hb.sol h.member
  refine smooth_stopped (R := H + gain H T * ‖z‖)
    (u := fun q => observed I β T R k z (X q) (V q))
    (observer_smooth β (onSet I ρ) (onSet I d) R k) hg hi hw ?_ hd
    (abs_pos.mp (hc.margin.trans_le hc.speed))
  filter_upwards [h.nearby] with q hq
  exact ⟨hq.1.observer R k z, fun _ ht => hq.1.observer_bound hk z ht, hq.2.arrival,
    hq.2.zero, fun _ ht => hq.2.unique _ (Ioo_subset_Icc_self ht)⟩

theorem LocalArc.duration (h : LocalArc I β H T r W ρ d i τ a σ m X V D p) :
    ContDiffAt ℝ ∞ D p := (h.smooth (R := 0) (k := 0) (by simp) 0).1

theorem LocalArc.output (h : LocalArc I β H T r W ρ d i τ a σ m X V D p)
    (ha : A ⊆ I) : ContDiffAt ℝ ∞ (fun q => sample A (X q) (V q) (D q)) p := by
  have hh : ContDiffAt ℝ ∞ (fun q => sample I (X q) (V q) (D q)) p :=
    (h.smooth (R := 0) (k := 0) (by simp) 0).2.fst
  exact (ContDiffAt.prodMk
    (contDiffAt_pi.mpr (fun j : A => contDiffAt_pi.mp hh.fst ⟨j.val, ha j.property⟩))
    (contDiffAt_pi.mpr (fun j : A => contDiffAt_pi.mp hh.snd ⟨j.val, ha j.property⟩)))


theorem from_columns (M : Op) :
    M = (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (M (1,0)) +
      (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (M (0,1)) := by
  apply ContinuousLinearMap.ext
  intro u
  change M u = u.1 • M (1,0) + u.2 • M (0,1)
  rw [← map_smul, ← map_smul, ← map_add]
  simp

theorem LocalArc.transfer (h : LocalArc I β H T r W ρ d i τ a σ m X V D p)
    (hk : 0 ≤ R*k) :
    ContDiffAt ℝ ∞ (fun q => Oop k (curve I β T (X q)) R (D q)) p := by
  let M : Z → Op := fun q => Oop k (curve I β T (X q)) R (D q)
  have hc (z : Pair) : ContDiffAt ℝ ∞ (fun q => M q z) p := (h.smooth hk z).2.snd
  have hh := ((contDiffAt_const (c := ContinuousLinearMap.fst ℝ ℝ ℝ)).smulRight
    (hc (1,0))).add ((contDiffAt_const (c := ContinuousLinearMap.snd ℝ ℝ ℝ)).smulRight
    (hc (0,1)))
  exact hh.congr_of_eventuallyEq (Eventually.of_forall fun q => from_columns (M q))

end Damping.Arcs
