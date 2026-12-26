module

public import Kirchhoff.Cascade.MarkedFrames
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# A weighted Green estimate at a hyperbolic marked section

The unstable and stable coordinates are the two columns of the same
marked frame as in the section inverse. A maximum principle for a positive
weight with controlled adjacent ratios gives estimates independent of the
number of returns, even with a small homogeneous error on every step.
-/

noncomputable section

namespace Kirchhoff.Gevrey.Stationary

open Kirchhoff.Cascade Cascade.MarkedFrames Cascade.Directions Real Finset

variable {q r : ℝ} {m : ℕ}

/-- The positive envelope may increase or decrease at each edge. -/
structure Weight (q : ℝ) (m : ℕ) (g : ℕ → ℝ) : Prop where
  pos : ∀ t ≤ m, 0 < g t
  forward : ∀ t < m, q * g t ≤ g (t+1)
  backward : ∀ t < m, q * g (t+1) ≤ g t

/-- The weighted estimate in physical coordinates. The endpoints are
included, so it also applies to an interval of one increment. -/
structure Green (A : PairOp) (ν θ K : ℝ) : Prop where
  exponent : 0 < ν
  tolerance : 0 < θ
  constant : 1 ≤ K
  bound : ∀ {m : ℕ} {v : ℕ → Pair} {g : ℕ → ℝ} {C : ℝ},
    Weight (exp (-ν)) m g → 0 ≤ C →
    ‖v 0‖ ≤ C*g 0 → ‖v m‖ ≤ C*g m →
    (∀ t < m, ‖v (t+1) - A (v t)‖ ≤ θ * ‖v t‖ + C * (g t + g (t+1))) →
    ∀ t ≤ m, ‖v t‖ ≤ K * C * g t

private theorem coords (p : Pair) : |p.1| ≤ ‖p‖ ∧ |p.2| ≤ ‖p‖ := by
  simp only [Prod.norm_def, Real.norm_eq_abs]
  exact ⟨le_max_left _ _, le_max_right _ _⟩

/-- The two-sided maximum principle. The error can depend on the
sequence. Only its pointwise upper bound is used. -/
theorem maximum {g : ℕ → ℝ} (hw : Weight q m g)
    (hr : 0 ≤ r) (hrq : r < q) (hq : q ≤ 1)
    {p : ℕ → Pair} {e : ℕ → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (h₀ : ‖p 0‖ ≤ B*g 0) (hm : ‖p m‖ ≤ B*g m)
    (hs : ∀ t < m, |(p (t+1)).2| ≤ r * |(p t).2| + e t)
    (hu : ∀ t < m, |(p t).1| ≤ r * |(p (t+1)).1| + e t)
    (he : ∀ t < m, e t ≤ (q-r)/4 * ‖p t‖ + (q-r)/4 * B * (g t + g (t+1))) :
    ∀ t ≤ m, ‖p t‖ ≤ B*g t := by
  have hq₀ := hr.trans_lt hrq
  have hgap := sub_pos.mpr hrq
  obtain ⟨i,hi,hmax⟩ := exists_max_image (range (m+1)) (fun t => ‖p t‖ / g t)
    ⟨0, by simp⟩
  have him : i ≤ m := Nat.le_of_lt_succ (mem_range.mp hi)
  have hgi := hw.pos i him
  let H := ‖p i‖ / g i
  have heq : H * g i = ‖p i‖ := div_mul_cancel₀ _ hgi.ne'
  have hall (t : ℕ) (ht : t ≤ m) : ‖p t‖ ≤ H * g t :=
    (div_le_iff₀ (hw.pos t ht)).mp (hmax t (mem_range.mpr (Nat.lt_succ_of_le ht)))
  suffices hh : H ≤ B from fun t ht =>
    (hall t ht).trans (mul_le_mul_of_nonneg_right hh (hw.pos t ht).le)
  by_contra! hbig
  have Hpos := hB.trans_lt hbig
  have hbig' : B*g i < ‖p i‖ := by rw [← heq]; exact mul_lt_mul_of_pos_right hbig hgi
  have hip : 0 < ‖p i‖ := lt_of_le_of_lt (mul_nonneg hB hgi.le) hbig'
  have hleft : i ≠ 0 := fun h => hbig'.not_ge (h.symm ▸ h₀)
  have hright : i < m :=
    lt_of_le_of_ne him (fun h => hbig'.not_ge (h.symm ▸ hm))
  have bound (j : ℕ) (hj : j ≤ m) (hji : q*g j ≤ g i) :
      q * ‖p j‖ ≤ ‖p i‖ ∧ q*(B*g j) ≤ ‖p i‖ := by
    have h' : q * (H * g j) ≤ ‖p i‖ := calc
      _ = H * (q * g j) := by ring
      _ ≤ H * g i := mul_le_mul_of_nonneg_left hji Hpos.le
      _ = _ := heq
    exact ⟨(mul_le_mul_of_nonneg_left (hall j hj) hq₀.le).trans h',
      (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hbig.le (hw.pos j hj).le) hq₀.le).trans h'⟩
  have hcenter : q * g i ≤ g i := mul_le_of_le_one_left hgi.le hq
  have strict (j : ℕ) (hj : j < m) (h₁ : q*g j ≤ g i) (h₂ : q*g (j+1) ≤ g i)
      (z : ℝ) (hz : q*z ≤ ‖p i‖) : r * z + e j < ‖p i‖ := by
    obtain ⟨hx,hx'⟩ := bound j hj.le h₁
    have hy := (bound (j+1) hj h₂).2
    have est := mul_le_mul_of_nonneg_left (he j hj) hq₀.le
    have hz' := mul_le_mul_of_nonneg_left hz hr
    have hx₁ := mul_le_mul_of_nonneg_left hx hgap.le
    have hx₂ := mul_le_mul_of_nonneg_left hx' hgap.le
    have hy' := mul_le_mul_of_nonneg_left hy hgap.le
    apply lt_of_mul_lt_mul_left _ hq₀.le
    linarith only [est, hz', hx₁, hx₂, hy', mul_pos hgap hip]
  rcases le_total |(p i).1| |(p i).2| with hi'|hi'
  · obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hleft
    have hj : j < m := by omega
    have h₁ := hw.forward j hj
    have hz := (mul_le_mul_of_nonneg_left (coords (p j)).2 hq₀.le).trans
      (bound j hj.le h₁).1
    apply (strict j hj h₁ hcenter _ hz).not_ge
    simpa only [Prod.norm_def, Real.norm_eq_abs, max_eq_right hi'] using hs j hj
  · have h₂ := hw.backward i hright
    have hz := (mul_le_mul_of_nonneg_left (coords (p (i+1))).1 hq₀.le).trans
      (bound (i+1) hright h₂).1
    apply (strict i hright hcenter h₂ _ hz).not_ge
    simpa only [Prod.norm_def, Real.norm_eq_abs, max_eq_left hi'] using hu i hright

variable {A : PairOp} {ν θ K L : ℝ}

/-- Diagonalization in the physical coordinates of the actual
derivative. Its two eigenvalues need not be reciprocal. -/
def Splitting (A : PairOp) (F : Pair ≃L[ℝ] Pair) (r : ℝ) : Prop :=
  ∃ b c : ℝ, 1 ≤ |b| ∧ |b⁻¹| ≤ r ∧ |c| ≤ r ∧ ∀ z : Pair, A (F z) = F (b*z.1,c*z.2)

theorem Splitting.coordinate {F : Pair ≃L[ℝ] Pair} (ha : Splitting A F r) (x y : Pair) :
    let p := F.symm x
    let p' := F.symm y
    let e := ‖F.symm (y - A x)‖
    |p'.2| ≤ r * |p.2| + e ∧ |p.1| ≤ r * |p'.1| + e := by
  intro p p' e
  obtain ⟨b,c,hb,hr,hc,hd⟩ := ha
  have hb₀ := zero_lt_one.trans_le hb
  have hdiag : F.symm (A x) = (b * p.1, c * p.2) := by
    have h := hd p
    rw [show F p = x from F.apply_symm_apply x] at h
    rw [h, ContinuousLinearEquiv.symm_apply_apply]
  have h₁ : |p'.1 - b*p.1| ≤ e := by
    unfold e
    rw [map_sub, hdiag]
    exact (coords (p' - (b * p.1, c * p.2))).1
  have h₂ : |p'.2 - c*p.2| ≤ e := by
    unfold e
    rw [map_sub, hdiag]
    exact (coords (p' - (b * p.1, c * p.2))).2
  constructor
  · have h := (abs_sub_abs_le_abs_sub p'.2 (c*p.2)).trans h₂
    rw [abs_mul] at h
    linarith only [h, mul_le_mul_of_nonneg_right hc (abs_nonneg p.2)]
  · rw [abs_sub_comm] at h₁
    have h := (abs_sub_abs_le_abs_sub (b*p.1) p'.1).trans h₁
    rw [abs_mul] at h
    apply le_trans _ (add_le_add_left (mul_le_mul_of_nonneg_right hr (abs_nonneg p'.1)) e)
    rw [abs_inv]
    apply (mul_le_mul_iff_right₀ hb₀).mp
    rw [mul_add, ← mul_assoc, mul_inv_cancel₀ hb₀.ne', one_mul]
    linarith only [h, le_mul_of_one_le_left (show 0 ≤ e from norm_nonneg _) hb]

theorem split_block (ha : Block A) :
    Splitting A (markFrame A) |(axes A).b⁻¹| :=
  ⟨_,_,ha.fits.1.le,le_rfl,le_rfl,ha.diagonal⟩

/-- Quantitative constants from a common frame bound and a spectral gap. -/
theorem Splitting.green {F : Pair ≃L[ℝ] Pair} (ha : Splitting A F r) (hν : 0 < ν)
    (hr : 0 ≤ r) (hgap : r < exp (-ν)) (hL : 1 ≤ L)
    (hF : ∀ z, ‖F z‖ ≤ L * ‖z‖)
    (hG : ∀ z, ‖F.symm z‖ ≤ L * ‖z‖) :
    Green A ν ((exp (-ν)-r)/4/L/L) (L*(4*L/(exp (-ν)-r))) := by
  let q := exp (-ν)
  have hq : q ≤ 1 := exp_le_one_iff.mpr (neg_nonpos.mpr hν.le)
  have hq' : r < q := hgap
  have hd := sub_pos.mpr hq'
  have hL' := zero_lt_one.trans_le hL
  let B := 4*L/(q-r)
  have hBL : L ≤ B := by
    apply (le_div_iff₀ hd).mpr
    have hd' : q-r ≤ 4 := by linarith only [hr,hq]
    exact (mul_le_mul_of_nonneg_left hd' hL'.le).trans_eq (mul_comm _ _)
  have hb := hL.trans hBL
  change Green A ν ((q-r)/4/L/L) (L*B)
  refine ⟨hν, by positivity, one_le_mul_of_one_le_of_one_le hL hb, ?_⟩
  intro m v g C hw hC h₀ hm he
  let p (t : ℕ) := F.symm (v t)
  let e (t : ℕ) := ‖F.symm (v (t+1) - A (v t))‖
  have hv (t : ℕ) : ‖v t‖ ≤ L * ‖p t‖ := by
    simpa only [p, ContinuousLinearEquiv.apply_symm_apply] using hF (p t)
  have boundary (t : ℕ) (ht' : ‖v t‖ ≤ C*g t) :
      ‖p t‖ ≤ B*C*g t := by
    rw [mul_assoc]
    exact (hG _).trans (mul_le_mul hBL ht' (norm_nonneg _) (hL'.le.trans hBL))
  have step (t : ℕ) (ht : t < m) :
      e t ≤ (q-r)/4 * ‖p t‖ + (q-r)/4 * (B*C) * (g t + g (t+1)) := by
    apply (hG _).trans
    apply (mul_le_mul_of_nonneg_left (he t ht) hL'.le).trans
    apply (mul_le_mul_of_nonneg_left (add_le_add_left
      (mul_le_mul_of_nonneg_left (hv t) (show 0 ≤ (q-r)/4/L/L by positivity)) _)
      hL'.le).trans
    unfold B
    apply le_of_eq
    field_simp
  have hbound := maximum (p := p) (e := e) hw hr hq' hq (mul_nonneg (hL'.le.trans hBL) hC)
    (boundary 0 h₀) (boundary m hm)
    (fun _ _ => (ha.coordinate _ _).1)
    (fun _ _ => (ha.coordinate _ _).2) step
  intro t ht
  apply (hv t).trans
  apply (mul_le_mul_of_nonneg_left (hbound t ht) hL'.le).trans_eq
  ring

/-- Quantitative constants from the physical change of basis. -/
theorem green_of_frame (ha : Block A) (hν : 0 < ν)
    (hgap : |(axes A).b⁻¹| < exp (-ν)) (hL : 1 ≤ L)
    (hF : ∀ z, ‖markFrame A z‖ ≤ L * ‖z‖)
    (hG : ∀ z, ‖(markFrame A).symm z‖ ≤ L * ‖z‖) :
    Green A ν ((exp (-ν) - |(axes A).b⁻¹|)/4/L/L)
      (L * (4*L/(exp (-ν)-|(axes A).b⁻¹|))) :=
  (split_block ha).green hν (abs_nonneg _) hgap hL hF hG

/-- The frame changes are bounded in both directions with one fixed constant. -/
def frameBound (A : PairOp) : ℝ :=
  max 1 (max ‖(markFrame A).toContinuousLinearMap‖
    ‖(markFrame A).symm.toContinuousLinearMap‖)

theorem one_le_frameBound (A : PairOp) : 1 ≤ frameBound A := le_max_left _ _

theorem forward_bound (A : PairOp) (x : Pair) :
    ‖markFrame A x‖ ≤ frameBound A * ‖x‖ :=
  ((markFrame A).toContinuousLinearMap.le_opNorm x).trans
    (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) (norm_nonneg _))

theorem inverse_bound (A : PairOp) (x : Pair) :
    ‖(markFrame A).symm x‖ ≤ frameBound A * ‖x‖ :=
  ((markFrame A).symm.toContinuousLinearMap.le_opNorm x).trans
    (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) (norm_nonneg _))

theorem block_gap (ha : Block A) : |(axes A).b⁻¹| < 1 := by
  rw [abs_inv]
  exact inv_lt_one_of_one_lt₀ ha.fits.1

/-- The fixed-point equation of the internal block controls an artificial
endpoint if one more stationary return is available. -/
theorem displacement (ha : Block A) (x : Pair) :
    ‖x‖ ≤ frameBound A ^ 2 / (1-|(axes A).b⁻¹|) * ‖x - A x‖ := by
  let r := |(axes A).b⁻¹|
  let p := (markFrame A).symm x
  have h : (1-r)*‖p‖ ≤ ‖(markFrame A).symm (x - A x)‖ := by
    obtain ⟨hs, hu⟩ := (split_block ha).coordinate x x
    change |p.2| ≤ r*|p.2| + _ at hs
    change |p.1| ≤ r*|p.1| + _ at hu
    rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
    rcases le_total |p.1| |p.2| with h|h
    · rw [max_eq_right h]; linarith only [hs]
    · rw [max_eq_left h]; linarith only [hu]
  have hL := zero_lt_one.trans_le (one_le_frameBound A)
  have h' : ‖x‖ ≤ frameBound A * ‖p‖ := by
    simpa only [p, ContinuousLinearEquiv.apply_symm_apply] using forward_bound A p
  rw [div_mul_eq_mul_div, le_div_iff₀ (sub_pos.mpr (block_gap ha))]
  apply (mul_le_mul_of_nonneg_right h' (sub_pos.mpr (block_gap ha)).le).trans
  have h'' := mul_le_mul_of_nonneg_left (h.trans (inverse_bound A _)) hL.le
  unfold r at h''
  linarith only [h'']

/-- One choice of exponent and constants works for all finite lengths and
every physical perturbation within the indicated tolerance. -/
theorem exists_green (ha : Block A) {α : ℝ} (hα : 0 < α) :
    ∃ ν θ K : ℝ, ν ≤ α ∧ Green A ν θ K := by
  let r := |(axes A).b⁻¹|
  let q := (r+1)/2
  have hr : 0 ≤ r := abs_nonneg _
  have hr' : r < 1 := block_gap ha
  have hq₀ : 0 < q := by unfold q; positivity
  have hq₁ : q < 1 := by unfold q; linarith only [hr']
  let ν := min α (-log q)
  have hν : 0 < ν := lt_min hα (neg_pos.mpr (log_neg hq₀ hq₁))
  have hgap : r < exp (-ν) := calc
    r < q := by unfold q; linarith only [hr']
    _ = exp (log q) := (exp_log hq₀).symm
    _ ≤ exp (-ν) := exp_le_exp.mpr (by
      have h : ν ≤ -log q := min_le_right _ _
      linarith only [h])
  exact ⟨ν, _, _, min_le_left _ _, green_of_frame ha hν hgap
    (one_le_frameBound A) (forward_bound A) (inverse_bound A)⟩

theorem Green.weaken (h : Green A ν θ K) {ν' θ' K' : ℝ}
    (hν : 0 < ν') (hθ : 0 < θ') (hv : ν' ≤ ν) (ht : θ' ≤ θ) (hk : K ≤ K') :
    Green A ν' θ' K' := by
  refine ⟨hν, hθ, h.constant.trans hk, ?_⟩
  intro n v g C hw hC h₀ hn he t htn
  have hex := exp_le_exp.mpr (neg_le_neg hv)
  have hw' : Weight (exp (-ν)) n g := by
    refine ⟨hw.pos, fun i hi => ?_, fun i hi => ?_⟩
    · exact (mul_le_mul_of_nonneg_right hex (hw.pos i hi.le).le).trans (hw.forward i hi)
    · exact (mul_le_mul_of_nonneg_right hex (hw.pos (i+1) hi).le).trans (hw.backward i hi)
  refine (h.bound hw' hC h₀ hn (fun i hi => (he i hi).trans ?_) t htn).trans ?_
  · exact add_le_add_left (mul_le_mul_of_nonneg_right ht (norm_nonneg _)) _
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hk hC) (hw.pos t htn).le

/-- All marked internal blocks in a finite family share constants. -/
theorem uniform {ι : Type*} [Finite ι] (F : ι → PairOp) (hF : ∀ i, Block (F i))
    {α : ℝ} (hα : 0 < α) :
    ∃ ν θ K : ℝ, 0 < ν ∧ ν ≤ α ∧ 0 < θ ∧ 1 ≤ K ∧ ∀ i, Green (F i) ν θ K := by
  classical
  let _ := Fintype.ofFinite ι
  suffices hall : ∀ s : Finset ι, ∃ ν θ K : ℝ,
      0 < ν ∧ ν ≤ α ∧ 0 < θ ∧ 1 ≤ K ∧ ∀ i ∈ s, Green (F i) ν θ K by
    obtain ⟨ν,θ,K,hν,hv,hθ,hK,h⟩ := hall univ
    exact ⟨ν,θ,K,hν,hv,hθ,hK,fun i => h i (mem_univ i)⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨α,1,1,hα,le_rfl,one_pos,le_rfl,by simp⟩
  | @insert a s _ ih =>
    obtain ⟨ν,θ,K,hν,hv,hθ,hK,h⟩ := ih
    obtain ⟨ν',θ',K',_,ha⟩ := exists_green (hF a) hα
    have hv' := lt_min hν ha.exponent
    have ht' := lt_min hθ ha.tolerance
    refine ⟨min ν ν',min θ θ',max K K',hv',(min_le_left _ _).trans hv,ht',
      hK.trans (le_max_left _ _),?_⟩
    intro i hi
    rcases mem_insert.mp hi with rfl|hi
    · exact ha.weaken hv' ht' (min_le_right _ _) (min_le_right _ _) (le_max_right _ _)
    · exact (h i hi).weaken hv' ht' (min_le_left _ _) (min_le_left _ _) (le_max_left _ _)

end Kirchhoff.Gevrey.Stationary
