module

public import Kirchhoff.Dynamics.Flow
public import Mathlib.Algebra.Field.Periodic
public import Mathlib.Analysis.Calculus.LocalExtr.Rolle
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.LinearAlgebra.AffineSpace.Ordered

@[expose] public section

/-!
# A marked crossing and its energy section

For a nonzero periodic oscillator with a positive coefficient, a point of
maximal velocity has zero displacement and positive velocity. This selects
the orientation of the full physical return. Section coordinates omit the
whole marked pair and recover its velocity using the positive square root.
-/

noncomputable section

open Set Filter
open scoped ContDiff Nat Topology

namespace Kirchhoff.Modal

variable {ι : Type*} [Fintype ι] {β P E : ℝ} {h : ι → ℝ} {z : State ι} {i : ι}

/-- A differentiable transverse zero with positive velocity changes sign. -/
theorem sign_change {x : ℝ → ℝ} {t d : ℝ} (hx : HasDerivAt x d t)
    (hz : x t = 0) (hd : 0 < d) :
    (∀ᶠ s in 𝓝[<] t, x s < 0) ∧ (∀ᶠ s in 𝓝[>] t, 0 < x s) := by
  have hs := hx.tendsto_slope.eventually (lt_mem_nhds hd)
  constructor
  · filter_upwards [hs.filter_mono (nhdsLT_le_nhdsNE t), self_mem_nhdsWithin] with s hst hlt
    exact neg_of_slope_pos hlt hst hz
  · filter_upwards [hs.filter_mono (nhdsGT_le_nhdsNE t), self_mem_nhdsWithin] with s hst hgt
    exact pos_of_slope_pos hgt hst hz

/-- A complete period of the physical flow gives a positive-velocity
zero of every nonzero positive-frequency mode. The derivative at that
zero is positive even when the zero occurs at an endpoint of the period. -/
theorem exists_mark_of_period (hβ : 0 < β) (hi : 0 < h i) (hP : 0 < P)
    (hp : flow β h z P = z) (hz : ¬ (z.1 i = 0 ∧ z.2 i = 0)) :
    ∃ t ∈ Ico 0 P, (flow β h z t).1 i = 0 ∧ 0 < (flow β h z t).2 i := by
  let x := fun t => (flow β h z t).1 i
  let v := fun t => (flow β h z t).2 i
  have hx (t : ℝ) : HasDerivAt x (h i * v t) t :=
    (hasDerivAt_field_iff.mp (hasDerivAt_flow β h z t)).1 i
  have hv (t : ℝ) : HasDerivAt v (-h i * coeff β (flow β h z t) * x t) t :=
    (hasDerivAt_field_iff.mp (hasDerivAt_flow β h z t)).2 i
  have per : Function.Periodic v P := by
    intro t
    simp only [v, add_comm t P, flow_add β h z P, hp]
  obtain ⟨r, _, hr⟩ := exists_hasDerivAt_eq_zero (f := x) (f' := fun t => h i * v t)
    hP (HasDerivAt.continuousOn fun t _ => hx t)
    (by simp [x, hp]) (fun t _ => hx t)
  have hvr : v r = 0 := (mul_eq_zero.mp hr).resolve_left hi.ne'
  obtain ⟨s, _, hs⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hP.le)
    (HasDerivAt.continuousOn fun t _ => hv t)
  obtain ⟨t, ht, hst⟩ := per.exists_mem_Ico₀ hP s
  have hmax (u : ℝ) : v u ≤ v t := by
    obtain ⟨q, hq, huq⟩ := per.exists_mem_Ico₀ hP u
    rw [huq, ← hst]
    exact hs (Ico_subset_Icc_self hq)
  have hloc : IsLocalMax v t := Eventually.of_forall hmax
  have hc : 0 < coeff β (flow β h z t) :=
    add_pos_of_pos_of_nonneg hβ (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hxt : x t = 0 := (mul_eq_zero.mp (hloc.hasDerivAt_eq_zero (hv t))).resolve_left
    (mul_ne_zero (neg_ne_zero.mpr hi.ne') hc.ne')
  refine ⟨t, ht, hxt, lt_of_le_of_ne ?_ ?_⟩
  · exact hvr ▸ hmax r
  · exact fun h0 => hz ((flow_pair_zero_iff β h z i t).mp ⟨hxt, h0.symm⟩)

/-- Transversality and sign change at the section, independently of
the phase chosen to parametrize the periodic solution. -/
theorem crosses_at_mark (hi : 0 < h i) {t : ℝ}
    (hx : (flow β h z t).1 i = 0) (hv : 0 < (flow β h z t).2 i) :
    0 < deriv (fun s => (flow β h z s).1 i) t ∧
    (∀ᶠ s in 𝓝[<] t, (flow β h z s).1 i < 0) ∧
    (∀ᶠ s in 𝓝[>] t, 0 < (flow β h z s).1 i) := by
  have hd := (hasDerivAt_field_iff.mp (hasDerivAt_flow β h z t)).1 i
  exact ⟨hd.deriv.symm ▸ mul_pos hi hv, sign_change hd hx (mul_pos hi hv)⟩

namespace Mark

open Finset

/-- The section uses a padded array. The entry at the omitted index is ignored. -/
abbrev Chart (ι : Type*) := ι → ℝ × ℝ

variable [DecidableEq ι]

/-- Squared velocity available for the missing oscillator. B and G are
constant offsets throughout the evolution. Set both to zero in a reference arc. -/
def margin (β E B G : ℝ) (r : ι) (y : Chart ι) : ℝ :=
  let X := (∑ i ∈ univ.erase r, (y i).1 ^ 2) - B
  E + G - (∑ i ∈ univ.erase r, (y i).2 ^ 2) - β * X - X ^ 2 / 2

/-- Recover a physical point on the section at positive velocity. -/
def restore (β E B G : ℝ) (r : ι) (y : Chart ι) : State ι :=
  (fun i => if i = r then 0 else (y i).1,
   fun i => if i = r then Real.sqrt (margin β E B G r y) else (y i).2)

variable {B G : ℝ} {r : ι} {y : Chart ι}

section Smooth

variable {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] {a : A}
  {b e d g : A → ℝ} {w : A → Chart ι} {n : WithTop ℕ∞}

/-- Smooth dependence on all inputs, including the two offsets. -/
theorem contDiffAt_margin (r : ι)
    (hb : ContDiffAt ℝ n b a) (he : ContDiffAt ℝ n e a)
    (hd : ContDiffAt ℝ n d a) (hg : ContDiffAt ℝ n g a)
    (hw : ContDiffAt ℝ n w a) :
    ContDiffAt ℝ n (fun x => margin (b x) (e x) (d x) (g x) r (w x)) a := by
  unfold margin
  fun_prop

theorem contDiffAt_restore (hb : ContDiffAt ℝ n b a) (he : ContDiffAt ℝ n e a)
    (hd : ContDiffAt ℝ n d a) (hg : ContDiffAt ℝ n g a)
    (hw : ContDiffAt ℝ n w a) (hm : 0 < margin (b a) (e a) (d a) (g a) r (w a)) :
    ContDiffAt ℝ n (fun x => restore (b x) (e x) (d x) (g x) r (w x)) a := by
  have hv := (contDiffAt_margin r hb he hd hg hw).sqrt hm.ne'
  unfold restore
  apply ContDiffAt.prodMk <;> apply contDiffAt_pi.mpr <;> intro i
  · by_cases hi : i = r <;> simp only [hi, ↓reduceIte] <;> fun_prop
  · by_cases hi : i = r
    · simpa only [hi, ↓reduceIte] using hv
    · simp only [hi, ↓reduceIte]
      fun_prop

end Smooth

/-- A uniform lower bound on the unperturbed velocity is enough to
control the change of the positive square root linearly in the
squared-velocity error. -/
theorem velocity_perturbation {m m' η ε : ℝ}
    (hη : 0 < η) (hm : η ^ 2 ≤ m) (hε : ε ≤ η ^ 2 / 2)
    (hmm : |m' - m| ≤ ε) :
    η / 2 < Real.sqrt m' ∧ |Real.sqrt m' - Real.sqrt m| ≤ ε / η := by
  have hm₀ := (sq_nonneg η).trans hm
  have hm₁ : 0 < m' := by
    linarith [(abs_le.mp hmm).1, sq_pos_of_pos hη]
  have hv : η ≤ Real.sqrt m := (Real.le_sqrt hη.le hm₀).mpr hm
  have hv' : η / 2 < Real.sqrt m' := by
    apply (Real.lt_sqrt (by positivity : 0 ≤ η / 2)).mpr
    nlinarith [(abs_le.mp hmm).1]
  refine ⟨hv', (le_div_iff₀ hη).mpr ?_⟩
  calc
    _ ≤ |Real.sqrt m' - Real.sqrt m| * (Real.sqrt m' + Real.sqrt m) :=
      mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
    _ = |m' - m| := by
      rw [← abs_of_nonneg (show 0 ≤ Real.sqrt m' + Real.sqrt m by positivity),
        ← abs_mul, mul_comm, ← sq_sub_sq, Real.sq_sqrt hm₁.le, Real.sq_sqrt hm₀]
    _ ≤ ε := hmm

/-- Strict margin persists on a neighbourhood of each marked arc. -/
theorem eventually_velocity_lower (hm : 0 < margin β E B G r y) :
    ∀ᶠ y' in 𝓝 y, Real.sqrt (margin β E B G r y) / 2 <
      (restore β E B G r y').2 r := by
  have hc : ContinuousAt (fun w => Real.sqrt (margin β E B G r w)) y := by
    unfold margin
    fun_prop
  simpa only [restore, ↓reduceIte] using hc.eventually (lt_mem_nhds
    (half_lt_self (Real.sqrt_pos.mpr hm)))

/-- Actual section coordinates, with both entries of the marked mode removed. -/
abbrev Coords (r : ι) := {i // i ≠ r} → ℝ × ℝ

/-- Padding only serves to use the same formula as a trial node. -/
def pad (r : ι) (q : Coords r) : Chart ι :=
  fun i => if hi : i ≠ r then q ⟨i, hi⟩ else 0

/-- Read the unmarked pairs of a physical state. -/
def read (r : ι) (z : State ι) : Coords r :=
  fun j => (z.1 j.val, z.2 j.val)

/-- Squared velocity as a function of the independent coordinates. -/
def rad (β E : ℝ) (r : ι) (q : Coords r) := margin β E 0 0 r (pad r q)

/-- Parametrization of the positive section. -/
def lift (β E : ℝ) (r : ι) (q : Coords r) := restore β E 0 0 r (pad r q)

/-- Smooth chart domain in twice the number of unmarked dimensions. -/
def domain (β E : ℝ) (r : ι) : Set (Coords r) := {q | 0 < rad β E r q}

/-- Energy section in the physical phase space. -/
def sectionSet (β E : ℝ) (r : ι) : Set (State ι) :=
  {z | z.1 r = 0 ∧ 0 < z.2 r ∧ energy β z = E}

omit [Fintype ι] in
@[simp] theorem pad_apply (r : ι) (q : Coords r) (j : {i // i ≠ r}) :
    pad r q j = q j := by simp [pad, j.property]

theorem contDiff_pad (r : ι) (n : WithTop ℕ∞) : ContDiff ℝ n (pad r) := by
  apply contDiff_pi.mpr
  intro i
  by_cases hi : i = r <;> simp [pad, hi] <;> fun_prop

theorem contDiff_read (r : ι) (n : WithTop ℕ∞) : ContDiff ℝ n (read r) := by
  unfold read
  fun_prop

theorem contDiff_rad (β E : ℝ) (r : ι) (n : WithTop ℕ∞) :
    ContDiff ℝ n (rad β E r) := by
  apply contDiff_iff_contDiffAt.mpr
  intro q
  exact contDiffAt_margin r (contDiffAt_const (c := β)) (contDiffAt_const (c := E))
    (contDiffAt_const (c := 0)) (contDiffAt_const (c := 0)) (contDiff_pad r n).contDiffAt

theorem isOpen_domain (β E : ℝ) (r : ι) : IsOpen (domain β E r) :=
  isOpen_lt continuous_const (contDiff_rad β E r 1).continuous

theorem contDiffAt_lift (n : WithTop ℕ∞) {q : Coords r} (hq : q ∈ domain β E r) :
    ContDiffAt ℝ n (lift β E r) q :=
  contDiffAt_restore (r := r) (contDiffAt_const (c := β)) (contDiffAt_const (c := E))
    (contDiffAt_const (c := 0)) (contDiffAt_const (c := 0)) (contDiff_pad r n).contDiffAt hq

theorem contDiffOn_lift (β E : ℝ) (r : ι) (n : WithTop ℕ∞) :
    ContDiffOn ℝ n (lift β E r) (domain β E r) :=
  fun _ hq => (contDiffAt_lift n hq).contDiffWithinAt

@[simp] theorem read_lift (β E : ℝ) (r : ι) (q : Coords r) :
    read r (lift β E r q) = q := by
  funext j
  simp [read, lift, restore, j.property]

@[simp] theorem lift_x (β E : ℝ) (r : ι) (q : Coords r) :
    (lift β E r q).1 r = 0 := by simp [lift, restore]

@[simp] theorem lift_v (β E : ℝ) (r : ι) (q : Coords r) :
    (lift β E r q).2 r = Real.sqrt (rad β E r q) := by simp [lift, restore, rad]

/-- Off the energy surface the exact defect is retained. -/
theorem rad_read (β E : ℝ) (hx : z.1 r = 0) :
    rad β E r (read r z) = E - energy β z + z.2 r ^ 2 := by
  have hX : (∑ i ∈ univ.erase r, (pad r (read r z) i).1 ^ 2) = ∑ i, z.1 i ^ 2 := by
    rw [← sum_erase_add _ _ (mem_univ r), hx, zero_pow (by decide : 2 ≠ 0), add_zero]
    apply sum_congr rfl
    intro i hi
    simp [pad, read, (mem_erase.mp hi).1]
  have hV : (∑ i ∈ univ.erase r, (pad r (read r z) i).2 ^ 2) + z.2 r ^ 2 =
      ∑ i, z.2 i ^ 2 := by
    rw [← sum_erase_add _ _ (mem_univ r)]
    refine congrArg (· + z.2 r ^ 2) (sum_congr rfl ?_)
    intro i hi
    simp [pad, read, (mem_erase.mp hi).1]
  unfold rad margin energy
  rw [hX, ← hV]
  ring

theorem lift_mem_section {q : Coords r} (hq : q ∈ domain β E r) :
    lift β E r q ∈ sectionSet β E r := by
  have hm : 0 < rad β E r q := hq
  refine ⟨lift_x .., by rw [lift_v]; exact Real.sqrt_pos.mpr hm, ?_⟩
  have h := rad_read β E (lift_x β E r q)
  rw [read_lift, lift_v, Real.sq_sqrt hm.le] at h
  linarith

theorem read_mem_domain (hz : z ∈ sectionSet β E r) : read r z ∈ domain β E r := by
  change 0 < rad β E r (read r z)
  rw [rad_read β E hz.1, hz.2.2, sub_self, zero_add]
  exact sq_pos_of_pos hz.2.1

theorem lift_read (hz : z ∈ sectionSet β E r) : lift β E r (read r z) = z := by
  ext j <;> by_cases hj : j = r
  · subst j
    exact (lift_x ..).trans hz.1.symm
  · simp [lift, restore, pad, read, hj]
  · subst j
    rw [lift_v, rad_read β E hz.1, hz.2.2, sub_self, zero_add, Real.sqrt_sq hz.2.1.le]
  · simp [lift, restore, pad, read, hj]

/-- The positive section is parametrized by an open set of exactly the
unmarked pairs, with no redundant coordinates. The two ambient maps
are smooth by `contDiffAt_lift` and `contDiff_read`. -/
def chart (β E : ℝ) (r : ι) : domain β E r ≃ₜ sectionSet β E r where
  toFun q := ⟨lift β E r q, lift_mem_section q.property⟩
  invFun z := ⟨read r z, read_mem_domain z.property⟩
  left_inv q := Subtype.ext (read_lift β E r q)
  right_inv z := Subtype.ext (lift_read z.property)
  continuous_toFun := ((contDiffOn_lift β E r 1).continuousOn.domRestrict).subtype_mk _
  continuous_invFun :=
    ((contDiff_read r 1).continuous.comp continuous_subtypeVal).subtype_mk _

/-- The parametrization has injective derivative. Its left inverse
simply reads off the variations of the unmarked pairs. -/
theorem fderiv_read_lift {q : Coords r} (hq : q ∈ domain β E r) :
    (fderiv ℝ (read r) (lift β E r q)).comp (fderiv ℝ (lift β E r) q) =
      ContinuousLinearMap.id ℝ (Coords r) := by
  rw [← fderiv_comp q ((contDiff_read r 1).differentiable one_ne_zero _)
    ((contDiffAt_lift 1 hq).differentiableAt one_ne_zero),
    show read r ∘ lift β E r = id from funext (read_lift β E r), fderiv_id]

theorem injective_fderiv_lift {q : Coords r} (hq : q ∈ domain β E r) :
    Function.Injective (fderiv ℝ (lift β E r) q) := by
  have H : Function.LeftInverse (fderiv ℝ (read r) (lift β E r q))
      (fderiv ℝ (lift β E r) q) := fun v => DFunLike.congr_fun (fderiv_read_lift hq) v
  exact H.injective

/-- On a compact family of marked arcs there is one velocity margin.
The same lower bound applies to every member of the family. -/
theorem uniform_margin {S : Set (Coords r)} (hc : IsCompact S) (hs : S ⊆ domain β E r) :
    ∃ η : ℝ, 0 < η ∧ ∀ q ∈ S, η ^ 2 ≤ rad β E r q := by
  rcases S.eq_empty_or_nonempty with h | h
  · exact ⟨1, one_pos, by simp [h]⟩
  obtain ⟨q, hq, hmin⟩ := hc.exists_isMinOn h (contDiff_rad β E r 1).continuous.continuousOn
  have hm : 0 < rad β E r q := hs hq
  refine ⟨Real.sqrt (rad β E r q), Real.sqrt_pos.mpr hm, ?_⟩
  rw [Real.sq_sqrt hm.le]
  exact fun _ hx => hmin hx

/-- Moving the initial point to the mark preserves the physical period.
No assertion is made that this is the first return to the section. -/
theorem exists_periodic_mark (hβ : 0 < β) (hr : 0 < h r) (hP : 0 < P)
    (hp : flow β h z P = z) (hz : ¬ (z.1 r = 0 ∧ z.2 r = 0)) (he : energy β z = E) :
    ∃ t ∈ Ico 0 P, ∃ q ∈ domain β E r, lift β E r q = flow β h z t ∧
      flow β h (lift β E r q) P = lift β E r q := by
  obtain ⟨t, ht, hx, hv⟩ := exists_mark_of_period hβ hr hP hp hz
  have hm : flow β h z t ∈ sectionSet β E r :=
    ⟨hx, hv, (energy_flow β h z t).trans he⟩
  refine ⟨t, ht, _, read_mem_domain hm, lift_read hm, ?_⟩
  rw [lift_read hm, ← flow_add, add_comm, flow_add, hp]

end Mark

end Kirchhoff.Modal
