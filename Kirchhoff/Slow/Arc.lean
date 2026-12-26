module

public import Kirchhoff.Slow.Rotation
public import Kirchhoff.Dynamics.Passive
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral

@[expose] public section

/-!
# Exact slow increments of a lifted arc

The change of the slow coordinates on one elementary arc is exactly the
detuning times a smooth integral. The interval endpoint is permitted to
vary with all the data. At zero detuning, the two components integrate
the shear and action of the underlying planar arc. The physical flight
duration enters the integral only once.
-/

noncomputable section

open Set Filter Real MeasureTheory
open scoped ContDiff Topology

namespace Kirchhoff.Slow.Arc

open Coordinates hiding sq
open Rotation

abbrev Data := ℝ × Pair × Pair

/-- An arc of the lifted equation, remaining on the chosen branch throughout
the time interval. -/
def Solves (β h g δ ε : ℝ) (z : ℝ → State) (T : ℝ) : Prop :=
  ∀ t ∈ uIcc 0 T, (ε, z t) ∈ valid ∧ HasDerivAt z (field β h g δ ε (z t)) t

/-- Exact slow velocity after factoring out one power of the detuning. -/
def rate (β h g δ ε : ℝ) (z : State) : Pair :=
  (jet β h z).1.2 + ε • (remainder β h g δ ε z).1.2

/-- Integrated slow velocity of one elementary arc. -/
def integrated (β h g δ ε : ℝ) (z : ℝ → State) (T : ℝ) : Pair :=
  ∫ t in (0 : ℝ)..T, rate β h g δ ε (z t)

/-- The initial frame coordinates and both slow parameters may vary.
The duration may vary along with them. -/
def increment (β h g δ : ℝ) (ζ : Data → ℝ → State) (τ : Data → ℝ)
    (ε : ℝ) (a η : Pair) : Pair :=
  integrated β h g δ ε (ζ (ε, a, η)) (τ (ε, a, η))

variable {β h g δ ε T : ℝ} {z : ℝ → State} {ζ : Data → ℝ → State} {τ : Data → ℝ}

theorem field_slow (β h g δ ε : ℝ) (w : State) (hw : (ε, w) ∈ valid) :
    (field β h g δ ε w).1.2 = ε • rate β h g δ ε w := by
  rw [field_expand _ _ _ _ _ _ hw.1.ne' hw.2.ne']
  simp only [rate, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, planar,
    zero_add, smul_add, smul_smul, pow_two]

theorem smooth_rate {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {e : X → ℝ} {w : X → State} {x : X} (β h g δ : ℝ)
    (he : ContDiffAt ℝ ∞ e x) (hw : ContDiffAt ℝ ∞ w x)
    (hv : (e x, w x) ∈ valid) :
    ContDiffAt ℝ ∞ (fun u => rate β h g δ (e u) (w u)) x := by
  have hj := smooth_jet (β := fun _ => β) (h := fun _ => h)
    contDiffAt_const contDiffAt_const hw hv.1.ne'
  have hr := smooth_remainder (β := fun _ => β) (h := fun _ => h)
    (g := fun _ => g) (δ := fun _ => δ)
    contDiffAt_const contDiffAt_const contDiffAt_const contDiffAt_const he hw hv.1.ne' hv.2.ne'
  exact hj.fst.snd.add (he.smul hr.fst.snd)

theorem Solves.restrict (hz : Solves β h g δ ε z T) {t : ℝ} (ht : t ∈ uIcc 0 T) :
    Solves β h g δ ε z t :=
  fun s hs => hz s (uIcc_subset_uIcc left_mem_uIcc ht hs)

theorem Solves.rate_continuous (hz : Solves β h g δ ε z T) :
    ContinuousOn (fun t => rate β h g δ ε (z t)) (uIcc 0 T) := by
  intro t ht
  have hu : ContDiffAt ℝ ∞ (rate β h g δ ε) (z t) :=
    smooth_rate β h g δ contDiffAt_const contDiffAt_id (hz t ht).1
  exact (hu.continuousAt.comp (hz t ht).2.continuousAt).continuousWithinAt

theorem Solves.slow_deriv (hz : Solves β h g δ ε z T) {t : ℝ} (ht : t ∈ uIcc 0 T) :
    HasDerivAt (fun s => (z s).1.2) (ε • rate β h g δ ε (z t)) t := by
  rw [← field_slow _ _ _ _ _ _ (hz t ht).1]
  exact (ContinuousLinearMap.snd ℝ Pair Pair).hasFDerivAt.comp_hasDerivAt t
    ((ContinuousLinearMap.fst ℝ Point Pair).hasFDerivAt.comp_hasDerivAt t (hz t ht).2)

theorem Solves.update (hz : Solves β h g δ ε z T) :
    (z T).1.2 = (z 0).1.2 + ε • integrated β h g δ ε z T := by
  have hi : IntervalIntegrable (fun s => ε • rate β h g δ ε (z s)) volume 0 T :=
    (hz.rate_continuous.const_smul ε).intervalIntegrable
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun _ ht => hz.slow_deriv ht) hi
  rw [intervalIntegral.integral_smul] at he
  exact (sub_eq_iff_eq_add'.mp he.symm)

theorem Solves.zero_slow (hz : Solves β h g δ 0 z T) {t : ℝ} (ht : t ∈ uIcc 0 T) :
    (z t).1.2 = (z 0).1.2 := by
  simpa using (hz.restrict ht).update

/-- Slow variables are unaffected by the sign restorations of the physical
pairs, so this formula applies before or after such a restoration. -/
theorem update {p : Data} (hz : Solves β h g δ p.1 (ζ p) (τ p)) :
    (ζ p (τ p)).1.2 = (ζ p 0).1.2 + p.1 • increment β h g δ ζ τ p.1 p.2.1 p.2.2 :=
  hz.update


/-! ## The passive observables at zero detuning -/

theorem Solves.integrated_zero (hz : Solves β h g δ 0 z T) :
    let c := fun t => base β (z t).1.1 (z t).2
    let x := fun t => (z t).1.1.1
    let v := fun t => (z t).1.1.2
    let η := (z 0).1.2
    integrated β h g δ 0 z T =
      (Passive.C h c x v 0 T * η.2, -Passive.D h c x v 0 T * sin η.1 * cos η.1) := by
  have hi : IntervalIntegrable (fun t => rate β h g δ 0 (z t)) volume 0 T :=
    hz.rate_continuous.intervalIntegrable
  apply Prod.ext
  · refine ((ContinuousLinearMap.fst ℝ ℝ ℝ).intervalIntegral_comp_comm hi).symm.trans ?_
    dsimp only [Passive.C]
    rw [← intervalIntegral.integral_mul_const]
    apply intervalIntegral.integral_congr
    intro t ht
    simp only [rate, jet, zero_smul, add_zero,
      hz.zero_slow ht]
    rfl
  · refine ((ContinuousLinearMap.snd ℝ ℝ ℝ).intervalIntegral_comp_comm hi).symm.trans ?_
    dsimp only [Passive.D]
    rw [← intervalIntegral.integral_neg, ← intervalIntegral.integral_mul_const,
      ← intervalIntegral.integral_mul_const]
    apply intervalIntegral.integral_congr
    intro t ht
    simp only [rate, jet, zero_smul, add_zero,
      hz.zero_slow ht]
    rfl

theorem increment_zero {a η : Pair} (hz : Solves β h g δ 0 (ζ (0, a, η)) (τ (0, a, η)))
    (hη : (ζ (0, a, η) 0).1.2 = η) :
    let c := fun t => base β (ζ (0, a, η) t).1.1 (ζ (0, a, η) t).2
    let x := fun t => (ζ (0, a, η) t).1.1.1
    let v := fun t => (ζ (0, a, η) t).1.1.2
    let T := τ (0, a, η)
    increment β h g δ ζ τ 0 a η =
      (Passive.C h c x v 0 T * η.2, -Passive.D h c x v 0 T * sin η.1 * cos η.1) := by
  simpa only [increment, hη] using hz.integrated_zero


/-! ## Parameter dependence of an integral with a moving endpoint -/

private theorem fixed_integral_smooth {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {F : X → ℝ → Y} {x : X} {a b : ℝ}
    (hF : ∀ s ∈ uIcc a b, ContDiffAt ℝ ∞ (Function.uncurry F) (x, s)) :
    ContDiffAt ℝ ∞ (fun u => ∫ s in a..b, F u s) x := by
  apply contDiffAt_infty.mpr
  intro n
  let W := {p : X × ℝ | ContDiffAt ℝ n (Function.uncurry F) p}
  have hW : IsOpen W :=
    isOpen_iff_mem_nhds.mpr (fun p (hp : ContDiffAt ℝ n _ p) => hp.eventually (by simp))
  have hsub : {x} ×ˢ uIcc a b ⊆ W := by
    rintro ⟨u, t⟩ ⟨hu, ht⟩
    change u = x at hu
    subst u
    exact contDiffAt_infty.mp (hF t ht) n
  obtain ⟨S, V, hs, _, hxs, htV, hsv⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_uIcc hW hsub
  have hlocal : ContDiffOn ℝ (n : ℕ∞) (Function.uncurry F) (S ×ˢ uIcc a b) := by
    intro p hp
    have h : ContDiffAt ℝ n (Function.uncurry F) p := hsv ⟨hp.1, htV hp.2⟩
    simpa using h.contDiffWithinAt (s := S ×ˢ uIcc a b)
  have hI := hlocal.parametric_intervalIntegral (μ := volume) hs
  simpa using hI.contDiffAt (hs.mem_nhds (hxs (Set.mem_singleton x)))

private theorem scale_mem {u t : ℝ} (ht : t ∈ uIcc (0 : ℝ) 1) :
    u * t ∈ uIcc 0 u := by
  rw [uIcc_of_le zero_le_one] at ht
  rcases le_total 0 u with hu | hu
  · rw [uIcc_of_le hu]
    exact ⟨mul_nonneg hu ht.1, mul_le_of_le_one_right hu ht.2⟩
  · rw [uIcc_of_ge hu]
    exact ⟨by simpa using mul_le_mul_of_nonpos_left ht.2 hu,
      mul_nonpos_of_nonpos_of_nonneg hu ht.1⟩


theorem moving_integral_smooth {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {F : X → ℝ → Y} {l : X → ℝ} {x : X} (hl : ContDiffAt ℝ ∞ l x)
    (hF : ∀ t ∈ uIcc 0 (l x), ContDiffAt ℝ ∞ (Function.uncurry F) (x, t)) :
    ContDiffAt ℝ ∞ (fun u => ∫ t in 0..l u, F u t) x := by
  let G := fun u s => F u (l u * s)
  have hG : ∀ s ∈ uIcc (0 : ℝ) 1, ContDiffAt ℝ ∞ (Function.uncurry G) (x, s) := by
    intro s hs
    have hL : ContDiffAt ℝ ∞ (fun p : X × ℝ => (p.1, l p.1 * p.2)) (x, s) :=
      contDiffAt_fst.prodMk ((hl.comp _ contDiffAt_fst).mul contDiffAt_snd)
    exact (hF _ (scale_mem hs)).comp (f := fun p : X × ℝ => (p.1, l p.1 * p.2)) (x, s) hL
  apply (hl.smul (fixed_integral_smooth hG)).congr_of_eventuallyEq
  filter_upwards with u
  change (∫ t in 0..l u, F u t) = l u • ∫ s in (0 : ℝ)..1, F u (l u * s)
  simpa only [mul_zero, mul_one] using
    (intervalIntegral.smul_integral_comp_mul_left (a := 0) (b := 1) (F u) (l u)).symm

/-- Smooth dependence on detuning, section and slow data at a return. -/
theorem smooth_increment (β h g δ : ℝ) {p : Data} (hτ : ContDiffAt ℝ ∞ τ p)
    (hζ : ∀ t ∈ uIcc 0 (τ p), ContDiffAt ℝ ∞ (Function.uncurry ζ) (p, t))
    (hv : ∀ t ∈ uIcc 0 (τ p), (p.1, ζ p t) ∈ valid) :
    ContDiffAt ℝ ∞ (fun d : Data => increment β h g δ ζ τ d.1 d.2.1 d.2.2) p := by
  let F := fun (d : Data) t => rate β h g δ d.1 (ζ d t)
  have hF (t : ℝ) (ht : t ∈ uIcc 0 (τ p)) : ContDiffAt ℝ ∞ (Function.uncurry F) (p, t) := by
    exact smooth_rate (e := fun u : Data × ℝ => u.1.1) (w := Function.uncurry ζ)
      β h g δ contDiffAt_fst.fst (hζ t ht) (hv t ht)
  exact moving_integral_smooth (F := F) hτ hF


/-! ## Factoring a smooth time or endpoint correction -/

section Hadamard

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {F : ℝ × X → Y} {x : X}

/-- The derivative averaged along the first-coordinate segment. -/
def slope (F : ℝ × X → Y) (p : ℝ × X) : Y :=
  ∫ s in (0 : ℝ)..1, fderiv ℝ F (p.1 * s, p.2) (1, 0)

theorem smooth_slope {p : ℝ × X}
    (hF : ∀ s ∈ uIcc (0 : ℝ) 1, ContDiffAt ℝ ∞ F (p.1 * s, p.2)) :
    ContDiffAt ℝ ∞ (slope F) p := by
  refine fixed_integral_smooth (x := p) (a := 0) (b := 1)
    (F := fun (u : ℝ × X) s => fderiv ℝ F (u.1 * s, u.2) (1, 0)) ?_
  intro s hs
  let d := fun u : (ℝ × X) × ℝ => (u.1.1 * u.2, u.1.2)
  have hd : ContDiffAt ℝ ∞ d (p, s) := by unfold d; fun_prop
  have hh : ContDiffAt ℝ ∞ F (d (p, s)) := hF s hs
  exact ((hh.fderiv_right (m := ∞) (by simp)).comp (f := d) _ hd).clm_apply contDiffAt_const

variable [CompleteSpace Y]

private theorem slope_identity {p : ℝ × X}
    (hF : ∀ t ∈ uIcc (0 : ℝ) 1, ContDiffAt ℝ 1 F (p.1 * t, p.2)) :
    F p = F (0, p.2) + p.1 • slope F p := by
  let G := fun t : ℝ => (p.1 * t, p.2)
  let v := ((1 : ℝ), (0 : X))
  let D := fun t => fderiv ℝ F (G t) v
  have hg (s : ℝ) : HasDerivAt G (p.1 • v) s := by
    simpa only [v, Prod.smul_mk, smul_eq_mul, mul_one, smul_zero] using
      (((hasDerivAt_id' s).const_mul p.1).prodMk (hasDerivAt_const s p.2))
  have hd (s : ℝ) (hs : s ∈ uIcc (0 : ℝ) 1) :
      HasDerivAt (fun t => F (G t)) (p.1 • D s) s := by
    have hs' : HasFDerivAt F (fderiv ℝ F (G s)) (G s) :=
      ((hF s hs).differentiableAt one_ne_zero).hasFDerivAt
    exact (hs'.comp_hasDerivAt s (hg s)).congr_deriv (map_smul _ _ _)
  have hc : ContinuousOn D (uIcc (0 : ℝ) 1) := by
    intro s hs
    have hh : ContinuousAt (fderiv ℝ F) (G s) :=
      ((hF s hs).fderiv_right (m := 0) (by simp)).continuousAt
    exact ((hh.comp (hg s).continuousAt).clm_apply continuousAt_const).continuousWithinAt
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (hc.const_smul p.1).intervalIntegrable
  rw [intervalIntegral.integral_smul] at he
  simpa only [G, mul_zero, mul_one, D, slope, v] using sub_eq_iff_eq_add'.mp he.symm


/-- A smooth factor of the first coordinate, defined on a neighborhood
including the zero slice. -/
theorem hadamard (hf : ∀ᶠ p in 𝓝 ((0, x) : ℝ × X), ContDiffAt ℝ ∞ F p) :
    ∃ G : ℝ × X → Y, (∀ᶠ p in 𝓝 ((0, x) : ℝ × X), ContDiffAt ℝ ∞ G p) ∧
      ∀ᶠ p in 𝓝 ((0, x) : ℝ × X), F p = F (0, p.2) + p.1 • G p := by
  obtain ⟨U, hu, hU, hx⟩ := mem_nhds_iff.mp hf
  let d := fun u : (ℝ × X) × ℝ => (u.1.1 * u.2, u.1.2)
  have hd : Continuous d := by unfold d; fun_prop
  have hs : {((0, x) : ℝ × X)} ×ˢ uIcc (0 : ℝ) 1 ⊆ d ⁻¹' U := by
    rintro ⟨p, t⟩ ⟨hp, _⟩
    change p = (0, x) at hp
    subst p
    simpa [d] using hx

  obtain ⟨S, V, hS, _, hxs, hV, hSV⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_uIcc (hU.preimage hd) hs
  have he : ∀ᶠ p in 𝓝 ((0, x) : ℝ × X), ∀ t ∈ uIcc (0 : ℝ) 1,
      ContDiffAt ℝ ∞ F (p.1 * t, p.2) := by
    filter_upwards [hS.mem_nhds (hxs (Set.mem_singleton _))] with p hp
    exact fun t ht => hu (hSV (a := (p, t)) ⟨hp, hV ht⟩)
  exact ⟨slope F, he.mono fun _ hp => smooth_slope hp,
    he.mono fun _ hp => slope_identity fun t ht => (hp t ht).of_le (by simp)⟩

end Hadamard

end Kirchhoff.Slow.Arc
