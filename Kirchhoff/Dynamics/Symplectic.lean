module

public import Kirchhoff.Dynamics.Flow
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Symplectic structure of the finite modal system

In displacement-times-frequency and velocity coordinates, each summand of
the canonical two-form carries weight `1 / h i`. The mixed terms in its time
derivative cancel after summation over all oscillators. On an energy level
the flow direction is in the kernel of the restricted form, so the time
correction of a transverse hit does not change the pairing.
-/

noncomputable section

namespace Kirchhoff.Modal

variable {ι : Type*} [Fintype ι]

/-- Weighted symplectic pairing in the scaled coordinates. -/
def omega (h : ι → ℝ) (u v : State ι) : ℝ :=
  ∑ i, (u.1 i * v.2 i - u.2 i * v.1 i) / h i

/-- Linearized vector field including the change in the common coefficient. -/
def variation (β : ℝ) (h : ι → ℝ) (z u : State ι) : State ι :=
  (fun i => h i * u.2 i,
    fun i => -h i * (coeff β z * u.1 i + (2 * ∑ j, z.1 j * u.1 j) * z.1 i))

/-- Change the signs of selected modal pairs. -/
def reflectPairs (e : ι → ℝ) (u : State ι) : State ι :=
  (fun i => e i * u.1 i, fun i => e i * u.2 i)

variable {h : ι → ℝ} {β : ℝ} {u v z : ℝ → State ι} {u' v' z' : State ι} {t : ℝ}

private theorem xpos (hu : HasDerivAt u u' t) (i : ι) :
    HasDerivAt (fun s => (u s).1 i) (u'.1 i) t :=
  hasDerivAt_pi.mp (hasFDerivAt_fst.comp_hasDerivAt t hu) i

private theorem veloc (hu : HasDerivAt u u' t) (i : ι) :
    HasDerivAt (fun s => (u s).2 i) (u'.2 i) t :=
  hasDerivAt_pi.mp (hasFDerivAt_snd.comp_hasDerivAt t hu) i

private theorem sumSq {x : ℝ → ι → ℝ} {y : ι → ℝ}
    (hx : ∀ i, HasDerivAt (fun s => x s i) (y i) t) :
    HasDerivAt (fun s => ∑ i, x s i ^ 2) (2 * ∑ i, x t i * y i) t := by
  rw [Finset.mul_sum]
  refine HasDerivAt.fun_sum (fun i _ => ?_)
  simpa only [Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_assoc] using (hx i).fun_pow 2

/-- Differentiating the modal vector field along any differentiable curve. -/
theorem hasDerivAt_field_curve (β : ℝ) (h : ι → ℝ) (hz : HasDerivAt z z' t) :
    HasDerivAt (fun s => field β h (z s)) (variation β h (z t) z') t := by
  have hc : HasDerivAt (fun s => coeff β (z s)) (2 * ∑ i, (z t).1 i * z'.1 i) t :=
    (sumSq (x := fun s => (z s).1) (y := z'.1) (xpos hz)).const_add β
  refine HasDerivAt.prodMk (hasDerivAt_pi.mpr (fun i => (veloc hz i).const_mul (h i)))
    (hasDerivAt_pi.mpr (fun i => ?_))
  convert ((hc.const_mul (-h i)).mul (xpos hz i)) using 1
  ring

private theorem deriv_line {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (x y : E) :
    HasDerivAt (fun r : ℝ => x + r • y) y 0 := by
  simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const y).const_add x

/-- The variational equation uses the Fréchet derivative of the full field. -/
theorem fderiv_field_apply (β : ℝ) (h : ι → ℝ) (x y : State ι) :
    fderiv ℝ (field β h) x y = variation β h x y := by
  have hd := (contDiff_field β h 1).differentiable one_ne_zero
  have d := deriv_line x y
  simpa only [zero_smul, add_zero] using
    (((hd _).hasFDerivAt.comp_hasDerivAt 0 d).unique (hasDerivAt_field_curve β h d))

theorem omega_field (hh : ∀ i, h i ≠ 0) (β : ℝ) (x y : State ι) :
    omega h (field β h x) y =
      (∑ i, x.2 i * y.2 i) + coeff β x * ∑ i, x.1 i * y.1 i := by
  unfold omega field
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  dsimp
  field_simp [hh i]
  ring

/-- Contraction with the flow is the derivative of half the doubled energy. -/
theorem fderiv_energy_apply (hh : ∀ i, h i ≠ 0) (β : ℝ) (x y : State ι) :
    fderiv ℝ (energy β) x y = 2 * omega h (field β h x) y := by
  let f : ℝ → State ι := fun r => x + r • y
  have df : HasDerivAt f y 0 := deriv_line x y
  have dp := sumSq (x := fun s => (f s).1) (y := y.1) (xpos df)
  have dq := sumSq (x := fun s => (f s).2) (y := y.2) (veloc df)
  have d := (dq.add (dp.const_mul β)).add ((dp.pow 2).div_const 2)
  have hd := (contDiff_energy (ι := ι) β 1).differentiable one_ne_zero
  have he := ((hd _).hasFDerivAt.comp_hasDerivAt 0 df).unique d
  have f0 : f 0 = x := by simp [f]
  rw [f0] at he
  rw [he, omega_field hh, coeff]
  norm_num
  ring

theorem omega_variation_add (hh : ∀ i, h i ≠ 0) (β : ℝ) (x y w : State ι) :
    omega h (variation β h x y) w + omega h y (variation β h x w) = 0 := by
  unfold omega
  rw [← Finset.sum_add_distrib]
  let a := ∑ i, x.1 i * y.1 i
  let b := ∑ i, x.1 i * w.1 i
  calc
    _ = ∑ i, (2 * a * (x.1 i * w.1 i) - 2 * b * (x.1 i * y.1 i)) := by
      refine Finset.sum_congr rfl (fun i _ => ?_)
      dsimp only [variation, a, b]
      field_simp [hh i]
      ring
    _ = 0 := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      change 2 * a * b - 2 * b * a = 0
      ring

theorem hasDerivAt_omega (h : ι → ℝ) (hu : HasDerivAt u u' t) (hv : HasDerivAt v v' t) :
    HasDerivAt (fun s => omega h (u s) (v s))
      (omega h u' (v t) + omega h (u t) v') t := by
  unfold omega
  rw [← Finset.sum_add_distrib]
  refine HasDerivAt.fun_sum (fun i _ => ?_)
  convert ((((xpos hu i).mul (veloc hv i)).sub ((veloc hu i).mul (xpos hv i))).div_const
    (h i)) using 1
  ring

/-- The symplectic form is constant for two simultaneous variations, including
on a single compact arc where no global extension has been chosen. -/
theorem omega_conserved (hh : ∀ i, h i ≠ 0) {I : Set ℝ} (hI : Convex ℝ I)
    (hu : ∀ r ∈ I, HasDerivAt u (variation β h (z r) (u r)) r)
    (hv : ∀ r ∈ I, HasDerivAt v (variation β h (z r) (v r)) r)
    {s : ℝ} (ht : t ∈ I) (hs : s ∈ I) : omega h (u t) (v t) = omega h (u s) (v s) := by
  have d : ∀ r ∈ I, HasDerivAt (fun a => omega h (u a) (v a)) 0 r := by
    intro r hr
    simpa only [omega_variation_add hh] using hasDerivAt_omega h (hu r hr) (hv r hr)
  apply hI.is_const_of_fderivWithin_eq_zero
    (fun r hr => (d r hr).differentiableAt.differentiableWithinAt) _ ht hs
  intro r hr
  by_cases hd : UniqueDiffWithinAt ℝ I r
  · rw [(d r hr).hasFDerivAt.hasFDerivWithinAt.fderivWithin hd]
    ext
    simp
  · exact fderivWithin_zero_of_not_uniqueDiffWithinAt hd

/-- Tangency to a fixed energy level propagates to every time on the arc. -/
theorem energy_tangent_conserved (hh : ∀ i, h i ≠ 0) {I : Set ℝ} (hI : Convex ℝ I)
    (hz : ∀ r ∈ I, HasDerivAt z (field β h (z r)) r)
    (hu : ∀ r ∈ I, HasDerivAt u (variation β h (z r) (u r)) r)
    {s : ℝ} (ht : t ∈ I) (hs : s ∈ I) :
    fderiv ℝ (energy β) (z t) (u t) = fderiv ℝ (energy β) (z s) (u s) := by
  rw [fderiv_energy_apply hh, fderiv_energy_apply hh]
  exact congrArg (2 * ·) (omega_conserved hh hI
    (u := fun r => field β h (z r)) (fun r hr => hasDerivAt_field_curve β h (hz r hr))
    hu ht hs)


theorem omega_add_smul (h : ι → ℝ) (x y w : State ι) (a b : ℝ) :
    omega h (x + a • w) (y + b • w) =
      omega h x y + a * omega h w y - b * omega h w x := by
  unfold omega
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul]
  ring

/-- The hit time can differ between columns of the derivative. -/
theorem omega_event (hh : ∀ i, h i ≠ 0) {x y w : State ι}
    (hx : fderiv ℝ (energy β) w x = 0) (hy : fderiv ℝ (energy β) w y = 0) (a b : ℝ) :
    omega h (x + a • field β h w) (y + b • field β h w) = omega h x y := by
  rw [fderiv_energy_apply hh] at hx hy
  have h1 := (mul_eq_zero.mp hx).resolve_left (by norm_num)
  have h2 := (mul_eq_zero.mp hy).resolve_left (by norm_num)
  rw [omega_add_smul, h1, h2]
  ring

variable {e : ι → ℝ}

theorem omega_reflect (he : ∀ i, e i ^ 2 = 1) (h : ι → ℝ) (x y : State ι) :
    omega h (reflectPairs e x) (reflectPairs e y) = omega h x y := by
  refine Finset.sum_congr rfl (fun i _ => ?_)
  dsimp only [reflectPairs]
  rw [show e i * x.1 i * (e i * y.2 i) - e i * x.2 i * (e i * y.1 i) =
      e i ^ 2 * (x.1 i * y.2 i - x.2 i * y.1 i) by ring, he i, one_mul]

theorem coeff_reflect (he : ∀ i, e i ^ 2 = 1) (β : ℝ) (x : State ι) :
    coeff β (reflectPairs e x) = coeff β x := by
  simp only [coeff, reflectPairs, mul_pow, he, one_mul]

theorem energy_reflect (he : ∀ i, e i ^ 2 = 1) (β : ℝ) (x : State ι) :
    energy β (reflectPairs e x) = energy β x := by
  simp only [energy, reflectPairs, mul_pow, he, one_mul]

theorem field_reflect (he : ∀ i, e i ^ 2 = 1) (β : ℝ) (h : ι → ℝ) (x : State ι) :
    field β h (reflectPairs e x) = reflectPairs e (field β h x) := by
  unfold field
  rw [coeff_reflect he]
  ext i <;> dsimp only [reflectPairs] <;> ring

theorem hasDerivAt_reflect (e : ι → ℝ) (hu : HasDerivAt u u' t) :
    HasDerivAt (fun s => reflectPairs e (u s)) (reflectPairs e u') t :=
  HasDerivAt.prodMk (hasDerivAt_pi.mpr (fun i => (xpos hu i).const_mul (e i)))
    (hasDerivAt_pi.mpr (fun i => (veloc hu i).const_mul (e i)))

/-- Reflected trajectories solve exactly the original modal equations. -/
theorem reflect_solution (he : ∀ i, e i ^ 2 = 1) (hz : HasDerivAt z (field β h (z t)) t) :
    HasDerivAt (fun r => reflectPairs e (z r)) (field β h (reflectPairs e (z t))) t := by
  rw [field_reflect he]
  exact hasDerivAt_reflect e hz

/-- Add the first variation of the flight time at a section with velocity
coordinate `k` equal to zero, then restore signs. -/
def hitVariation (β : ℝ) (h e : ι → ℝ) (k : ι) (w x : State ι) : State ι :=
  reflectPairs e (x + (-x.2 k / (field β h w).2 k) • field β h w)

theorem hitVariation_velocity (e : ι → ℝ) (k : ι) (w x : State ι)
    (hk : (field β h w).2 k ≠ 0) : (hitVariation β h e k w x).2 k = 0 := by
  simp only [hitVariation, reflectPairs, Prod.snd_add, Prod.smul_snd, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, div_mul_cancel₀ _ hk, add_neg_cancel, mul_zero]

/-- No projected direction remains in the restricted symplectic pairing. -/
theorem omega_hitVariation (hh : ∀ i, h i ≠ 0) (he : ∀ i, e i ^ 2 = 1)
    (k : ι) {w x y : State ι} (hx : fderiv ℝ (energy β) w x = 0)
    (hy : fderiv ℝ (energy β) w y = 0) :
    omega h (hitVariation β h e k w x) (hitVariation β h e k w y) = omega h x y := by
  unfold hitVariation
  rw [omega_reflect he, omega_event hh hx hy]

/-- The signed hit at the end of a variational arc preserves the two-form
on every pair of initial energy tangents. -/
theorem omega_return (hh : ∀ i, h i ≠ 0) (he : ∀ i, e i ^ 2 = 1) (k : ι)
    {I : Set ℝ} (hI : Convex ℝ I)
    (hz : ∀ r ∈ I, HasDerivAt z (field β h (z r)) r)
    (hu : ∀ r ∈ I, HasDerivAt u (variation β h (z r) (u r)) r)
    (hv : ∀ r ∈ I, HasDerivAt v (variation β h (z r) (v r)) r)
    {s : ℝ} (ht : t ∈ I) (hs : s ∈ I)
    (hsu : fderiv ℝ (energy β) (z s) (u s) = 0)
    (hsv : fderiv ℝ (energy β) (z s) (v s) = 0) :
    omega h (hitVariation β h e k (z t) (u t)) (hitVariation β h e k (z t) (v t)) =
      omega h (u s) (v s) := by
  rw [omega_hitVariation hh he k ((energy_tangent_conserved hh hI hz hu ht hs).trans hsu)
    ((energy_tangent_conserved hh hI hz hv ht hs).trans hsv)]
  exact omega_conserved hh hI hu hv ht hs

section Planar

variable {h₂ e₂ : Fin 2 → ℝ} {p q r : ℝ → State (Fin 2)}

/-- Columns in high-mode coordinates `(y,v)` on the low-velocity section. -/
def planarColumns (x y : State (Fin 2)) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![x.1 1, y.1 1; x.2 1, y.2 1]

theorem omega_section (h : Fin 2 → ℝ) {x y : State (Fin 2)}
    (hx : x.2 0 = 0) (hy : y.2 0 = 0) :
    omega h x y = (planarColumns x y).det / h 1 := by
  simp [omega, Fin.sum_univ_two, hx, hy, planarColumns, Matrix.det_fin_two, mul_comm]

/-- The two-dimensional return preserves signed area in the original planar
coordinates. The two initial columns may be any tangent frame. -/
theorem planar_return_area (hh : ∀ i, h₂ i ≠ 0) (he : ∀ i, e₂ i ^ 2 = 1)
    {I : Set ℝ} (hI : Convex ℝ I)
    (hp : ∀ a ∈ I, HasDerivAt p (field β h₂ (p a)) a)
    (hq : ∀ a ∈ I, HasDerivAt q (variation β h₂ (p a) (q a)) a)
    (hr : ∀ a ∈ I, HasDerivAt r (variation β h₂ (p a) (r a)) a)
    {s : ℝ} (ht : t ∈ I) (hs : s ∈ I)
    (hsq : fderiv ℝ (energy β) (p s) (q s) = 0)
    (hsr : fderiv ℝ (energy β) (p s) (r s) = 0)
    (hq₀ : (q s).2 0 = 0) (hr₀ : (r s).2 0 = 0) (hk : (field β h₂ (p t)).2 0 ≠ 0) :
    (planarColumns (hitVariation β h₂ e₂ 0 (p t) (q t))
      (hitVariation β h₂ e₂ 0 (p t) (r t))).det = (planarColumns (q s) (r s)).det := by
  have hω := omega_return hh he 0 hI hp hq hr ht hs hsq hsr
  rw [omega_section h₂ (hitVariation_velocity e₂ 0 _ _ hk)
    (hitVariation_velocity e₂ 0 _ _ hk), omega_section h₂ hq₀ hr₀] at hω
  exact (div_left_inj₀ (hh 1)).mp hω

/-- In the coordinate frame the signed return derivative has determinant one. -/
theorem planar_return_det (hh : ∀ i, h₂ i ≠ 0) (he : ∀ i, e₂ i ^ 2 = 1)
    {I : Set ℝ} (hI : Convex ℝ I)
    (hp : ∀ a ∈ I, HasDerivAt p (field β h₂ (p a)) a)
    (hq : ∀ a ∈ I, HasDerivAt q (variation β h₂ (p a) (q a)) a)
    (hr : ∀ a ∈ I, HasDerivAt r (variation β h₂ (p a) (r a)) a)
    {s : ℝ} (ht : t ∈ I) (hs : s ∈ I)
    (hsq : fderiv ℝ (energy β) (p s) (q s) = 0)
    (hsr : fderiv ℝ (energy β) (p s) (r s) = 0)
    (hq₀ : (q s).2 0 = 0) (hr₀ : (r s).2 0 = 0) (hk : (field β h₂ (p t)).2 0 ≠ 0)
    (hq₁ : ((q s).1 1, (q s).2 1) = (1, 0)) (hr₁ : ((r s).1 1, (r s).2 1) = (0, 1)) :
    (planarColumns (hitVariation β h₂ e₂ 0 (p t) (q t))
      (hitVariation β h₂ e₂ 0 (p t) (r t))).det = 1 := by
  rw [planar_return_area hh he hI hp hq hr ht hs hsq hsr hq₀ hr₀ hk]
  simp only [Prod.mk.injEq] at hq₁ hr₁
  simp [planarColumns, Matrix.det_fin_two, hq₁, hr₁]

end Planar

end Kirchhoff.Modal

namespace Kirchhoff.SmoothFlow

open Filter Topology

variable {E P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup P]
  [NormedSpace ℝ P] {F : E → E} {G : P × ℝ → E} {x : P} {t : ℝ}

theorem fderiv_parameter (hG : DifferentiableAt ℝ G (x,t)) (v : P) :
    fderiv ℝ (fun y => G (y,t)) x v = fderiv ℝ G (x,t) (v,0) := by
  have hd := hG.hasFDerivAt.comp x ((hasFDerivAt_id (𝕜 := ℝ) x).prodMk
    (hasFDerivAt_const t x))
  change fderiv ℝ (G ∘ fun y => (id y,t)) x v = _
  rw [hd.fderiv]
  rfl

theorem fderiv_time (hG : DifferentiableAt ℝ G (x,t))
    (hsol : HasDerivAt (fun r => G (x,r)) (F (G (x,t))) t) :
    fderiv ℝ G (x,t) (0,1) = F (G (x,t)) :=
  (hG.hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_const t x).prodMk (hasDerivAt_id' t))).unique hsol

/-- Equality of mixed derivatives gives the full variational equation for a family
of solutions. This local formulation also applies to charts only smooth near the
initial point, such as those obtained by taking a positive energy root. -/
theorem hasDerivAt_variation_of_contDiffAt
    (hG : ContDiffAt ℝ 2 G (x,t)) (hF : DifferentiableAt ℝ F (G (x,t)))
    (hd : ∀ᶠ y in 𝓝 x, HasDerivAt (fun s => G (y,s)) (F (G (y,t))) t) (v : P) :
    HasDerivAt (fun s => fderiv ℝ (fun y => G (y,s)) x v)
      (fderiv ℝ F (G (x,t)) (fderiv ℝ (fun y => G (y,t)) x v)) t := by
  have hG₁ := hG.differentiableAt (by norm_num)
  have hG₂ := (hG.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have he := (hasFDerivAt_id (𝕜 := ℝ) x).prodMk (hasFDerivAt_const t x)
  have ht := (hasDerivAt_const t x).prodMk (hasDerivAt_id' t)
  have near := hG.eventually (by simp)
  have eq : (fun y => fderiv ℝ G (y,t) (0,1)) =ᶠ[𝓝 x] (fun y => F (G (y,t))) := by
    have hnear : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ 2 G (y,t) :=
      he.continuousAt.tendsto.eventually near
    filter_upwards [hnear, hd] with y hGy hsy
    exact fderiv_time (hGy.differentiableAt (by norm_num)) hsy
  have d1 := (hG₂.hasFDerivAt.comp x he).clm_apply (hasFDerivAt_const (0,1) x)
  have d2 := hF.hasFDerivAt.comp x (hG₁.hasFDerivAt.comp x he)
  have mix : fderiv ℝ (fderiv ℝ G) (x,t) (v,0) (0,1) =
      fderiv ℝ F (G (x,t)) (fderiv ℝ G (x,t) (v,0)) := by
    have du := DFunLike.congr_fun ((d1.congr_of_eventuallyEq eq.symm).unique d2) v
    simpa [Function.comp_def] using du
  have sym := (hG.isSymmSndFDerivAt (by rw [minSmoothness_of_isRCLikeNormedField])).eq
    (0,1) (v,0)
  have dt := (hG₂.hasFDerivAt.comp_hasDerivAt t ht).clm_apply (hasDerivAt_const t (v,0))
  rw [fderiv_parameter hG₁]
  refine (dt.congr_deriv ?_).congr_of_eventuallyEq ?_
  · rw [map_zero, add_zero]
    exact sym.trans mix
  · have hnear : ∀ᶠ s in 𝓝 t, ContDiffAt ℝ 2 G (x,s) :=
      ht.continuousAt.tendsto.eventually near
    filter_upwards [hnear] with s hGs
    exact fderiv_parameter (hGs.differentiableAt (by norm_num)) v

end Kirchhoff.SmoothFlow

namespace Kirchhoff.Modal


open Filter Topology SmoothFlow

variable {ι : Type*} [Fintype ι] {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {G : P × ℝ → State ι} {x : P} {t β : ℝ} {h : ι → ℝ} {τ : P → ℝ}

/-- The initial-parameter derivative of a smooth modal family is a true
solution of the variational system. -/
theorem hasDerivAt_modal_column (hG : ContDiffAt ℝ 2 G (x,t))
    (hd : ∀ᶠ y in 𝓝 x, HasDerivAt (fun s => G (y,s)) (field β h (G (y,t))) t) (v : P) :
    HasDerivAt (fun s => fderiv ℝ (fun y => G (y,s)) x v)
      (variation β h (G (x,t)) (fderiv ℝ (fun y => G (y,t)) x v)) t := by
  simpa only [fderiv_field_apply] using hasDerivAt_variation_of_contDiffAt hG
    ((contDiff_field β h 1).differentiable one_ne_zero _) hd v

/-- Full signed return, including positions and velocities of all modes. -/
def signedHit (G : P × ℝ → State ι) (τ : P → ℝ) (e : ι → ℝ) (x : P) : State ι :=
  reflectPairs e (G (x, τ x))

private theorem fderiv_centered {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : P → E} (hf : DifferentiableAt ℝ f x) (v : P) :
    HasDerivAt (fun r : ℝ => f (x + r • v)) (fderiv ℝ f x v) 0 := by
  let c : ℝ → P := fun r => x + r • v
  have hc : c 0 = x := by simp [c]
  have dc : HasDerivAt c v 0 := deriv_line x v
  have h : DifferentiableAt ℝ f (c 0) := by rw [hc]; exact hf
  change HasDerivAt (f ∘ c) (fderiv ℝ f x v) 0
  exact (h.hasFDerivAt.comp_hasDerivAt 0 dc).congr_deriv (by rw [hc])

private theorem fderiv_reflect {f : P → State ι} (hf : DifferentiableAt ℝ f x)
    (v : P) (e : ι → ℝ) :
    fderiv ℝ (fun y => reflectPairs e (f y)) x v = reflectPairs e (fderiv ℝ f x v) := by
  have h : DifferentiableAt ℝ (fun y => reflectPairs e (f y)) x := by
    unfold reflectPairs
    fun_prop
  exact (fderiv_centered h v).unique (hasDerivAt_reflect e (fderiv_centered hf v))

private theorem fderiv_velocity_zero {f : P → State ι} (hf : DifferentiableAt ℝ f x)
    {k : ι} (hp : ∀ᶠ y in 𝓝 x, (f y).2 k = 0) (v : P) : (fderiv ℝ f x v).2 k = 0 := by
  have h := veloc (fderiv_centered hf v) k
  have tend : Tendsto (fun r : ℝ => x + r • v) (𝓝 0) (𝓝 x) := by
    simpa only [zero_smul, add_zero] using (deriv_line x v).continuousAt.tendsto
  exact h.unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq (tend.eventually hp))

theorem differentiableAt_signedHit (hG : DifferentiableAt ℝ G (x,τ x))
    (hτ : DifferentiableAt ℝ τ x) (e : ι → ℝ) : DifferentiableAt ℝ (signedHit G τ e) x := by
  have hg : DifferentiableAt ℝ (fun y => G (y,τ y)) x :=
    hG.comp x (differentiableAt_id.prodMk hτ)
  unfold signedHit reflectPairs
  fun_prop

/-- Chain rule for a differentiable time depending on the initial data. -/
theorem fderiv_timeGraph (hG : DifferentiableAt ℝ G (x,τ x))
    (hτ : DifferentiableAt ℝ τ x)
    (hd : HasDerivAt (fun s => G (x,s)) (field β h (G (x,τ x))) (τ x)) (v : P) :
    fderiv ℝ (fun y => G (y,τ y)) x v =
      fderiv ℝ (fun y => G (y,τ x)) x v + fderiv ℝ τ x v • field β h (G (x,τ x)) := by
  have d := hG.hasFDerivAt.comp x ((hasFDerivAt_id (𝕜 := ℝ) x).prodMk hτ.hasFDerivAt)
  change fderiv ℝ (G ∘ fun y => (id y,τ y)) x v = _
  rw [d.fderiv, fderiv_parameter hG, ← fderiv_time hG hd, ← map_smul, ← map_add]
  simp

/-- Compute the derivative of the event map itself. Only the transverse
zero and differentiability of the chosen event branch are required. -/
theorem fderiv_signedHit (hG : DifferentiableAt ℝ G (x,τ x))
    (hτ : DifferentiableAt ℝ τ x)
    (hd : HasDerivAt (fun s => G (x,s)) (field β h (G (x,τ x))) (τ x))
    {k : ι} (hp : ∀ᶠ y in 𝓝 x, (G (y,τ y)).2 k = 0)
    (hk : (field β h (G (x,τ x))).2 k ≠ 0) (e : ι → ℝ) (v : P) :
    fderiv ℝ (signedHit G τ e) x v = hitVariation β h e k (G (x,τ x))
      (fderiv ℝ (fun y => G (y,τ x)) x v) := by
  let H := fun y => G (y,τ y)
  have hH : DifferentiableAt ℝ H x := hG.comp x (differentiableAt_id.prodMk hτ)
  have decomp : fderiv ℝ H x v =
      fderiv ℝ (fun y => G (y,τ x)) x v + fderiv ℝ τ x v • field β h (G (x,τ x)) :=
    fderiv_timeGraph hG hτ hd v
  have hv := fderiv_velocity_zero hH hp v
  rw [decomp] at hv
  simp only [Prod.snd_add, Prod.smul_snd, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hv
  have hcorr : fderiv ℝ τ x v = -(fderiv ℝ (fun y => G (y,τ x)) x v).2 k /
      (field β h (G (x,τ x))).2 k := (eq_div_iff hk).mpr (by linarith)
  change fderiv ℝ (fun y => reflectPairs e (H y)) x v = _
  rw [fderiv_reflect hH, decomp, hcorr]
  rfl

private theorem fderiv_energy_zero {f : P → State ι} (hf : DifferentiableAt ℝ f x)
    {c : ℝ} (hc : ∀ᶠ y in 𝓝 x, energy β (f y) = c) (v : P) :
    fderiv ℝ (energy β) (f x) (fderiv ℝ f x v) = 0 := by
  have d := ((contDiff_energy (ι := ι) β 1).differentiable one_ne_zero _).hasFDerivAt.comp x
    hf.hasFDerivAt
  have eq : energy β ∘ f =ᶠ[𝓝 x] (fun _ => c) := hc
  exact DFunLike.congr_fun (d.unique ((hasFDerivAt_const c x).congr_of_eventuallyEq eq)) v

/-- Symplecticity of the derivative of a signed return on a fixed energy level.
The initial chart may have arbitrary dimension and the event time may be
any differentiable function. This includes the rotated three-mode section. -/
theorem omega_fderiv_signedHit {e : ι → ℝ} (hh : ∀ i, h i ≠ 0) (he : ∀ i, e i ^ 2 = 1)
    {I : Set ℝ} (hI : Convex ℝ I) (h0 : 0 ∈ I) (ht : τ x ∈ I)
    (hG : ∀ a ∈ I, ContDiffAt ℝ 2 G (x,a))
    (hd : ∀ a ∈ I, ∀ᶠ y in 𝓝 x, HasDerivAt (fun s => G (y,s)) (field β h (G (y,a))) a)
    {c : ℝ} (hc : ∀ᶠ y in 𝓝 x, energy β (G (y,0)) = c) (hτ : DifferentiableAt ℝ τ x)
    (v w : P) :
    omega h (fderiv ℝ (signedHit G τ e) x v) (fderiv ℝ (signedHit G τ e) x w) =
      omega h (fderiv ℝ (fun y => G (y,0)) x v) (fderiv ℝ (fun y => G (y,0)) x w) := by
  have diff₀ : DifferentiableAt ℝ (fun y => G (y,0)) x :=
    ((hG 0 h0).differentiableAt (by norm_num)).comp x
      (differentiableAt_id.prodMk (differentiableAt_const 0))
  have diff := (hG _ ht).differentiableAt (by norm_num)
  have graph : DifferentiableAt ℝ (fun y => G (y,τ y)) x :=
    diff.comp x (differentiableAt_id.prodMk hτ)
  let D := fun (d : P) (a : ℝ) => fderiv ℝ (fun y => G (y,a)) x d
  have var (d : P) : ∀ a ∈ I, HasDerivAt (D d) (variation β h (G (x,a)) (D d a)) a :=
    fun a ha => hasDerivAt_modal_column (hG a ha) (hd a ha) d
  have tan (d : P) : fderiv ℝ (energy β) (G (x,τ x)) (D d (τ x)) = 0 :=
    (energy_tangent_conserved (z := fun a => G (x,a)) hh hI
      (fun a ha => (hd a ha).self_of_nhds) (var d) ht h0).trans (fderiv_energy_zero diff₀ hc d)
  have dt := fderiv_timeGraph diff hτ (hd _ ht).self_of_nhds
  unfold signedHit
  rw [fderiv_reflect graph, fderiv_reflect graph, omega_reflect he, dt, dt,
    omega_event hh (tan v) (tan w)]
  exact omega_conserved (z := fun a => G (x,a)) hh hI (var v) (var w) ht h0

section PlanarFamily

/-- Read the physical high pair of a two-mode state. -/
def highPair (w : State (Fin 2)) : ℝ × ℝ := (w.1 1, w.2 1)

private theorem fderiv_highPair {f : P → State (Fin 2)} (hf : DifferentiableAt ℝ f x)
    (v : P) : fderiv ℝ (fun y => highPair (f y)) x v = highPair (fderiv ℝ f x v) := by
  have h : DifferentiableAt ℝ (fun y => highPair (f y)) x := by
    unfold highPair
    fun_prop
  have d := fderiv_centered hf v
  exact (fderiv_centered h v).unique ((xpos d 1).prodMk (veloc d 1))

/-- The physical planar return in section coordinates, with the specified signs. -/
def planarReturn (G : (ℝ × ℝ) × ℝ → State (Fin 2)) (τ : ℝ × ℝ → ℝ) (e : Fin 2 → ℝ)
    (x : ℝ × ℝ) : ℝ × ℝ := highPair (signedHit G τ e x)

/-- Standard matrix of a derivative in Cartesian coordinates. -/
def planarJacobian (f : ℝ × ℝ → ℝ × ℝ) (x : ℝ × ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![(fderiv ℝ f x (1,0)).1, (fderiv ℝ f x (0,1)).1;
     (fderiv ℝ f x (1,0)).2, (fderiv ℝ f x (0,1)).2]

end PlanarFamily

section PlanarDerivative

variable {A : (ℝ × ℝ) × ℝ → State (Fin 2)} {r : ℝ × ℝ → ℝ} {a : ℝ × ℝ}
  {f e : Fin 2 → ℝ}

/-- Determinant of the actual return map in the low-velocity section with high
Cartesian coordinates. The sign of the second pair may depend on the chosen
branch. No variational or area-preservation hypothesis is needed. -/
theorem planarReturn_det_one (hh : ∀ i, f i ≠ 0) (he : ∀ i, e i ^ 2 = 1)
    {I : Set ℝ} (hI : Convex ℝ I) (h0 : 0 ∈ I) (ht : r a ∈ I)
    (hG : ∀ s ∈ I, ContDiffAt ℝ 2 A (a,s))
    (hd : ∀ s ∈ I, ∀ᶠ y in 𝓝 a, HasDerivAt (fun u => A (y,u)) (field β f (A (y,s))) s)
    {c : ℝ} (hc : ∀ᶠ y in 𝓝 a, energy β (A (y,0)) = c)
    (hinit : ∀ᶠ y in 𝓝 a, (A (y,0)).2 0 = 0)
    (hcoord : ∀ᶠ y in 𝓝 a, highPair (A (y,0)) = y)
    (hr : DifferentiableAt ℝ r a)
    (hp : ∀ᶠ y in 𝓝 a, (A (y,r y)).2 0 = 0)
    (hk : (field β f (A (a,r a))).2 0 ≠ 0) :
    (planarJacobian (planarReturn A r e) a).det = 1 := by
  have init : DifferentiableAt ℝ (fun y => A (y,0)) a :=
    ((hG 0 h0).differentiableAt (by norm_num)).comp a
      (differentiableAt_id.prodMk (differentiableAt_const 0))
  have cid : (fun y => highPair (A (y,0))) =ᶠ[𝓝 a] id := hcoord
  have coord (v : ℝ × ℝ) : highPair (fderiv ℝ (fun y => A (y,0)) a v) = v := by
    rw [← fderiv_highPair init, cid.fderiv_eq, (hasFDerivAt_id _).fderiv]
    rfl
  have diff := (hG _ ht).differentiableAt (by norm_num)
  have hit := differentiableAt_signedHit diff hr e
  have target (d : ℝ × ℝ) : (fderiv ℝ (signedHit A r e) a d).2 0 = 0 := by
    rw [fderiv_signedHit diff hr (hd _ ht).self_of_nhds hp hk]
    exact hitVariation_velocity e 0 _ _ hk
  have pair := omega_fderiv_signedHit hh he hI h0 ht hG hd hc hr (1,0) (0,1)
  rw [omega_section f (target _) (target _),
    omega_section f (fderiv_velocity_zero init hinit _) (fderiv_velocity_zero init hinit _)] at pair
  have jac : planarJacobian (planarReturn A r e) a =
      planarColumns (fderiv ℝ (signedHit A r e) a (1,0)) (fderiv ℝ (signedHit A r e) a (0,1)) := by
    unfold planarJacobian planarReturn
    rw [fderiv_highPair hit, fderiv_highPair hit]
    rfl
  rw [jac, (div_left_inj₀ (hh 1)).mp pair]
  have h₁ := coord (1,0)
  have h₂ := coord (0,1)
  simp only [highPair, Prod.mk.injEq] at h₁ h₂
  simp [planarColumns, Matrix.det_fin_two, h₁, h₂]

end PlanarDerivative

theorem planarJacobian_det (f : ℝ × ℝ → ℝ × ℝ) (x : ℝ × ℝ) :
    (planarJacobian f x).det = (fderiv ℝ f x).det := by
  change _ = LinearMap.det (fderiv ℝ f x).toLinearMap
  rw [← LinearMap.det_toMatrix (Module.Basis.finTwoProd ℝ)]
  rw [Matrix.det_fin_two, Matrix.det_fin_two]
  simp only [LinearMap.toMatrix_apply, Module.Basis.finTwoProd_zero, Module.Basis.finTwoProd_one]
  rfl

section Nondegeneracy

/-- The modal pairing as an alternating bilinear form. -/
def omegaForm (h : ι → ℝ) : LinearMap.BilinForm ℝ (State ι) :=
  LinearMap.mk₂ ℝ (omega h)
    (fun a b c => by
      simpa using omega_add_smul h a c b 1 0)
    (fun r a b => by
      simpa [omega] using omega_add_smul h 0 b a r 0)
    (fun a b c => by
      unfold omega
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply]
      ring)
    (fun r a b => by
      simp only [omega, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      ring)

theorem omegaForm_isAlt (h : ι → ℝ) : (omegaForm h).IsAlt := by
  intro x
  change omega h x x = 0
  simp [omega, mul_comm]

theorem omega_nondegenerate (hh : ∀ i, h i ≠ 0) {x : State ι}
    (hx : ∀ y, omega h x y = 0) : x = 0 := by
  classical
  ext i
  · have h₁ := hx (0, Pi.single i 1)
    simpa [omega, Pi.single_apply, mul_ite, ite_div, hh] using h₁
  · have h₂ := hx (Pi.single i 1, 0)
    simpa [omega, Pi.single_apply, mul_ite, ite_div, neg_ite, hh] using h₂

theorem omegaForm_nondegenerate (hh : ∀ i, h i ≠ 0) :
    (omegaForm h).Nondegenerate :=
  LinearMap.BilinForm.Nondegenerate.ofSeparatingLeft (fun _ hx => omega_nondegenerate hh hx)

/-- Tangent space to the fixed-energy section at `z`, where `L` is the
differential of the section function. -/
def sectionTangent (β : ℝ) (z : State ι) (L : State ι →L[ℝ] ℝ) : Submodule ℝ (State ι) :=
  LinearMap.ker (fderiv ℝ (energy β) z).toLinearMap ⊓ LinearMap.ker L.toLinearMap

theorem mem_sectionTangent {w z : State ι} {L : State ι →L[ℝ] ℝ} :
    w ∈ sectionTangent β z L ↔ fderiv ℝ (energy β) z w = 0 ∧ L w = 0 := Iff.rfl

/-- Pullback of the modal pairing to an arbitrary regular section. -/
def sectionForm (β : ℝ) (h : ι → ℝ) (z : State ι) (L : State ι →L[ℝ] ℝ) :
    LinearMap.BilinForm ℝ (sectionTangent β z L) :=
  (omegaForm h).restrict (sectionTangent β z L)

theorem sectionForm_isAlt (β : ℝ) (h : ι → ℝ) (z : State ι) (L : State ι →L[ℝ] ℝ) :
    (sectionForm β h z L).IsAlt := fun x => omegaForm_isAlt h x.val

end Nondegeneracy

section RegularSection

variable {w : State ι} {L : State ι →L[ℝ] ℝ}

private theorem exists_symplectic_normal (hh : ∀ i, h i ≠ 0) (ht : L (field β h w) ≠ 0) :
    ∃ y, omega h (field β h w) y ≠ 0 := by
  by_contra! hn
  exact ht (by rw [omega_nondegenerate hh hn, map_zero])

theorem sectionForm_nondegenerate (hh : ∀ i, h i ≠ 0) (ht : L (field β h w) ≠ 0) :
    (sectionForm β h w L).Nondegenerate := by
  apply LinearMap.BilinForm.Nondegenerate.ofSeparatingLeft
  intro x hx
  let F := field β h w
  have hF : L F ≠ 0 := ht
  have x0 := mem_sectionTangent.mp x.property
  have hxF : omega h F x.val = 0 := by
    have hd := x0.1
    rw [fderiv_energy_apply hh] at hd
    exact (mul_eq_zero.mp hd).resolve_left (by norm_num)
  have alt : ∀ a b : State ι, omega h a b = -omega h b a :=
    fun a b => ((omegaForm_isAlt h).neg_eq b a).symm
  have lin (a b c : State ι) (r : ℝ) : omega h a (b + r • c) =
      omega h a b + r * omega h a c := by
    change omegaForm h a (b + r • c) = omegaForm h a b + r * omegaForm h a c
    rw [map_add, map_smul, smul_eq_mul]
  have tan (y : State ι) (hy : omega h F y = 0) : omega h x.val y = 0 := by
    let r := -L y / L F
    have hz : y + r • F ∈ sectionTangent β w L := by
      rw [mem_sectionTangent, fderiv_energy_apply hh]
      constructor
      · change 2 * omega h F _ = 0
        rw [lin, hy, show omega h F F = 0 from omegaForm_isAlt h F]
        ring
      · rw [map_add, map_smul, smul_eq_mul]
        simp [r, hF]
    have ho : omega h x.val (y + r • F) = 0 := hx ⟨_, hz⟩
    rw [lin, alt x.val F, hxF, neg_zero, mul_zero, add_zero] at ho
    exact ho
  obtain ⟨n, hn⟩ := exists_symplectic_normal hh ht
  change omega h F n ≠ 0 at hn
  let a := -omega h x.val n / omega h F n
  have ha : x.val + a • F = 0 := by
    apply omega_nondegenerate hh
    intro y
    have hy := tan (y + (-omega h F y / omega h F n) • n) (by
      rw [lin, div_mul_cancel₀ _ hn, add_neg_cancel])
    rw [lin] at hy
    rw [alt, lin, alt y x.val, alt y F]
    dsimp only [a]
    field_simp [hn] at hy ⊢
    linarith
  have hz := congrArg L ha
  rw [map_add, map_smul, smul_eq_mul, x0.2, zero_add, map_zero] at hz
  rw [(mul_eq_zero.mp hz).resolve_right hF, zero_smul, add_zero] at ha
  exact Subtype.ext ha

/-- A transverse section on a regular energy level has codimension two. -/
theorem sectionTangent_finrank (hh : ∀ i, h i ≠ 0) (ht : L (field β h w) ≠ 0) :
    2 + Module.finrank ℝ (sectionTangent β w L) = 2 * Fintype.card ι := by
  obtain ⟨n, hn⟩ := exists_symplectic_normal hh ht
  let F := field β h w
  let D := (fderiv ℝ (energy β) w).toLinearMap
  have dF : D F = 0 := by
    change fderiv ℝ (energy β) w F = 0
    rw [fderiv_energy_apply hh, show omega h (field β h w) F = 0 from omegaForm_isAlt h F,
      mul_zero]
  have dn : D n ≠ 0 := by
    change fderiv ℝ (energy β) w n ≠ 0
    rw [fderiv_energy_apply hh]
    exact mul_ne_zero (by norm_num) hn
  have onto : Function.Surjective (D.prod L.toLinearMap) := by
    rintro ⟨a,b⟩
    refine ⟨(a / D n) • n + ((b - a / D n * L n) / L F) • F, ?_⟩
    have hf : L F ≠ 0 := ht
    apply Prod.ext
    · change D _ = a
      simp [map_add, map_smul, dn, dF]
    · change L _ = b
      simp [map_add, map_smul, hf]
  have dim := LinearMap.finrank_range_add_finrank_ker (D.prod L.toLinearMap)
  rw [LinearMap.range_eq_top.mpr onto, LinearMap.ker_prod] at dim
  simpa [sectionTangent, D, State, Module.finrank_prod, two_mul] using! dim

end RegularSection

end Kirchhoff.Modal
