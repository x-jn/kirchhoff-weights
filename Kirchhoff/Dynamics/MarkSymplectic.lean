module

public import Kirchhoff.Dynamics.MarkReturn
public import Kirchhoff.Dynamics.Dichotomy

@[expose] public section

/-!
# The symplectic form in the independent coordinates of a marked section

At a mark the omitted position is identically zero. Its recovered velocity
can vary, but makes no contribution to the restricted form. The source and
arrival marks need not coincide.
-/

noncomputable section

open Set Filter Finset Module
open scoped ContDiff Topology

namespace Kirchhoff.Modal.Mark

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {r k : ι} {β E : ℝ}
    {h : ι → ℝ} {q : Coords r}

/-- Regroup the unmarked positions and velocities as a modal state. -/
def unmarked (r : ι) : Coords r ≃ₗ[ℝ] State {i // i ≠ r} where
  toFun x := (fun i => (x i).1, fun i => (x i).2)
  invFun z := fun i => (z.1 i, z.2 i)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Weighted symplectic form on independent section coordinates. -/
def coordForm (h : ι → ℝ) (r : ι) : LinearMap.BilinForm ℝ (Coords r) :=
  (omegaForm (fun j : {i // i ≠ r} => h j)).comp
    (unmarked r).toLinearMap (unmarked r).toLinearMap

theorem coordForm_apply (h : ι → ℝ) (r : ι) (x y : Coords r) :
    coordForm h r x y = ∑ i : {i // i ≠ r},
      ((x i).1 * (y i).2 - (x i).2 * (y i).1) / h i := rfl

theorem coordForm_isAlt (h : ι → ℝ) (r : ι) : (coordForm h r).IsAlt :=
  fun x => omegaForm_isAlt _ (unmarked r x)

theorem coordForm_nondegenerate (hh : ∀ i, h i ≠ 0) (r : ι) :
    (coordForm h r).Nondegenerate := by
  apply LinearMap.BilinForm.Nondegenerate.ofSeparatingLeft
  intro x hx
  apply (unmarked r).injective
  rw [map_zero]
  apply omega_nondegenerate (h := fun i : {i // i ≠ r} => h i) (fun j => hh j)
  intro y
  obtain ⟨w,rfl⟩ := (unmarked r).surjective y
  exact hx w

theorem coordForm_read (h : ι → ℝ) {x y : State ι} (hx : x.1 r = 0) (hy : y.1 r = 0) :
    coordForm h r (read r x) (read r y) = omega h x y := by
  rw [coordForm_apply, omega, ← Finset.sum_erase_add _ _ (mem_univ r)]
  rw [hx, hy, zero_mul, mul_zero, sub_zero, zero_div, add_zero]
  exact (Finset.sum_subtype (p := fun i => i ≠ r) (univ.erase r) (by simp)
    (fun i => (x.1 i * y.2 i - x.2 i * y.1 i) / h i)).symm

/-- The coordinate projection is linear, including at marks whose positive
velocity is reconstructed by the nonlinear square-root formula. -/
theorem fderiv_read_apply (r : ι) (x y : State ι) :
    fderiv ℝ (read r) x y = read r y := by
  let R : State ι →L[ℝ] Coords r :=
    { toFun := read r
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      cont := (contDiff_read r 1).continuous }
  exact DFunLike.congr_fun (R.hasFDerivAt (x := x)).fderiv y

theorem fderiv_lift_marked (hq : q ∈ domain β E r) (v : Coords r) :
    (fderiv ℝ (lift β E r) q v).1 r = 0 := by
  let R : State ι →L[ℝ] ℝ := (ContinuousLinearMap.proj r).comp
    (ContinuousLinearMap.fst ℝ (ι → ℝ) (ι → ℝ))
  have d := R.hasFDerivAt.comp q
    ((contDiffAt_lift 1 hq).differentiableAt one_ne_zero).hasFDerivAt
  have he : R ∘ lift β E r = (fun _ => 0) := funext (lift_x β E r)
  rw [he] at d
  exact DFunLike.congr_fun (d.unique (hasFDerivAt_const 0 q)) v

theorem omega_fderiv_lift (h : ι → ℝ) (hq : q ∈ domain β E r) (v w : Coords r) :
    omega h (fderiv ℝ (lift β E r) q v) (fderiv ℝ (lift β E r) q w) = coordForm h r v w := by
  have left (u : Coords r) : read r (fderiv ℝ (lift β E r) q u) = u := by
    rw [← fderiv_read_apply r (lift β E r q)]
    exact DFunLike.congr_fun (fderiv_read_lift hq) u
  rw [← coordForm_read h (fderiv_lift_marked hq v) (fderiv_lift_marked hq w), left, left]

theorem coordForm_bound (h : ι → ℝ) (r : ι) (v w : Coords r) :
    |coordForm h r v w| ≤
      (∑ i : {i // i ≠ r}, 2 / |h i|) * ‖v‖ * ‖w‖ := by
  rw [coordForm_apply, Finset.sum_mul, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
  intro i _
  have fst (x : Coords r) : |(x i).1| ≤ ‖x‖ :=
    (norm_fst_le (x i)).trans (norm_le_pi_norm x i)
  have snd (x : Coords r) : |(x i).2| ≤ ‖x‖ :=
    (norm_snd_le (x i)).trans (norm_le_pi_norm x i)
  rw [abs_div]
  calc
    _ ≤ (‖v‖ * ‖w‖ + ‖v‖ * ‖w‖) / |h i| := by
      apply div_le_div_of_nonneg_right _ (abs_nonneg _)
      apply (abs_sub _ _).trans
      rw [abs_mul, abs_mul]
      exact add_le_add (mul_le_mul (fst v) (snd w) (abs_nonneg _) (norm_nonneg _))
        (mul_le_mul (snd v) (fst w) (abs_nonneg _) (norm_nonneg _))
    _ = _ := by ring

namespace Branch

variable (b : Branch r k) {p : Params r}

/-- For fixed frequencies the derivative of every marked flight identifies
the two physical section forms. This remains valid for negative flight times. -/
theorem coordForm_flight (hp : p ∈ b.source) (hh : ∀ i, p.1.2 i ≠ 0) (u v : Coords r) :
    coordForm p.1.2 k (fderiv ℝ (b.flight p.1) p.2 u) (fderiv ℝ (b.flight p.1) p.2 v) =
      coordForm p.1.2 r u v := by
  let G := fun z : Coords r × ℝ => arc (p.1,z.1) z.2
  let τ := fun y => b.time (p.1,y)
  have hg (s : ℝ) : ContDiffAt ℝ 2 G (p.2,s) := by
    have hcomp : ContDiffAt ℝ 2 (fun z : Coords r × ℝ => ((p.1,z.1),z.2)) (p.2,s) :=
      ((contDiffAt_const (c := p.1)).prodMk contDiffAt_fst).prodMk contDiffAt_snd
    have H : ContDiffAt ℝ 2 (fun w : Params r × ℝ => arc w.1 w.2) (p,s) :=
      (contDiffAt_arc (b.valid hp) s).of_le (by simp)
    exact H.comp (p.2,s) hcomp
  have hd (s : ℝ) : ∀ᶠ y in 𝓝 p.2, HasDerivAt (fun t => G (y,t))
      (field p.1.1.1 p.1.2 (G (y,s))) s :=
    Eventually.of_forall fun y => hasDerivAt_flow p.1.1.1 p.1.2 (start (p.1,y)) s
  have τd : DifferentiableAt ℝ τ p.2 :=
    ((b.contDiffAt_time hp).differentiableAt (by simp)).comp p.2
      ((differentiableAt_const p.1).prodMk differentiableAt_id)
  have src : ∀ᶠ y in 𝓝 p.2, (p.1,y) ∈ b.source :=
    (tendsto_const_nhds.prodMk_nhds tendsto_id).eventually (b.isOpen_source.mem_nhds hp)
  have hE : ∀ᶠ y in 𝓝 p.2, energy p.1.1.1 (G (y,0)) = p.1.1.2 :=
    src.mono fun y hy => arc_energy (b.valid hy) 0
  have pair := omega_fderiv_signedHit hh (e := fun _ => 1) (by simp) convex_univ
    (mem_univ 0) (mem_univ (τ p.2)) (fun s _ => hg s) (fun s _ => hd s) hE τd u v
  have left : signedHit G τ (fun _ => 1) =ᶠ[𝓝 p.2]
      (lift p.1.1.1 p.1.1.2 k ∘ b.flight p.1) := by
    filter_upwards [src] with y hy
    have eq : lift p.1.1.1 p.1.1.2 k (b.flight p.1 y) = b.hit (p.1,y) := b.start_advance hy
    rw [Function.comp_apply, eq]
    change reflectPairs (fun _ => 1) (b.hit (p.1,y)) = _
    simp [reflectPairs]
  have right : (fun y => G (y,0)) = lift p.1.1.1 p.1.1.2 r := by
    funext y
    simp [G, arc, start]
  have hq : b.flight p.1 p.2 ∈ domain p.1.1.1 p.1.1.2 k := b.advance_mem hp
  rw [left.fderiv_eq, right, fderiv_comp p.2 ((contDiffAt_lift 1 hq).differentiableAt one_ne_zero)
    ((b.contDiffAt_flight hp).differentiableAt (by simp))] at pair
  simp only [ContinuousLinearMap.comp_apply] at pair
  rw [omega_fderiv_lift _ hq, omega_fderiv_lift _ (b.valid hp)] at pair
  exact pair

end Branch

theorem finrank_coords (r : ι) : finrank ℝ (Coords r) = 2 * (Fintype.card ι - 1) := by
  have hc : Fintype.card {i // i ≠ r} = Fintype.card ι - 1 := by
    simpa only [Fintype.card_subtype_eq] using Fintype.card_subtype_compl (fun i => i = r)
  rw [(unmarked r).finrank_eq, two_mul]
  simp only [State, finrank_prod, finrank_pi, hc]

/-- Dimensions at all marks of a bi-infinite run on one section. In the
two-mode problem the dimensions are one and one, and after duplication
they are two and two. -/
theorem dimensions_of_flights {a : (ℝ × ℝ) × (ι → ℝ)} {b : ℤ → Branch r r}
    {p : ℤ → Coords r} {A : ℤ → Coords r →L[ℝ] Coords r} {K : ℝ}
    (hp : ∀ n, (a,p n) ∈ (b n).source) (hh : ∀ i, a.2 i ≠ 0)
    (hA : ∀ n, A n = fderiv ℝ ((b n).flight a) (p n))
    (hinv : Bilateral.HasInverse A (fun _ => 1) K) (m : ℤ) :
    IsCompl (Dichotomy.forward A m) (Dichotomy.backward A m) ∧
    finrank ℝ (Dichotomy.forward A m) = Fintype.card ι - 1 ∧
    finrank ℝ (Dichotomy.backward A m) = Fintype.card ι - 1 := by
  refine ⟨Dichotomy.isCompl_of_inverse hinv m, ?_⟩
  have hpres (n : ℤ) (u v : Coords r) : coordForm a.2 r (A n u) (A n v) = coordForm a.2 r u v := by
    rw [hA]
    exact (b n).coordForm_flight (hp n) hh u v
  have dims := Dichotomy.half_dimensions (Ω := fun _ => coordForm a.2 r) (k := m)
    hinv hpres (fun _ => coordForm_bound a.2 r) (coordForm_nondegenerate hh r)
  rw [finrank_coords r] at dims
  omega

end Kirchhoff.Modal.Mark
