module

public import Kirchhoff.Dynamics.Hyperbolic
public import Kirchhoff.Dynamics.Lift
public import Kirchhoff.Dynamics.SmoothFlow
public import Kirchhoff.Slow.Coordinates
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Normed.Operator.Prod

@[expose] public section

/-!
# Physical hyperbolicity after the slow passage

At each end, take the two pairs of coordinates on a fixed-energy section
in the order internal, absent. The plane of vanishing absent coordinates is
invariant under the flow. Its symplectic orthogonal is therefore invariant
under the derivative. This gives two independent area-preserving blocks.
The full bounded-variation test then provides an eigenbasis for both blocks.

The condition number of the change to physical coordinates may depend
on the chosen positive detuning. We only take a maximum over the finitely
many marks of one fixed itinerary.
-/

noncomputable section

open Kirchhoff.Hyperbolic Set Filter
open scoped Topology ContDiff

namespace Kirchhoff.Slow.Endpoint

abbrev Phase := Plane × Plane
abbrev Matrix₄ := Phase →L[ℝ] Phase
abbrev Matrix₂ := Plane →L[ℝ] Plane

/-- The homogeneous recurrence has no nonzero bounded full orbit. -/
def NoKernel (A : ℤ → Matrix₄) : Prop :=
  ∀ z : ℤ → Phase, (∃ C : ℝ, ∀ n, ‖z n‖ ≤ C) →
    (∀ n, z (n + 1) = A n (z n)) → z = 0

/-- The first coordinate is propagated backwards, the second forwards.
Each group comprises exactly two real scalar coordinates. -/
def Split (M : Matrix₄) : Prop :=
  ∃ (E : Phase ≃L[ℝ] Plane × Plane) (U S : Plane →L[ℝ] Plane),
    ‖U‖ < 1 ∧ ‖S‖ < 1 ∧
      ∀ v : Phase, U (E (M v)).1 = (E v).1 ∧ (E (M v)).2 = S (E v).2

/-- The Poincaré two-form in these coordinates. -/
def form (f g : ℝ) (x y : Phase) : ℝ :=
  wedge x.1 y.1 / f + wedge x.2 y.2 / g

def Symplectic (M : Matrix₄) (f g : ℝ) : Prop :=
  ∀ x y, form f g (M x) (M y) = form f g x y

def PreservesPlane (M : Matrix₄) : Prop := ∀ x : Plane, (M (x, 0)).2 = 0

def active (M : Matrix₄) : Matrix₂ :=
  ContinuousLinearMap.fst ℝ Plane Plane ∘L (M ∘L ContinuousLinearMap.inl ℝ Plane Plane)

def absent (M : Matrix₄) : Matrix₂ :=
  ContinuousLinearMap.snd ℝ Plane Plane ∘L (M ∘L ContinuousLinearMap.inr ℝ Plane Plane)

theorem active_apply (M : Matrix₄) (x : Plane) : active M x = (M (x, 0)).1 := rfl
theorem absent_apply (M : Matrix₄) (x : Plane) : absent M x = (M (0, x)).2 := rfl


/-! ## Splitting at an invariant support -/

/-- Matrix identities in the physical chart. -/
structure Blocks (M : Matrix₄) : Prop where
  active_area : Area (active M)
  absent_area : Area (absent M)
  diagonal : ∀ v, M v = (active M v.1, absent M v.2)

theorem blocks_of_plane {M : Matrix₄} {f g : ℝ} (hf : f ≠ 0) (hg : g ≠ 0)
    (hs : Symplectic M f g) (hm : PreservesPlane M) : Blocks M := by
  have ha : Area (active M) := by
    intro x y
    have h := hs (x,0) (y,0)
    simp only [form, hm x, hm y, wedge_zero_left, zero_div, add_zero] at h
    exact (div_left_inj₀ hf).mp h
  have hu : Function.Surjective (active M) :=
    LinearMap.surjective_of_injective (f := (active M).toLinearMap) ha.inj
  have hzero (y : Plane) : (M (0,y)).1 = 0 := by
    have hw (v : Plane) : wedge v (M (0,y)).1 = 0 := by
      obtain ⟨x, rfl⟩ := hu v
      have h := hs (x,0) (0,y)
      simp only [form, hm x, wedge_zero_right, wedge_zero_left, zero_div, add_zero] at h
      exact (div_eq_zero_iff.mp h).resolve_right hf
    have h₁ := hw e₁
    have h₂ := hw e₂
    simp [wedge, e₁, e₂] at h₁ h₂
    exact Prod.ext h₂ h₁
  refine ⟨ha, ?_, ?_⟩
  · intro x y
    have h := hs (0,x) (0,y)
    simp only [form, hzero x, hzero y, wedge_zero_left, zero_div, zero_add] at h
    exact (div_left_inj₀ hg).mp h
  · rintro ⟨x,y⟩
    calc
      M (x,y) = M (x,0) + M (0,y) := by rw [← map_add]; simp
      _ = (active M x, absent M y) := by
        apply Prod.ext <;> simp [active_apply, absent_apply, hm x, hzero]

/-- A coordinate conjugacy need only be controlled along the fixed orbit. -/
theorem NoKernel.conjugate {A B : ℤ → Matrix₄} (hk : NoKernel A)
    (T : ℤ → Phase ≃L[ℝ] Phase) {R : ℝ}
    (hb : ∀ n, ‖(T n).symm.toContinuousLinearMap‖ ≤ R)
    (hc : ∀ n v, B n (T n v) = T (n + 1) (A n v)) : NoKernel B := by
  rintro z ⟨C, hC⟩ hz
  let x := fun n => (T n).symm (z n)
  have hR := (norm_nonneg _).trans (hb 0)
  have hxb (n : ℤ) : ‖x n‖ ≤ R * C :=
    ((T n).symm.toContinuousLinearMap.le_opNorm (z n)).trans
      (mul_le_mul (hb n) (hC n) (norm_nonneg _) hR)
  have hxr (n : ℤ) : x (n + 1) = A n (x n) := by
    apply (T (n+1)).injective
    simp only [x, ← hc, ContinuousLinearEquiv.apply_symm_apply, hz n]
  have h := hk x ⟨_,hxb⟩ hxr
  funext n
  apply (T n).symm.injective
  simpa only [Pi.zero_apply, map_zero, x] using congrFun h n

/-- Finite periodic changes of chart supply the inverse bound for fixed ε. -/
theorem NoKernel.periodic_conjugate {A B : ℤ → Matrix₄} (hk : NoKernel A)
    (T : ℤ → Phase ≃L[ℝ] Phase) {p : ℕ} (hp : 0 < p)
    (ht : Function.Periodic T (p : ℤ))
    (hc : ∀ n v, B n (T n v) = T (n+1) (A n v)) : NoKernel B := by
  let b := fun r : Fin p => ‖(T (r.val : ℤ)).symm.toContinuousLinearMap‖
  obtain ⟨R,hR⟩ := (Set.finite_range b).bddAbove
  have hp' : (0 : ℤ) < p := by exact_mod_cast hp
  apply hk.conjugate T (R := R) _ hc
  intro n
  have hr : (n % p).toNat < p :=
    (Int.toNat_lt (Int.emod_nonneg _ hp'.ne')).mpr (Int.emod_lt_of_pos _ hp')
  have he : T n = T (n % p) := by
    simpa only [Int.cast_id, Int.emod_add_ediv_mul] using ht.int_mul (n / p) (n % p)
  have h := hR (Set.mem_range_self (f := b) ⟨_,hr⟩)
  rw [he]
  simpa only [b, Int.toNat_of_nonneg (Int.emod_nonneg n hp'.ne')] using h

/-- Each block independently inherits the bounded-kernel test. -/
theorem NoKernel.blocks {A : ℤ → Matrix₄} (hk : NoKernel A) (hb : ∀ n, Blocks (A n)) :
    TrivialKernel (fun n => active (A n)) ∧ TrivialKernel (fun n => absent (A n)) := by
  constructor
  · rintro z ⟨C,hC⟩ hz
    have h : (fun n => (z n, (0 : Plane))) = (0 : ℤ → Phase) := by
      apply hk
      · exact ⟨C,fun n => norm_prod_le_iff.mpr
          ⟨hC n, by simpa using (norm_nonneg _).trans (hC n)⟩⟩
      · intro n
        rw [(hb n).diagonal, hz]
        simp
    exact funext fun n => congrArg Prod.fst (congrFun h n)
  · rintro z ⟨C,hC⟩ hz
    have h : (fun n => ((0 : Plane), z n)) = (0 : ℤ → Phase) := by
      apply hk
      · exact ⟨C,fun n => norm_prod_le_iff.mpr
          ⟨by simpa using (norm_nonneg _).trans (hC n), hC n⟩⟩
      · intro n
        rw [(hb n).diagonal, hz]
        simp
    exact funext fun n => congrArg Prod.snd (congrFun h n)

/-- The ordered product through the first n elementary hits. -/
def product (A : ℤ → Matrix₄) : ℕ → Matrix₄
  | 0 => ContinuousLinearMap.id ℝ Phase
  | n + 1 => A n ∘L product A n

theorem product_blocks {A : ℤ → Matrix₄} (hb : ∀ n, Blocks (A n)) (p : ℕ) (v : Phase) :
    product A p v = (advance (fun n => active (A n)) p v.1,
      advance (fun n => absent (A n)) p v.2) := by
  induction p with
  | zero => rfl
  | succ n ih =>
    simp only [product, ContinuousLinearMap.comp_apply, (hb n).diagonal, ih, advance,
      Function.comp_apply]

theorem period_saddles {A : ℤ → Matrix₄} (hk : NoKernel A) (hb : ∀ n, Blocks (A n))
    {p : ℕ} (hp : 0 < p) (hper : Function.Periodic A (p : ℤ)) :
    Saddle (advance (fun n => active (A n)) p) ∧
      Saddle (advance (fun n => absent (A n)) p) := by
  obtain ⟨ha,hd⟩ := hk.blocks hb
  exact ⟨periodic_saddle (fun n => (hb n).active_area) ha hp
      (hper.comp (fun B => (active B : Plane → Plane))),
    periodic_saddle (fun n => (hb n).absent_area) hd hp
      (hper.comp (fun B => (absent B : Plane → Plane)))⟩


/-! ## Actual stable and unstable planes -/

private theorem wedge_add_left (x y z : Plane) : wedge (x+y) z = wedge x z + wedge y z := by
  simp [wedge]
  ring

/-- Coordinates of a plane vector along a normalized saddle pair. -/
def dual (s u : Plane) (h : wedge s u = 1) : Plane ≃L[ℝ] Plane :=
  let B : Plane ≃ₗ[ℝ] Plane :=
    { toFun := fun z => (wedge s z, wedge z u)
      invFun := fun v => v.2 • s + v.1 • u
      left_inv := fun z => by
        simpa only [h, one_smul] using (wedge_decomp s u z).symm
      right_inv := fun v => by
        simp only [wedge_add_right, wedge_add_left, wedge_smul_left, wedge_smul_right, h,
          wedge_self, mul_zero, mul_one, zero_add, add_zero]
      map_add' := fun x y => by rw [wedge_add_left, wedge_add_right]; rfl
      map_smul' := fun a x => by rw [wedge_smul_left, wedge_smul_right]; rfl }
  B.toContinuousLinearEquiv

theorem dual_apply (s u : Plane) (h : wedge s u = 1) (v : Plane) :
    dual s u h v = (wedge s v, wedge v u) := rfl

/-- On a planar area-preserving block the inverse unstable multiplier
is the stable multiplier. -/
theorem saddleCoordinates {M : Plane → Plane} (ha : Area M) (hs : Saddle M) :
    ∃ (B : Plane ≃L[ℝ] Plane) (a : ℝ), |a| < 1 ∧
      ∀ v, a * (B (M v)).1 = (B v).1 ∧ (B (M v)).2 = a * (B v).2 := by
  obtain ⟨s,u,a,b,hw,hab,hsa,_,es,eu⟩ := hs
  refine ⟨dual s u hw, a, hsa, fun v => ?_⟩
  have h₁ := ha s v
  have h₂ := ha v u
  rw [es, wedge_smul_left] at h₁
  rw [eu, wedge_smul_right] at h₂
  simp only [dual_apply]
  exact ⟨h₁, by rw [← h₂, ← mul_assoc, hab, one_mul]⟩

def diagonal (a b : ℝ) : Matrix₂ :=
  (a • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (b • ContinuousLinearMap.snd ℝ ℝ ℝ)

theorem diagonal_apply (a b : ℝ) (x : Plane) :
    diagonal a b x = (a * x.1, b * x.2) := rfl

theorem diagonal_contracts {a b : ℝ} (ha : |a| < 1) (hb : |b| < 1) :
    ‖diagonal a b‖ < 1 := by
  have h : 0 ≤ max |a| |b| := (abs_nonneg a).trans (le_max_left _ _)
  refine lt_of_le_of_lt ((diagonal a b).opNorm_le_bound h ?_) (max_lt ha hb)
  intro x
  rw [diagonal_apply, norm_prod_le_iff]
  simp only [Real.norm_eq_abs, abs_mul]
  exact ⟨mul_le_mul (le_max_left _ _) (le_max_left _ _) (abs_nonneg _) h,
    mul_le_mul (le_max_right _ _) (le_max_right _ _) (abs_nonneg _) h⟩

/-- Reorder the four coordinates to put both expanding ones first. -/
def reorder (B C : Plane ≃L[ℝ] Plane) : Phase ≃L[ℝ] Phase :=
  (B.prodCongr C).trans (ContinuousLinearEquiv.prodProdProdComm ℝ ℝ ℝ ℝ ℝ)

theorem reorder_apply (B C : Plane ≃L[ℝ] Plane) (v : Phase) :
    reorder B C v = (((B v.1).1, (C v.2).1), ((B v.1).2, (C v.2).2)) := rfl

theorem split_of_saddles {M : Matrix₄} {A D : Plane → Plane}
    (ha : Area A) (hd : Area D) (sa : Saddle A) (sd : Saddle D)
    (hm : ∀ v, M v = (A v.1, D v.2)) : Split M := by
  obtain ⟨B,a,ha',hb⟩ := saddleCoordinates ha sa
  obtain ⟨C,d,hd',hc⟩ := saddleCoordinates hd sd
  refine ⟨reorder B C, diagonal a d, diagonal a d,
    diagonal_contracts ha' hd', diagonal_contracts ha' hd', fun v => ?_⟩
  simp only [hm, reorder_apply, diagonal_apply]
  exact ⟨Prod.ext (hb v.1).1 (hc v.2).1, Prod.ext (hb v.1).2 (hc v.2).2⟩

/-- A period in physical coordinates has exactly two stable and two unstable
directions. Repeating it to restore signs preserves this conclusion. -/
theorem periodic_split {A : ℤ → Matrix₄} (hk : NoKernel A) (hb : ∀ n, Blocks (A n))
    {p : ℕ} (hp : 0 < p) (hper : Function.Periodic A (p : ℤ)) :
    Split (product A p) := by
  obtain ⟨sa,sd⟩ := period_saddles hk hb hp hper
  exact split_of_saddles (area_advance (fun n => (hb n).active_area) p)
    (area_advance (fun n => (hb n).absent_area) p) sa sd (product_blocks hb p)


/-- Sign restoration repeats a signed period a positive number of times. -/
theorem Split.pow {M : Matrix₄} (hm : Split M) {n : ℕ} (hn : 0 < n) : Split (M ^ n) := by
  obtain ⟨E,U,S,hu,hs,h⟩ := hm
  refine ⟨E, U ^ n, S ^ n, (norm_pow_le _ _).trans_lt
    (pow_lt_one₀ (norm_nonneg _) hu hn.ne'), (norm_pow_le _ _).trans_lt
    (pow_lt_one₀ (norm_nonneg _) hs hn.ne'), ?_⟩
  clear hn
  induction n with
  | zero => intro v; rw [pow_zero,pow_zero,pow_zero]; exact ⟨rfl,rfl⟩
  | succ n ih =>
    intro v
    rw [pow_succ U, pow_succ' M, pow_succ' S]
    change (U ^ n) (U (E (M ((M ^ n) v))).1) = (E v).1 ∧
      (E (M ((M ^ n) v))).2 = S ((S ^ n) (E v).2)
    rw [(h ((M ^ n) v)).1, (h ((M ^ n) v)).2, (ih v).2]
    exact ⟨(ih v).1,rfl⟩

theorem Split.conjugate {M N : Matrix₄} (hm : Split M) (J : Phase ≃L[ℝ] Phase)
    (hc : ∀ v, J (N v) = M (J v)) : Split N := by
  obtain ⟨E,U,S,hu,hs,h⟩ := hm
  refine ⟨J.trans E, U, S, hu, hs, fun v => ?_⟩
  change U (E (J (N v))).1 = (E (J v)).1 ∧ (E (J (N v))).2 = S (E (J v)).2
  rw [hc v]
  exact h _

/-- Reverse the clock by exchanging the stable and unstable coordinates. -/
theorem Split.reverse {M N : Matrix₄} (hm : Split M)
    (hMN : ∀ v, M (N v) = v) : Split N := by
  obtain ⟨E,U,S,hu,hs,h⟩ := hm
  refine ⟨E.trans (ContinuousLinearEquiv.prodComm ℝ Plane Plane), S, U, hs, hu, fun v => ?_⟩
  have hv := h (N v)
  rw [hMN] at hv
  exact ⟨hv.2.symm,hv.1.symm⟩

theorem NoKernel.split_physical {A B : ℤ → Matrix₄} (hk : NoKernel A)
    (T : ℤ → Phase ≃L[ℝ] Phase) {r p : ℕ} (hr : 0 < r)
    (ht : Function.Periodic T (r : ℤ))
    (hc : ∀ n v, B n (T n v) = T (n+1) (A n v))
    (hb : ∀ n, Blocks (B n)) (hp : 0 < p) (hper : Function.Periodic B (p : ℤ)) :
    Split (product B p) ∧ Split (product B p ^ 2) := by
  have h := periodic_split (hk.periodic_conjugate T hr ht hc) hb hp hper
  exact ⟨h, h.pow (by decide)⟩


/-! ## Signed three-mode sections

The three indices are the marked mode, the free active mode and the absent
mode. In the first replacement the receiving index is placed last at the
source, and the departing index last at the target. Only one of these
orders is used along a fixed periodic end.
-/

section Physical

open Modal

abbrev Triple := State (Fin 3)
abbrev Frequencies := Fin 3 → ℝ

def pair (i : Fin 3) : Triple →L[ℝ] Plane :=
  let P : (Fin 3 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj i
  (P ∘L ContinuousLinearMap.fst ℝ _ _).prod (P ∘L ContinuousLinearMap.snd ℝ _ _)

theorem pair_apply (i : Fin 3) (z : Triple) : pair i z = (z.1 i,z.2 i) := rfl

/-- Drop the marked pair. -/
def read : Triple →L[ℝ] Phase := (pair 1).prod (pair 2)

theorem read_apply (z : Triple) : read z = ((z.1 1,z.2 1),(z.1 2,z.2 2)) := rfl

/-- For a split low mode, the mark has weight one. For an unchanged
low mode the extra term is suppressed. -/
def mark (w : ℝ) (q r : Plane) := q.1 * q.2 + w * (r.1 * r.2)

theorem mark_single (x : ℝ) (r : Plane) : mark 0 (x,0) r = 0 := by simp [mark]

theorem mark_split (ε x θ ℓ : ℝ) :
    let a := Coordinates.chart ε ((x,0), (θ,ℓ))
    mark 1 a.1 a.2 = 0 := by
  simp [mark, Coordinates.chart, Coordinates.mix, Coordinates.aux, Coordinates.perp]
  ring

theorem mark_swap (p q : Plane) : mark 1 q p = mark 1 p q := by simp [mark, add_comm]

def sectionValue (w : ℝ) (z : Triple) : ℝ := mark w (pair 0 z) (pair 2 z)

theorem sectionValue_sign {e : Frequencies} (he : ∀ i, e i ^ 2 = 1)
    (w : ℝ) (z : Triple) :
    sectionValue w (reflectPairs e z) = sectionValue w z := by
  have hs (a b : ℝ) (i : Fin 3) : e i * a * (e i * b) = a * b := by
    rw [show e i * a * (e i * b) = e i ^ 2 * (a * b) by ring, he, one_mul]
  simp only [sectionValue, mark, pair_apply, reflectPairs, hs]

/-- At the distinguished plane the first variation of the marked
velocity vanishes, even for the rotated mark. -/
theorem marker_tangent {χ : Phase → Triple} {x : Phase} {w : ℝ}
    (hd : DifferentiableAt ℝ χ x) (hx : (χ x).1 0 ≠ 0)
    (hz : pair 2 (χ x) = 0)
    (hm : ∀ᶠ y in 𝓝 x, sectionValue w (χ y) = 0) (v : Phase) :
    (fderiv ℝ χ x v).2 0 = 0 := by
  have hx₂ : (χ x).1 2 = 0 := congrArg Prod.fst hz
  have hv₂ : (χ x).2 2 = 0 := congrArg Prod.snd hz
  have hv : (χ x).2 0 = 0 := by
    have h := hm.self_of_nhds
    simp only [sectionValue, mark, pair_apply, hx₂, zero_mul, mul_zero, add_zero] at h
    exact (mul_eq_zero.mp h).resolve_left hx
  have h (i : Fin 3) := (pair i).hasFDerivAt.comp x hd.hasFDerivAt
  have hq := (h 0).fst.mul (h 0).snd
  have hr := (h 2).fst.mul (h 2).snd
  have ha := hq.add (hr.const_mul w)
  have hb := ha.unique ((hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) x).congr_of_eventuallyEq hm)
  have ht := DFunLike.congr_fun hb v
  simp [pair_apply, hx₂, hv₂, hv] at ht
  exact ht.resolve_left hx

theorem omega_read (h : Frequencies) {v w : Triple} (hv : v.2 0 = 0) (hw : w.2 0 = 0) :
    omega h v w = form (h 1) (h 2) (read v) (read w) := by
  simp [omega, Fin.sum_univ_succ, hv, hw, form, wedge, read_apply]

/-- Restrict a differentiable map to a neighbourhood of the internal plane. -/
theorem preservesPlane_fderiv {F : Phase → Phase} {p : Plane}
    (hF : DifferentiableAt ℝ F (p,0))
    (hp : ∀ᶠ x in 𝓝 p, (F (x,0)).2 = 0) : PreservesPlane (fderiv ℝ F (p,0)) := by
  let i := ContinuousLinearMap.inl ℝ Plane Plane
  have h : HasFDerivAt F (fderiv ℝ F (p,0)) (i p) := hF.hasFDerivAt
  have hd := (h.comp p i.hasFDerivAt).snd
  have he := hd.unique ((hasFDerivAt_const (𝕜 := ℝ) (0 : Plane) p).congr_of_eventuallyEq hp)
  exact fun v => DFunLike.congr_fun he v

variable {β E w : ℝ} {h e : Frequencies} {p : Plane}
  {χ : Phase → Triple} {τ : Phase → ℝ}

/-- The initial chart, followed by the full three-mode evolution. -/
def fly (β : ℝ) (h : Frequencies) (χ : Phase → Triple) (q : Phase × ℝ) : Triple :=
  flow β h (χ q.1) q.2

/-- The ambient endpoint before reading off the two free modal pairs. -/
def hit (β : ℝ) (h e : Frequencies) (χ : Phase → Triple) (τ : Phase → ℝ) : Phase → Triple :=
  signedHit (fly β h χ) τ e

/-- The signed return in physical section coordinates. -/
def physical (β : ℝ) (h e : Frequencies) (χ : Phase → Triple) (τ : Phase → ℝ) : Phase → Phase :=
  read ∘ hit β h e χ τ

theorem fly_smooth {x : Phase} (hχ : ContDiffAt ℝ 2 χ x) (β : ℝ)
    (h : Frequencies) (t : ℝ) : ContDiffAt ℝ 2 (fly β h χ) (x,t) := by
  have hq : ContDiffAt ℝ 2 (fun p : Phase × ℝ => (χ p.1,p.2)) (x,t) :=
    (hχ.comp (x,t) contDiffAt_fst).prodMk contDiffAt_snd
  exact ((contDiff_flow_state_time β h).of_le (by simp)).contDiffAt.comp (x,t) hq

theorem hit_absent (β : ℝ) (h e : Frequencies) (χ : Phase → Triple) (τ : Phase → ℝ)
    (x : Plane) (hch : read (χ (x,0)) = (x,0)) :
    pair 2 (hit β h e χ τ (x,0)) = 0 := by
  have h0 : pair 2 (χ (x,0)) = 0 := congrArg Prod.snd hch
  obtain ⟨hu,hv⟩ := flow_pair_zero β h (χ (x,0)) 2
    ⟨congrArg Prod.fst h0, congrArg Prod.snd h0⟩ (τ (x,0))
  simp [pair_apply, hit, signedHit, fly, reflectPairs, hu, hv]

/-- For the two kinds of transverse mark the weighted form is exactly
the sum of the two unmarked area forms. The conclusion concerns the actual
derivative with the event time differentiated. -/
theorem physical_blocks (hh : ∀ i, h i ≠ 0) (he : ∀ i, e i ^ 2 = 1)
    (hχ : ContDiffAt ℝ 2 χ (p,0)) (hτ : DifferentiableAt ℝ τ (p,0))
    (hc : ∀ᶠ y in 𝓝 (p,(0 : Plane)), energy β (χ y) = E)
    (hread : ∀ᶠ y in 𝓝 (p,(0 : Plane)), read (χ y) = y)
    (hin : (χ (p,0)).1 0 ≠ 0) (hout : (hit β h e χ τ (p,0)).1 0 ≠ 0)
    (hm : ∀ᶠ y in 𝓝 (p,(0 : Plane)), sectionValue w (χ y) = 0)
    (hm' : ∀ᶠ y in 𝓝 (p,(0 : Plane)), sectionValue w (hit β h e χ τ y) = 0) :
    Blocks (fderiv ℝ (physical β h e χ τ) (p,0)) := by
  have hG := fly_smooth hχ β h
  have di := hχ.differentiableAt (by norm_num)
  have dout : DifferentiableAt ℝ (hit β h e χ τ) (p,0) :=
    differentiableAt_signedHit ((hG _).differentiableAt (by norm_num)) hτ e
  have hread₀ : read (χ (p,0)) = (p,0) := hread.self_of_nhds
  have hi := marker_tangent di hin (show pair 2 (χ (p,0)) = 0 from congrArg Prod.snd hread₀) hm
  have ho := marker_tangent dout hout (hit_absent β h e χ τ p hread₀) hm'
  have hrt := read.hasFDerivAt.comp (p,0) di.hasFDerivAt
  have hri := hrt.unique ((hasFDerivAt_id (𝕜 := ℝ) (p, (0 : Plane))).congr_of_eventuallyEq hread)
  have hinit (v : Phase) : read (fderiv ℝ χ (p,0) v) = v := DFunLike.congr_fun hri v
  have hr : HasFDerivAt (physical β h e χ τ)
      (read ∘L fderiv ℝ (hit β h e χ τ) (p,0)) (p,0) :=
    read.hasFDerivAt.comp _ dout.hasFDerivAt
  apply blocks_of_plane (hh 1) (hh 2)
  · intro v z
    have hE : ∀ᶠ y in 𝓝 (p,(0 : Plane)), energy β (fly β h χ (y,0)) = E := by
      simpa only [fly, flow_zero] using hc
    have hsym := omega_fderiv_signedHit (G := fly β h χ) hh he
      (convex_univ : Convex ℝ (univ : Set ℝ)) (mem_univ _) (mem_univ _)
      (fun a _ => hG a)
      (fun a _ => Eventually.of_forall fun y => hasDerivAt_flow β h (χ y) a)
      hE hτ v z
    rw [show (fun y => fly β h χ (y,0)) = χ from funext fun y => flow_zero β h (χ y)] at hsym
    change omega h (fderiv ℝ (hit β h e χ τ) (p,0) v)
      (fderiv ℝ (hit β h e χ τ) (p,0) z) = _ at hsym
    rw [omega_read h (ho v) (ho z), omega_read h (hi v) (hi z), hinit, hinit] at hsym
    rw [hr.fderiv]
    exact hsym
  · apply preservesPlane_fderiv hr.differentiableAt
    have ct : Tendsto (fun y : Plane => (y, (0 : Plane))) (𝓝 p) (𝓝 (p,0)) :=
      (continuous_id.prodMk continuous_const).tendsto p
    filter_upwards [ct.eventually hread] with y hy
    exact hit_absent β h e χ τ y hy

end Physical

end Kirchhoff.Slow.Endpoint
