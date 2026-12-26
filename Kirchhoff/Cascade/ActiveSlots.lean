module

public import Kirchhoff.Cascade.Gluing
public import Kirchhoff.Cascade.WeightedProfiles

@[expose] public section

/-!
# Active coordinates in the full modal table

The omitted pair may change across a switch. Input and output have
separate embeddings, each excluding exactly its own marked pair.
Conjugation of the derivative is proved by the chain rule, including
the zero coordinates outside the active set.
-/

noncomputable section

namespace Kirchhoff.Cascade.ActiveSlots

open Kirchhoff.Modal Gluing

variable {ι J K : Type*} [Fintype ι] [Fintype J] [Fintype K]
  (e : J ↪ ι) (e' : K ↪ ι)

def extract : Chart ι →L[ℝ] Chart J :=
  LinearMap.toContinuousLinearMap {
    toFun := fun y j => y (e j)
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }

omit [Fintype J] in
@[simp] theorem extract_apply (y : Chart ι) (j : J) :
    extract e y j = y (e j) := rfl

/-- Insert retained coordinates into the common table. -/
def pad : Chart J →L[ℝ] Chart ι :=
  LinearMap.toContinuousLinearMap {
    toFun := fun a => Function.extend e a 0
    map_add' := by
      intro a b
      funext i
      by_cases h : i ∈ Set.range e
      · obtain ⟨j, rfl⟩ := h
        simp only [Pi.add_apply, e.injective.extend_apply]
      · simp only [Pi.add_apply, Function.extend_apply' (f := e) _ _ i h,
          Pi.zero_apply, add_zero]
    map_smul' := by
      intro c a
      funext i
      by_cases h : i ∈ Set.range e
      · obtain ⟨j, rfl⟩ := h
        simp only [Pi.smul_apply, e.injective.extend_apply, RingHom.id_apply]
      · simp only [Pi.smul_apply, Function.extend_apply' (f := e) _ _ i h,
          Pi.zero_apply, smul_zero] }


omit [Fintype ι] in
@[simp] theorem pad_apply (a : Chart J) (j : J) : pad e a (e j) = a j :=
  e.injective.extend_apply a 0 j

omit [Fintype ι] in
theorem pad_off (a : Chart J) {i : ι} (hi : i ∉ Set.range e) : pad e a i = 0 :=
  Function.extend_apply' (f := e) a 0 i hi

@[simp] theorem extract_pad (a : Chart J) : extract e (pad e a) = a :=
  funext (pad_apply e a)

theorem pad_injective : Function.Injective (pad e) :=
  Function.LeftInverse.injective (extract_pad e)

theorem extract_le (y : Chart ι) : ‖extract e y‖ ≤ ‖y‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun j => norm_le_pi_norm y (e j)

@[simp] theorem norm_pad (a : Chart J) : ‖pad e a‖ = ‖a‖ := by
  refine le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 ?_) ?_
  · intro i
    by_cases hi : i ∈ Set.range e
    · obtain ⟨j, rfl⟩ := hi
      rw [pad_apply]
      exact norm_le_pi_norm a j
    · rw [pad_off e a hi, norm_zero]
      exact norm_nonneg _
  · simpa only [extract_pad] using extract_le e (pad e a)


def Covers (A : Finset ι) (r : ι) : Prop :=
  ∀ i, i ∈ Set.range e ↔ i ∈ A ∧ i ≠ r

variable {A : Finset ι} {r r' : ι}

theorem pad_extract [DecidableEq ι] (h : Covers e A r) (y : Chart ι) :
    pad e (extract e y) = Gluing.restrict A r y := by
  funext i
  unfold Gluing.restrict
  split
  · next hi =>
    obtain ⟨j, rfl⟩ := (h i).2 hi
    exact pad_apply e (extract e y) j
  · next hi => exact pad_off e _ (mt (h i).1 hi)

/-- Extend an ideal return to ambient coordinates by ignoring the
unused inputs and filling the unused outputs with zero. -/
def liftMap (F : Chart J → Chart K) : Chart ι → Chart ι :=
  fun y => pad e' (F (extract e y))

@[simp] theorem liftMap_pad (F : Chart J → Chart K) (a : Chart J) :
    liftMap e e' F (pad e a) = pad e' (F a) := by
  simp [liftMap]

variable {F : Chart J → Chart K} {a : Chart J}

theorem fderiv_liftMap_apply (hF : DifferentiableAt ℝ F a) (u : Chart ι) :
    fderiv ℝ (liftMap e e' F) (pad e a) u =
      pad e' (fderiv ℝ F a (extract e u)) := by
  have h₁ : HasFDerivAt F (fderiv ℝ F a) (extract e (pad e a)) := by
    rw [extract_pad]
    exact hF.hasFDerivAt
  have h₂ := h₁.comp (pad e a) (extract e).hasFDerivAt
  exact DFunLike.congr_fun (((pad e').hasFDerivAt.comp (pad e a) h₂).fderiv) u


def correction (A : Finset ι) (F : Chart J → Chart K) (a w : Chart J)
    (w' : Chart K) : Correction ι where
  active := A
  a := pad e a
  F := liftMap e e' F
  w := pad e w
  w' := pad e' w'

variable [DecidableEq ι]

theorem linear_iff (h : Covers e A r) (h' : Covers e' A r')
    (hF : DifferentiableAt ℝ F a) {w : Chart J} {w' : Chart K}
    {y : Chart ι} {Y : State ι} :
    (correction e e' A F a w w').LinearStep r r' y Y ↔
      w' - fderiv ℝ F a w =
        extract e' (slot Y) - F a - fderiv ℝ F a (extract e y - a) := by
  simp only [Correction.LinearStep, correction, ← pad_extract e h, ← pad_extract e' h',
    liftMap_pad, fderiv_liftMap_apply e e' hF, map_sub, extract_pad]
  simp only [← map_sub, (pad_injective e').eq_iff]


theorem fixed_iff (h : Covers e A r) (h' : Covers e' A r')
    {w : Chart J} {w' : Chart K} {y y' : Chart ι} :
    (correction e e' A F a w w').Fixed r r' y y' ↔
      extract e y = a + w ∧ extract e' y' = F a + w' := by
  simp only [Correction.Fixed, correction, ← pad_extract e h, ← pad_extract e' h',
    liftMap_pad, ← map_add, (pad_injective e).eq_iff, (pad_injective e').eq_iff]


open UniformInverse

/-- Undo the two receiving-node factors and the two source-node
factors in a weighted variational equation. -/
theorem unscale_iff {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (D : ℤ → V →L[ℝ] V) (P : ℤ → W ≃L[ℝ] V)
    {δ : ℝ} (hd : 0 < δ) (i : ℤ) (x y : W) (R : V) :
    δ • P (i+1) y - D i (δ • P i x) = R ↔
      y - conjugate D P i x = δ⁻¹ • (P (i+1)).symm R := by
  rw [← scaled_residual D P hd]
  exact ((smul_right_injective W (inv_ne_zero hd.ne')).eq_iff.trans
    (P (i+1)).symm.injective.eq_iff).symm

/-- A recurrence solved in weighted coordinates is precisely the
linear step used for gluing. The active index set is the same at both
ends, but its assignment to physical labels can change. -/
theorem weighted_iff (d : J ↪ ι) (h : Covers e A r) (h' : Covers d A r')
    {F : Chart J → Chart J} (hF : DifferentiableAt ℝ F a)
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (D : ℤ → Chart J →L[ℝ] Chart J) (P : ℤ → W ≃L[ℝ] Chart J)
    {δ : ℝ} (hd : 0 < δ) (i : ℤ) (hD : D i = fderiv ℝ F a)
    {y : Chart ι} {Y : State ι} (u v : W) :
    (correction e d A F a (δ • P i u) (δ • P (i+1) v)).LinearStep r r' y Y ↔
      v - conjugate D P i u = δ⁻¹ • (P (i+1)).symm
        (extract d (slot Y) - F a - D i (extract e y - a)) := by
  rw [linear_iff e d h h' hF, ← hD]
  exact unscale_iff D P hd i u v _

end Kirchhoff.Cascade.ActiveSlots
