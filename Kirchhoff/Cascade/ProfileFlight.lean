module

public import Kirchhoff.Cascade.SlotLabels
public import Kirchhoff.Dynamics.MarkReturn

@[expose] public section

/-!
# Physical section flights in profile coordinates

A profile uses one index set on both sides of its central flight. The
physical chart omits a different oscillator on the two sides of an F
switch. The two coordinate maps are isometries and the variational
equation transforms by their exact left and right actions.
-/

noncomputable section

namespace Kirchhoff.Cascade.Trial.ProfileFlight

open Kirchhoff.Modal Gluing
open scoped ContDiff

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] {o k : ι}

abbrev Axis (o : ι) := {j : ι // j ≠ o}

variable (e : κ ≃ Axis o) (d : κ ≃ Axis k)

def coordinates : Chart κ ≃ₗᵢ[ℝ] Mark.Coords o where
  toFun q := fun j => q (e.symm j)
  invFun q := fun j => q (e j)
  left_inv q := by funext j; simp
  right_inv q := by funext j; simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' q := by
    refine le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 ?_)
      ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 ?_)
    · intro j
      exact norm_le_pi_norm q (e.symm j)
    · intro j
      change ‖q j‖ ≤ ‖fun l : Axis o => q (e.symm l)‖
      simpa only [e.symm_apply_apply] using
        norm_le_pi_norm (fun l => q (e.symm l)) (e j)

@[simp] theorem coordinates_apply (q : Chart κ) (j : Axis o) :
    coordinates e q j = q (e.symm j) := rfl

@[simp] theorem coordinates_symm_apply (q : Mark.Coords o) (j : κ) :
    (coordinates e).symm q j = q (e j) := rfl


variable (b : Mark.Branch o k) (a : (ℝ × ℝ) × (ι → ℝ))

/-- The branch in the fixed profile coordinates. -/
def transform (q : Chart κ) : Chart κ :=
  (coordinates d).symm (b.flight a (coordinates e q))

theorem transform_apply (q : Chart κ) (j : κ) :
    transform e d b a q j = b.flight a (coordinates e q) (d j) := rfl

@[simp] theorem coordinates_transform (q : Chart κ) :
    coordinates d (transform e d b a q) = b.flight a (coordinates e q) :=
  (coordinates d).apply_symm_apply _

@[simp] theorem transform_symm (q : Mark.Coords o) :
    transform e d b a ((coordinates e).symm q) = (coordinates d).symm (b.flight a q) := by
  simp [transform]

variable {q : Chart κ}

private theorem smooth_conjugate {X Y Z : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (L : X ≃ₗᵢ[ℝ] Y) (R : X ≃ₗᵢ[ℝ] Z)
    {f : Y → Z} {x : X} (hf : ContDiffAt ℝ ∞ f (L x)) :
    ContDiffAt ℝ ∞ (fun u => R.symm (f (L u))) x := by
  have hL : ContDiffAt ℝ ∞ L x := L.toContinuousLinearEquiv.contDiff.contDiffAt
  have hR : ContDiffAt ℝ ∞ R.symm (f (L x)) :=
    R.symm.toContinuousLinearEquiv.contDiff.contDiffAt
  exact hR.comp x (hf.comp x hL)

theorem contDiffAt_transform (h : (a, coordinates e q) ∈ b.source) :
    ContDiffAt ℝ ∞ (transform e d b a) q :=
  smooth_conjugate (coordinates e) (coordinates d) (f := b.flight a)
    (b.contDiffAt_flight (p := (a, coordinates e q)) h)

theorem fderiv_transform_apply (h : (a, coordinates e q) ∈ b.source) (v : Chart κ) :
    fderiv ℝ (transform e d b a) q v =
      (coordinates d).symm (fderiv ℝ (b.flight a) (coordinates e q) (coordinates e v)) := by
  have hf := ((b.contDiffAt_flight h).differentiableAt (by simp)).hasFDerivAt
  have h₁ := hf.comp q (coordinates e).toContinuousLinearEquiv.hasFDerivAt
  exact DFunLike.congr_fun
    (((coordinates d).symm.toContinuousLinearEquiv.hasFDerivAt.comp q h₁).fderiv) v


theorem fderiv_transform_block (c : Mark.Branch o o)
    (h : (a, coordinates e q) ∈ c.source) (U : Axis o → Pair →L[ℝ] Pair)
    (hu : ∀ v j, fderiv ℝ (c.flight a) (coordinates e q) v j = U j (v j))
    (v : Chart κ) (j : κ) :
    fderiv ℝ (transform e e c a) q v j = U (e j) (v j) := by
  rw [fderiv_transform_apply e e c a h, coordinates_symm_apply, hu]
  simp

theorem transform_fixed (c : Mark.Branch o o)
    (h : c.flight a (coordinates e q) = coordinates e q) :
    transform e e c a q = q := by
  rw [transform, h, LinearIsometryEquiv.symm_apply_apply]

theorem norm_fderiv_transform (h : (a, coordinates e q) ∈ b.source) :
    ‖fderiv ℝ (transform e d b a) q‖ = ‖fderiv ℝ (b.flight a) (coordinates e q)‖ := by
  apply le_antisymm
  · apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro v
    rw [fderiv_transform_apply e d b a h, LinearIsometryEquiv.norm_map]
    simpa only [LinearIsometryEquiv.norm_map] using
      (fderiv ℝ (b.flight a) (coordinates e q)).le_opNorm (coordinates e v)
  · apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro v
    simpa only [fderiv_transform_apply e d b a h, LinearIsometryEquiv.norm_map,
      LinearIsometryEquiv.apply_symm_apply] using
      (fderiv ℝ (transform e d b a) q).le_opNorm ((coordinates e).symm v)


section Indexing

variable {m N : ℕ} {w : ℕ → ℕ}

/-- The unique permutation preserving the internal position. -/
def numbering (I : κ) (i : Axis o)
    (h : Fintype.card κ = slotCount m) (h' : Fintype.card (Axis o) = slotCount m) :
    κ ≃ Axis o :=
  (slotEquiv I h).trans (slotEquiv i h').symm

@[simp] theorem numbering_internal (I : κ) (i : Axis o)
    (h : Fintype.card κ = slotCount m) (h' : Fintype.card (Axis o) = slotCount m) :
    numbering I i h h' I = i := by
  rw [numbering, Equiv.trans_apply, slotEquiv_internal, ← slotEquiv_internal i h']
  exact (slotEquiv i h').symm_apply_apply i

theorem slotEquiv_natural (I : κ) (h : Fintype.card κ = slotCount m)
    (h' : Fintype.card (Axis o) = slotCount m) (j : κ) :
    slotEquiv (e I) h' (e j) = slotEquiv I h j := by
  by_cases hj : j = I
  · subst j
    simp
  exact Fin.ext ((slotEquiv_external h' (e.injective.ne hj)).trans
    (slotEquiv_external h hj).symm)

theorem numbering_unique (I : κ) (h : Fintype.card κ = slotCount m)
    (h' : Fintype.card (Axis o) = slotCount m) :
    numbering I (e I) h h' = e := by
  ext j
  simp [numbering, ← slotEquiv_natural e I h h' j]


theorem profileSlot_natural (s : Node N w) (I : κ)
    (h : Fintype.card κ = slotCount (edge s))
    (h' : Fintype.card (Axis o) = slotCount (edge s)) (j : κ) :
    profileSlot s (e I) h' (e j) = profileSlot s I h j := by
  change activeSlot s (slotEquiv (e I) h' (e j)) = activeSlot s (slotEquiv I h j)
  rw [slotEquiv_natural e I h h']

theorem profileEquiv_natural (s : Node N w) (I : κ)
    (h : Fintype.card κ = slotCount (edge s))
    (h' : Fintype.card (Axis o) = slotCount (edge s)) (j : κ) :
    (profileEquiv s o (e I) h' (e j).val).val = profileSlot s I h j := by
  rw [profileEquiv_kept, profileSlot_natural e s I h h']

theorem coordinates_extract (s : Node N w) (I : κ)
    (h : Fintype.card κ = slotCount (edge s))
    (h' : Fintype.card (Axis o) = slotCount (edge s)) (y : Chart (Mode N)) :
    coordinates e (ActiveSlots.extract (profileSlot s I h) y) =
      ActiveSlots.extract (profileSlot s (e I) h') y := by
  funext j
  obtain ⟨j, rfl⟩ := e.surjective j
  simp [profileSlot_natural e s I h h']

end Indexing


theorem isInvertible_fderiv_transform (h : (a, coordinates e q) ∈ b.source)
    (ho : 0 < a.2 o) : (fderiv ℝ (transform e d b a) q).IsInvertible := by
  obtain ⟨u, hu⟩ := b.isInvertible_fderiv_flight h ho
  refine ⟨((coordinates e).toContinuousLinearEquiv.trans u).trans
    (coordinates d).symm.toContinuousLinearEquiv, ?_⟩
  apply ContinuousLinearMap.ext
  intro v
  rw [fderiv_transform_apply e d b a h]
  change (coordinates d).symm (u.toContinuousLinearMap (coordinates e v)) = _
  rw [hu]

end Kirchhoff.Cascade.Trial.ProfileFlight
