module

public import Kirchhoff.Cascade.NormalBlock
public import Kirchhoff.Dynamics.MarkEmbedding
public import Kirchhoff.Dynamics.MarkPersistence

@[expose] public section

/-!
# Shared marks and nondegeneracy in larger sections

A common change of time unit preserves the return germ. Adding finitely
many zero oscillators leaves the supported derivative unchanged and adds
one passive transfer for each new pair. The fixed point therefore remains
nondegenerate provided the added period transfers have trace different
from two. This gives an ambient continuation by the implicit function
theorem.
-/

noncomputable section

open Set Filter
open scoped Topology

namespace Kirchhoff.Cascade.Hill

/-- No multiplier one for a unimodular plane map of trace different from two. -/
theorem fixed_zero_of_trace_ne_two {A : Matrix (Fin 2) (Fin 2) ℝ}
    (hd : A.det = 1) (ht : A.trace ≠ 2) {v : Fin 2 → ℝ} (hv : A.mulVec v = v) :
    v = 0 := by
  have hd' : (A - 1).det = 2 - A.trace := by
    rw [Matrix.det_fin_two] at hd
    simp [Matrix.det_fin_two, Matrix.trace_fin_two]
    linarith
  have hu : IsUnit (A - 1).det := by
    rw [hd']
    exact isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr ht.symm)
  have hz : (A - 1).mulVec v = 0 := by
    rw [Matrix.sub_mulVec, hv, Matrix.one_mulVec, sub_self]
  have h := congrArg (fun w => ((A - 1)⁻¹).mulVec w) hz
  simpa only [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hu, Matrix.one_mulVec,
    Matrix.mulVec_zero] using h

theorem passive_fixed_zero {ι : Type*} [Fintype ι] {β ρ T : ℝ} {h : ι → ℝ}
    {z : Modal.State ι} (hT : 0 ≤ T) (ht : trace (profile β h z) T ρ ≠ 2)
    {v : ℝ × ℝ} (hv : Modal.passiveTransfer β h z ρ T v = v) :
    v = 0 := by
  have hc := (profile_continuous β h z).continuousOn (s := Icc 0 T)
  have hvec := transfer_as_matrix β h z ρ v hT
  rw [hv] at hvec
  have hz := fixed_zero_of_trace_ne_two (det_transfer hc hT ρ)
    (by rwa [trace_transfer hc hT]) hvec.symm
  exact Prod.ext (congrFun hz 0) (congrFun hz 1)

end Kirchhoff.Cascade.Hill

namespace Kirchhoff.Modal.Mark.Branch

open Cascade

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  {r k : ι} {p : Params r} {a : ℝ} {H : κ → ℝ}

section Dilation

variable (b c : Branch r k)

/-- Two local branches through one physical crossing agree as germs after
a time-unit change. Even the independent coordinates are unchanged. -/
theorem flight_dilate (hp : p ∈ b.source) (ha : a ≠ 0)
    (hc : ((p.1.1, a • p.1.2), p.2) ∈ c.source) (ht : b.time p / a ∈ c.window) :
    c.flight (p.1.1, a • p.1.2) =ᶠ[𝓝 p.2] b.flight p.1 := by
  have hs : extendParams (.refl ι) (a • p.1.2) p ∈ c.source := by
    simpa only [extendParams, includeCoords_refl, ContinuousLinearMap.id_apply] using! hc
  have h := b.flight_extendParams_eventually (.refl ι) c hp (fun _ => rfl) ha hs ht
  filter_upwards [h] with q hq
  simpa only [Function.comp_apply, includeCoords_refl, ContinuousLinearMap.id_apply] using! hq

theorem fderiv_flight_dilate (hp : p ∈ b.source) (ha : a ≠ 0)
    (hc : ((p.1.1, a • p.1.2), p.2) ∈ c.source) (ht : b.time p / a ∈ c.window) :
    fderiv ℝ (c.flight (p.1.1, a • p.1.2)) p.2 = fderiv ℝ (b.flight p.1) p.2 :=
  (b.flight_dilate c hp ha hc ht).fderiv_eq

end Dilation


variable (j : ι ↪ κ) (b : Branch r k) (c : Branch (j r) (j k))

/-- The external block, in the time unit of the supported branch. -/
theorem block_extendParams (hp : p ∈ b.source)
    (hh : ∀ i, H (j i) = a * p.1.2 i) (ha : a ≠ 0)
    (hc : extendParams j H p ∈ c.source) (ht : b.time p / a ∈ c.window) (l : κ) :
    c.block l (extendParams j H p) =
      passiveTransfer p.1.1.1 p.1.2 (start p) (H l / a) (b.time p) := by
  have h := b.passiveTransfer_extendParams j c hp hh ha hc ht (H l / a)
  rw [mul_div_cancel₀ _ ha] at h
  exact h

theorem fderiv_flight_external (hp : p ∈ b.source)
    (hh : ∀ i, H (j i) = a * p.1.2 i) (ha : a ≠ 0)
    (hc : extendParams j H p ∈ c.source) (ht : b.time p / a ∈ c.window)
    {l : κ} (hl : l ∉ range j) (v : Coords (j r)) :
    fderiv ℝ (c.flight (p.1.1,H)) (includeCoords j r p.2) v
      ⟨l, fun h => hl ⟨k, h.symm⟩⟩ =
    passiveTransfer p.1.1.1 p.1.2 (start p) (H l / a) (b.time p)
      (v ⟨l, fun h => hl ⟨r, h.symm⟩⟩) := by
  have hlr : l ≠ j r := fun h => hl ⟨r, h.symm⟩
  have hlk : l ≠ j k := fun h => hl ⟨k, h.symm⟩
  have hz : (extendParams j H p).2 ⟨l, hlr⟩ = 0 :=
    includeCoords_zero j r p.2 (l := ⟨l, hlr⟩) hl
  rw [← b.block_extendParams j c hp hh ha hc ht]
  exact c.fderiv_flight_pair hc hlr hlk hz v


section Returns

variable (u : Branch r r) (w : Branch (j r) (j r))

/-- Every unit eigenvector would have to vanish outside the shared
support, where the conjugacy already rules it out. -/
theorem ker_extendParams (hp : p ∈ u.source)
    (hh : ∀ i, H (j i) = a * p.1.2 i) (ha : a ≠ 0)
    (hc : extendParams j H p ∈ w.source) (ht : u.time p / a ∈ w.window)
    (hker : ∀ v, fderiv ℝ (u.flight p.1) p.2 v = v → v = 0)
    (hout : ∀ l ∉ range j, ∀ x,
      passiveTransfer p.1.1.1 p.1.2 (start p) (H l / a) (u.time p) x = x → x = 0) :
    ∀ v, fderiv ℝ (w.flight (p.1.1,H)) (includeCoords j r p.2) v = v → v = 0 := by
  intro v hv
  have hz (l : {l // l ≠ j r}) (hl : l.val ∉ range j) : v l = 0 := by
    have he := u.fderiv_flight_external j w hp hh ha hc ht hl v
    rw [hv] at he
    exact hout l.val hl (v l) he.symm
  have hrep := includeCoords_restrictCoords j r v hz
  have hi := DFunLike.congr_fun
    (u.restrict_fderiv_flight_extendParams j w hp hh ha hc ht) (restrictCoords j r v)
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hrep, hv] at hi
  have hzero := hker _ hi.symm
  rw [hzero, map_zero] at hrep
  exact hrep.symm


/-- It is enough to exclude the trace level two, computed along the
smaller system and expressed in the latter's time units. -/
theorem ker_extendParams_of_trace (hp : p ∈ u.source)
    (hh : ∀ i, H (j i) = a * p.1.2 i) (ha : a ≠ 0)
    (hc : extendParams j H p ∈ w.source) (ht : u.time p / a ∈ w.window)
    (hker : ∀ v, fderiv ℝ (u.flight p.1) p.2 v = v → v = 0)
    (hT : 0 ≤ u.time p)
    (hout : ∀ l ∉ range j,
      Hill.trace (Hill.profile p.1.1.1 p.1.2 (start p)) (u.time p) (H l / a) ≠ 2) :
    ∀ v, fderiv ℝ (w.flight (p.1.1,H)) (includeCoords j r p.2) v = v → v = 0 :=
  u.ker_extendParams j w hp hh ha hc ht hker
    (fun l hl _ h => Hill.passive_fixed_zero hT (hout l hl) h)

/-- A nondegenerate return in the smaller system extends smoothly in all
ambient parameters, including the new independent frequencies. -/
theorem exists_family_extendParams (hp : p ∈ u.source)
    (hh : ∀ i, H (j i) = a * p.1.2 i) (ha : a ≠ 0)
    (hc : extendParams j H p ∈ w.source) (ht : u.time p / a ∈ w.window)
    (hfix : u.map p = p.2)
    (hker : ∀ v, fderiv ℝ (u.flight p.1) p.2 v = v → v = 0)
    (hT : 0 ≤ u.time p)
    (hout : ∀ l ∉ range j,
      Hill.trace (Hill.profile p.1.1.1 p.1.2 (start p)) (u.time p) (H l / a) ≠ 2) :
    ∃ f : w.Family, (p.1.1,H) ∈ f.base ∧ includeCoords j r p.2 ∈ f.patch ∧
      f.point (p.1.1,H) = includeCoords j r p.2 := by
  have hmap : w.map (extendParams j H p) = (extendParams j H p).2 := by
    rw [u.map_extendParams j w hp hh ha hc ht, hfix]
    rfl
  exact w.exists_family hc hmap
    (u.ker_extendParams_of_trace j w hp hh ha hc ht hker hT hout)

end Returns


section Splitting

open scoped Classical

/-- The unmarked coordinate attached to a label outside the shared support. -/
def outer (r : ι) (l : {l // l ∉ range j}) : {l // l ≠ j r} :=
  ⟨l.val, fun he => l.property ⟨r, he.symm⟩⟩

omit [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] in
theorem outer_injective (r : ι) : Function.Injective (outer j r) := by
  intro x y h
  exact Subtype.ext (congrArg (fun z : {i // i ≠ j r} => z.val) h)

/-- Exact splitting into the shared coordinates and single new pairs. -/
theorem split_coords (r : ι) (v : Coords (j r)) :
    v = includeCoords j r (restrictCoords j r v) +
      ∑ l : {l // l ∉ range j}, Pi.single (outer j r l) (v (outer j r l)) := by
  funext i
  rw [Pi.add_apply, Finset.sum_apply]
  by_cases hi : i.val ∈ range j
  · obtain ⟨s, hs⟩ := hi
    have hn : s ≠ r := fun h => i.property (hs.symm.trans (congrArg j h))
    have he : i = unmarkedEmbedding j r ⟨s, hn⟩ := Subtype.ext hs.symm
    have hz (l : {l // l ∉ range j}) : i ≠ outer j r l :=
      fun e => l.property ⟨s, hs.trans (congrArg Subtype.val e)⟩
    rw [Finset.sum_eq_zero (fun l _ => Pi.single_eq_of_ne (hz l) _), add_zero,
      he, includeCoords_eval]
    rfl

  · let x : {l // l ∉ range j} := ⟨i.val, hi⟩
    have he : i = outer j r x := rfl
    rw [includeCoords_zero j r _ hi, zero_add, Finset.sum_eq_single x]
    · rw [he, Pi.single_eq_same]
    · intro l _ hl
      exact Pi.single_eq_of_ne
        (fun h => hl (outer_injective j r (h.symm.trans he))) _
    · simp

/-- The entire ambient derivative acts by the shared derivative and one
passive period transfer per new label. The ambient input is arbitrary. -/
theorem fderiv_flight_split (hp : p ∈ b.source)
    (hh : ∀ i, H (j i) = a * p.1.2 i) (ha : a ≠ 0)
    (hc : extendParams j H p ∈ c.source) (ht : b.time p / a ∈ c.window)
    (v : Coords (j r)) :
    fderiv ℝ (c.flight (p.1.1,H)) (includeCoords j r p.2) v =
      includeCoords j k (fderiv ℝ (b.flight p.1) p.2 (restrictCoords j r v)) +
        ∑ l : {l // l ∉ range j}, Pi.single (outer j k l)
          (passiveTransfer p.1.1.1 p.1.2 (start p) (H l.val / a) (b.time p)
            (v (outer j r l))) := by
  have hd := DFunLike.congr_fun (b.fderiv_flight_extendParams j c hp hh ha hc ht)
    (restrictCoords j r v)
  simp only [ContinuousLinearMap.comp_apply] at hd
  conv_lhs => rw [split_coords j r v, map_add, map_sum, hd]
  congr 1
  refine Finset.sum_congr rfl ?_
  intro l _
  have hz : (extendParams j H p).2 (outer j r l) = 0 :=
    includeCoords_zero j r p.2 (l := outer j r l) l.property
  rw [← b.block_extendParams j c hp hh ha hc ht]
  exact c.fderiv_flight_single hc (outer j r l).property (outer j k l).property hz _

end Splitting

end Kirchhoff.Modal.Mark.Branch
