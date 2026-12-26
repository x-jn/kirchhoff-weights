module

public import Kirchhoff.Cascade.ReturnStops
public import Kirchhoff.Cascade.TrialTaylor
public import Kirchhoff.Cascade.ProfileFlight

@[expose] public section

/-!
# Weighted matching data in physical profile coordinates

For a section branch on a fixed profile, the following estimates apply
to the actual finite-system trajectory. The input and output enumerations
are independent on central flights. A return has the same enumeration on
both sides and its external row is homogeneous.
-/

noncomputable section

namespace Kirchhoff.Cascade.ReturnResidual

open Set Filter Modal Modal.Mark Trial Trial.ProfileFlight TrialArc
open Gluing (slot)
open ActiveSlots (extract)
open Residual (residual secondNorm)
open scoped Topology

variable {ι S : Type*} [Fintype ι] [DecidableEq ι] [Fintype S]
  {o k : ι} {l : S ≃ Axis o} {d : S ≃ Axis k}
  {a : Parameters ι} {p q Y : Gluing.Chart S}
  {N : ℕ} {w : ℕ → ℕ} {s t : Node N w}
  {x : Table N w Pair} {ω : Mode N → ℝ} {σ : ℕ → ℝ}
  {e : ι ≃ ↥(activeModes s)} {D H m ν r ε τ : ℝ}

/-- Ideal matrix in the input enumeration of a fixed profile. -/
def profileMatrix (l : S ≃ Axis o) (b : Branch o k) (a : Parameters ι)
    (i : S) (p : Gluing.Chart S) : Transfer :=
  idealMatrix b a (l i) (coordinates l p)

open scoped ContDiff in
theorem contDiffAt_profileMatrix {b : Branch o k}
    (hs : (a, coordinates l p) ∈ b.source) (i : S) :
    ContDiffAt ℝ ∞ (profileMatrix l b a i) p :=
  (contDiffAt_idealMatrix hs (l i)).comp p
    (coordinates l).toContinuousLinearEquiv.contDiff.contDiffAt

theorem profile_homogeneous (l : S ≃ Axis o) (b : Branch o o)
    (a : Parameters ι) (i : S) (q : Gluing.Chart S) :
    transform l l b a q i = profileMatrix l b a i q (q i) := by
  rw [transform_apply, flight_matrix, coordinates_apply, Equiv.symm_apply_apply]
  rfl

/-- A physical trial has exactly the chart input used by the profile map. -/
theorem realizes_coordinates {u : Data N w Pair} (hx : x ∈ u.box)
    (l : S ≃ Axis o) (I : S) (hs : Fintype.card S = slotCount (edge s))
    (ha : Fintype.card (Axis o) = slotCount (edge s)) :
    Realizes (profileEquiv s o (l I) ha) x
      (coordinates l (extract (profileSlot s I hs) (x s))) := by
  rw [coordinates_extract l s I hs ha]
  exact realizes_profile hx o (l I) ha

/-- Direct error estimate at the stopped time, with the output permutation
appropriate to the receiving chart. -/
theorem Stopped.profile_error {b : Branch o k}
    (h : Stopped b a (coordinates l q) e ω σ x D H m ν r ε τ)
    (hY : ∀ i, Y i = slot (localArc a.1.1 a.1.2 ω σ x s τ) (e (d i).val).val) :
    ‖Y - transform l d b a q‖ ≤ hitCost a.1.1 a.1.2 H D m ν b.speed * ε := by
  apply (pi_norm_le_iff_of_nonneg ((norm_nonneg _).trans h.active)).mpr
  intro i
  rw [Pi.sub_apply, hY, transform_apply]
  exact h.active_pair (d i)

/-- The trial transfer at a retained mode has a quadratic comparison
when the freeze error is chosen at the squared trial radius. -/
theorem Stopped.profile_matrix_error {b : Branch o k}
    (h : Stopped b a (coordinates l q) e ω σ x D H m ν r ε τ) (i : S) :
    ‖trialMatrix a.1.1 a.1.2 ω σ x s (e (l i).val).val τ - profileMatrix l b a i q‖ ≤
      matrixCost a.1.1 a.1.2 H D m ν b.speed (H + 1) * ε :=
  h.active_matrix (l i)

/-- Exact matrix action along the finite-system trial, using precisely
the same physical index on both sides of the return. -/
theorem Stopped.profile_output {b : Branch o o}
    (h : Stopped b a (coordinates l q) e ω σ x D H m ν r ε τ)
    (hY : ∀ i, Y i = slot (localArc a.1.1 a.1.2 ω σ x s τ) (e (l i).val).val) (i : S) :
    Y i = trialMatrix a.1.1 a.1.2 ω σ x s (e (l i).val).val τ (q i) := by
  have hit := trialMatrix_apply a.1.1 a.1.2 ω σ x s (h.real.ne (l i)) τ
  rw [h.real.kept (l i), coordinates_apply, Equiv.symm_apply_apply] at hit
  exact (hY i).trans hit.symm

/-- A mode that remains in the same physical slot is propagated by its
homogeneous matrix even if another index is omitted at the far end. -/
theorem retained_homogeneous {b : Branch o k} (a : Parameters ι) (i : S)
    (hi : (d i).val = (l i).val) (q : Gluing.Chart S) :
    transform l d b a q i = profileMatrix l b a i q (q i) := by
  have h₀ : ((start (a,coordinates l q)).1 (l i).val,
      (start (a,coordinates l q)).2 (l i).val) = q i := by
    change read o (lift a.1.1 a.1.2 o (coordinates l q)) (l i) = _
    rw [read_lift, coordinates_apply, Equiv.symm_apply_apply]
  rw [transform_apply, profileMatrix, idealMatrix, ← h₀, passiveTransfer_flow]
  unfold Branch.flight Branch.map Mark.read
  rw [hi]
  rfl

theorem Stopped.retained_output {b : Branch o k}
    (h : Stopped b a (coordinates l q) e ω σ x D H m ν r ε τ)
    (hY : ∀ i, Y i = slot (localArc a.1.1 a.1.2 ω σ x s τ) (e (d i).val).val)
    (i : S) (hi : (d i).val = (l i).val) :
    Y i = trialMatrix a.1.1 a.1.2 ω σ x s (e (l i).val).val τ (q i) := by
  have hit := trialMatrix_apply a.1.1 a.1.2 ω σ x s (h.real.ne (l i)) τ
  rw [h.real.kept (l i), coordinates_apply, Equiv.symm_apply_apply] at hit
  rw [hY, hi, hit]

variable {b : Branch o k} {C M : ℝ}

/-- The derivative bounds involve only the fixed ideal section maps.
The motion of the trial outside the active set does not enter. -/
structure ProfileBounds (l : S ≃ Axis o) (d : S ≃ Axis k) (b : Branch o k)
    (a : Parameters ι) (C : ℝ) (z : Gluing.Chart S) : Prop where
  source : (a, coordinates l z) ∈ b.source
  second : secondNorm (transform l d b a) z ≤ C
  firstMatrix : ∀ i, ‖fderiv ℝ (profileMatrix l b a i) z‖ ≤ C
  secondMatrix : ∀ i, secondNorm (profileMatrix l b a i) z ≤ C

theorem ProfileBounds.mono (h : ProfileBounds l d b a C p) (hm : C ≤ M) :
    ProfileBounds l d b a M p :=
  ⟨h.source, h.second.trans hm, fun i => (h.firstMatrix i).trans hm,
    fun i => (h.secondMatrix i).trans hm⟩

/-- Compactness gives a common constant for the section map and all
the homogeneous matrix factors. -/
theorem profile_bounds (l : S ≃ Axis o) (d : S ≃ Axis k) (b : Branch o k)
    (a : Parameters ι) {K : Set (Gluing.Chart S)} (hK : IsCompact K)
    (hs : ∀ z ∈ K, (a, coordinates l z) ∈ b.source) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ K, ProfileBounds l d b a C z := by
  obtain ⟨B,hB,hB'⟩ := Residual.compact_bounds (F := transform l d b a) hK
    (fun z hz => (contDiffAt_transform l d b a (hs z hz)).of_le (by simp))
  choose W hW hW' using fun i : S =>
    Residual.compact_bounds (F := profileMatrix l b a i) hK
      (fun z hz => (contDiffAt_profileMatrix (hs z hz) i).of_le (by simp))
  have hsum : 0 ≤ ∑ i, W i := Finset.sum_nonneg fun i _ => hW i
  have hle (i : S) : W i ≤ B + ∑ j, W j :=
    (Finset.single_le_sum (f := W) (fun j _ => hW j) (Finset.mem_univ i)).trans
      (le_add_of_nonneg_left hB)
  refine ⟨B + ∑ i, W i, add_nonneg hB hsum, fun z hz => ?_⟩
  exact ⟨hs z hz, (hB' z hz).2.trans (le_add_of_nonneg_right hsum),
    fun i => (hW' i z hz).1.trans (hle i), fun i => (hW' i z hz).2.trans (hle i)⟩

/-- A single constant majorizing the active and matrix perturbations. -/
def errorCost (β E H D m ν v : ℝ) : ℝ :=
  max 0 (max (hitCost β E H D m ν v) (matrixCost β E H D m ν v (H + 1)))

theorem Stopped.profile_comparison {stay : Prop} (I : S)
    (h : Stopped b a (coordinates l q) e ω σ x D H m ν r (ε ^ 2) τ)
    (hY : ∀ i, Y i = slot (localArc a.1.1 a.1.2 ω σ x s τ) (e (d i).val).val)
    (hs : stay → ∀ i, i ≠ I → (d i).val = (l i).val)
    (hC : ∀ z ∈ segment ℝ p q, ProfileBounds l d b a C z)
    (hM : errorCost a.1.1 a.1.2 H D m ν b.speed ≤ M) :
    Active.Comparison C M ε I stay (transform l d b a) p q Y := by
  refine ⟨fun z hz => (contDiffAt_transform l d b a (hC z hz).source).of_le (by simp),
    fun z hz => (hC z hz).second, ?_, ?_⟩
  · refine (h.profile_error hY).trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg ε))
    exact (le_max_of_le_right (le_max_left ..)).trans hM
  · intro hstay i hi
    refine ⟨profileMatrix l b a i, trialMatrix a.1.1 a.1.2 ω σ x s (e (l i).val).val τ,
      fun z hz => (contDiffAt_profileMatrix (hC z hz).source i).of_le (by simp),
      fun z hz => (hC z hz).firstMatrix i, fun z hz => (hC z hz).secondMatrix i,
      Eventually.of_forall (retained_homogeneous a i (hs hstay i hi)),
      h.retained_output hY i (hs hstay i hi), ?_⟩
    refine (h.profile_matrix_error i).trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg ε))
    exact (le_max_of_le_right (le_max_right ..)).trans hM

/-- Closed segments to nearby trials remain in the source of the same
branch, with uniform derivative, margin and time-window bounds. -/
theorem profile_neighborhood (l : S ≃ Axis o) (d : S ≃ Axis k) (b : Branch o k)
    (a : Parameters ι) {K : Set (Gluing.Chart S)} (hK : IsCompact K)
    (hs : ∀ z ∈ K, (a, coordinates l z) ∈ b.source)
    (ht : ∀ z ∈ K, b.time (a, coordinates l z) ∈ Ioo 0 D) :
    ∃ R m r C : ℝ, 0 < R ∧ 0 < m ∧ 0 < r ∧ 0 ≤ C ∧
      ∀ p ∈ K, ∀ q, ‖q - p‖ ≤ R →
        ∀ z ∈ segment ℝ p q,
          Safe b (a, coordinates l z) D m r ∧ ProfileBounds l d b a C z := by
  obtain ⟨K',R,m,r,hK',hR,hm,hr,hseg,hsafe⟩ :=
    safe_neighborhood b a (coordinates l).continuous hK hs ht
  obtain ⟨C,hC,hb⟩ := profile_bounds l d b a hK' fun z hz => (hsafe z hz).source
  refine ⟨R,m,r,C,hR,hm,hr,hC,fun p hp q hq z hz => ?_⟩
  have h := hseg p hp q hq hz
  exact ⟨hsafe z h, hb z h⟩

/-- On a stay the two enumerations of each physical slot coincide.
This is the only place where the prohibition on permuting a retained
slot on a return is needed. -/
theorem Stopped.comparison_of_slots
    (h : Stopped b a (coordinates l q) e ω σ x D H m ν r (ε ^ 2) τ)
    (hst : Step s t) (I : S)
    (hs : Fintype.card S = slotCount (edge s))
    (ht : Fintype.card S = slotCount (edge t))
    (hsrc : ∀ i, (e (l i).val).val = profileSlot s I hs i)
    (hdst : ∀ i, (e (d i).val).val = profileSlot t I ht i)
    (hC : ∀ z ∈ segment ℝ p q, ProfileBounds l d b a C z)
    (hM : errorCost a.1.1 a.1.2 H D m ν b.speed ≤ M) :
    Active.Comparison C M ε I (chart s = chart t) (transform l d b a) p q
      (extract (profileSlot t I ht) (slot (localArc a.1.1 a.1.2 ω σ x s τ))) := by
  refine h.profile_comparison I ?_ ?_ hC hM
  · intro i
    rw [hdst, ActiveSlots.extract_apply]
  · intro hc i _
    apply e.injective
    apply Subtype.ext
    rw [hsrc, hdst, hst.profileSlot_eq hc I hs ht]

/-- Uniform version of the comparison, simultaneously for every finite
system. The compact set, the branch and the scale bounds are fixed before
the truncation and the physical trial are chosen. -/
theorem uniform_profile_comparison (l : S ≃ Axis o) (d : S ≃ Axis k) (b : Branch o k)
    (a : Parameters ι) (H ν : ℝ) {K : Set (Gluing.Chart S)} (hK : IsCompact K)
    (hs : ∀ z ∈ K, (a, coordinates l z) ∈ b.source)
    (ht : ∀ z ∈ K, b.time (a, coordinates l z) ∈ Ioo 0 D) :
    ∃ R m r C M : ℝ, 0 < R ∧ 0 < m ∧ 0 < r ∧ 0 ≤ C ∧ 0 ≤ M ∧
      ∀ p ∈ K, ∀ q, ‖q - p‖ ≤ R →
        Safe b (a, coordinates l q) D m r ∧
        ∀ {N : ℕ} {w : ℕ → ℕ} {s t : Node N w} {e : ι ≃ ↥(activeModes s)}
          {ω : Mode N → ℝ} {σ : ℕ → ℝ} {x : Table N w Pair} {ε τ : ℝ},
          Stopped b a (coordinates l q) e ω σ x D H m ν r (ε ^ 2) τ →
          Step s t → ∀ (I : S) (hs : Fintype.card S = slotCount (edge s))
            (ht : Fintype.card S = slotCount (edge t)),
          (∀ i, (e (l i).val).val = profileSlot s I hs i) →
          (∀ i, (e (d i).val).val = profileSlot t I ht i) →
          Active.Comparison C M ε I (chart s = chart t) (transform l d b a) p q
            (extract (profileSlot t I ht) (slot (localArc a.1.1 a.1.2 ω σ x s τ))) := by
  obtain ⟨R,m,r,C,hR,hm,hr,hC,h⟩ := profile_neighborhood l d b a hK hs ht
  refine ⟨R,m,r,C,errorCost a.1.1 a.1.2 H D m ν b.speed,hR,hm,hr,hC,le_max_left ..,?_⟩
  intro p hp q hq
  have h' := h p hp q hq
  refine ⟨(h' q (right_mem_segment ..)).1, ?_⟩
  intro N w s t e ω σ x ε τ stop hst I hs ht hsrc hdst
  exact stop.comparison_of_slots hst I hs ht hsrc hdst (fun z hz => (h' z hz).2) le_rfl


end Kirchhoff.Cascade.ReturnResidual
