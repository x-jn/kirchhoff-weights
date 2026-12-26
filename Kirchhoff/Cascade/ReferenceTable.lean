module

public import Kirchhoff.Cascade.ProfileFlight
public import Kirchhoff.Cascade.Residual
public import Kirchhoff.Cascade.TrialMargin
public import Kirchhoff.Cascade.Wiring

@[expose] public section

set_option linter.concreteInstances false

/-!
# Sampling the reference profiles in the finite trial problem

Two copies of each interior mark use the same marked value. The actual
tail samples remain distinct until the correction is made. Only the
common marks are used to seed the trial box at the duplicated ends.
-/

noncomputable section

namespace Kirchhoff.Cascade.Trial.Reference

open Gluing ActiveSlots ProfileFlight UniformInverse Filter
open scoped Topology

variable {N : ℕ} {w : ℕ → ℕ} {K : Type*} {S : K → Type*} [∀ k, Fintype (S k)]
    {kind : Wiring.Edge N → K} (I : ∀ k, S k)
    (hc : ∀ e, Fintype.card (S (kind e)) = slotCount e.val)
    (x : ∀ k, ℤ → Chart (S k)) (marked : ℕ → Pair)


/-- Read the ideal profile at the actual signed return number. -/
def sample (s : Node N w) : Chart (Mode N) :=
  pad (profileSlot s (I (kind s.1)) (hc s.1)) (x (kind s.1) (Wiring.time s).val)

/-- Specify all fields, including those chosen after the ideal orbit
has been constructed. -/
def data (w : ℕ → ℕ) (δ : ℕ → ℝ) (α : ℝ) (R : ℕ → ℝ) (C : ℝ)
    (ρ : ℕ → Label → ℝ) : Data N w Pair where
  ref := sample I hc x
  marked := marked
  δ := δ
  α := α
  R := R
  C := C
  ρ := ρ

variable {δ R : ℕ → ℝ} {α C : ℝ} {ρ : ℕ → Label → ℝ}

@[simp] theorem sample_apply (s : Node N w) (j : S (kind s.1)) :
    sample I hc x s (profileSlot s (I (kind s.1)) (hc s.1) j) =
      x (kind s.1) (Wiring.time s).val j := pad_apply _ _ _

@[simp] theorem extract_sample (s : Node N w) :
    extract (profileSlot s (I (kind s.1)) (hc s.1)) (sample I hc x s) =
      x (kind s.1) (Wiring.time s).val := extract_pad _ _


theorem dist {y : Table N w Pair}
    (hy : y ∈ (data I hc x marked w δ α R C ρ).box) (hα : 0 ≤ α)
    (hδ : ∀ j, 0 ≤ δ j) (s : Node N w) :
    ‖extract (profileSlot s (I (kind s.1)) (hc s.1)) (y s) -
      x (kind s.1) (Wiring.time s).val‖ ≤ δ (gen s) := by
  apply (pi_norm_le_iff_of_nonneg (hδ _)).mpr
  intro j
  let i := I (kind s.1)
  have h := Residual.active_box_bound hy hα hδ
    (profileSlot_active (s := s) i (hc s.1) j)
    (profileSlot_ne_omitted (s := s) i (hc s.1) j)
  change ‖y s _ - sample I hc x s (profileSlot s i _ j)‖ ≤ _ at h
  rw [sample_apply] at h
  exact h

theorem sample_off (s : Node N w) (i : Mode N)
    (hi : i.val ∉ activeAt (edge s) ∨ i.val = omitted s) :
    sample I hc x s i = 0 := by
  apply pad_off
  rintro ⟨j, rfl⟩
  exact hi.elim (fun hf => hf (profileSlot_active _ _ _)) (profileSlot_ne_omitted _ _ _)


section Endpoints

variable (l u : ∀ k, Chart (S k))

/-- Equality is required only for the marked internal values. The
references near a middle need not coincide. -/
def Joined (kind : Wiring.Edge N → K) : Prop :=
  ∀ e f, f.val = e.val + 1 → u (kind e) (I _) = l (kind f) (I _)

/-- The common marked value at all marks, including the final one. -/
def shared (kind : Wiring.Edge N → K) (m : ℕ) : Pair :=
  if h : m < 4*N then l (kind ⟨m,h⟩) (I _)
  else if h' : m-1 < 4*N then u (kind ⟨m-1,h'⟩) (I _) else 0

omit [∀ k, Fintype (S k)] in
theorem shared_left (e : Wiring.Edge N) :
    shared I l u kind e.val = l (kind e) (I _) := by
  rw [shared, dite_eq_left e.isLt]

omit [∀ k, Fintype (S k)] in
theorem shared_right (hj : Joined I l u kind) (e : Wiring.Edge N) :
    shared I l u kind (e.val + 1) = u (kind e) (I _) := by
  rw [shared]
  split
  · exact (hj e _ rfl).symm
  · rw [dite_eq_left (by simp)]
    rfl

/-- The limiting marked state has support only on the internal pair. -/
def Supported (q : ∀ k, Chart (S k)) : Prop :=
  ∀ k j, j ≠ I k → q k j = 0


variable {μ B : ℝ}

/-- A geometric bound in the source ordering, with zero distance at
both cuts and a common exponent on the entire finite family. -/
def Converges (μ B : ℝ) : Prop :=
  ∀ k n, ‖x k n - (if n ≤ 0 then l k else u k)‖ ≤
    B * Real.exp (-μ * Profile.distance n)

variable {I l u x}

theorem estimate (hj : Joined I l u kind)
    (hl : Supported I l) (hu : Supported I u)
    (hx : Converges x l u μ B) (s : Node N w) (j : S (kind s.1)) :
    ‖(if (profileSlot s (I (kind s.1)) (hc s.1) j).val = internal s
        then shared I l u kind (chart s) else 0) -
      x (kind s.1) (Wiring.time s).val j‖ ≤ B * Real.exp (-μ * depth s) := by
  have hv := (norm_le_pi_norm _ j).trans (hx (kind s.1) (Wiring.time s).val)
  rw [Wiring.depth_time, Pi.sub_apply, norm_sub_rev] at hv
  classical
  have hi := profileSlot_internal_iff (s := s) (I (kind s.1)) (hc s.1) j
  simp only [hi, Wiring.chart_time]
  by_cases hn : (Wiring.time s).val ≤ 0
  · rw [ite_eq_left hn] at hv ⊢
    rw [show edge s = s.1.val from rfl, shared_left]
    by_cases he : j = I (kind s.1)
    · subst j
      simpa using hv
    · rw [ite_eq_right he, ← hl _ _ he]
      exact hv
  · rw [ite_eq_right hn] at hv ⊢
    rw [show edge s = s.1.val from rfl, shared_right _ _ _ hj]
    by_cases he : j = I (kind s.1)
    · subst j
      simpa using hv
    · rw [ite_eq_right he, ← hu _ _ he]
      exact hv


theorem estimate_mode (hj : Joined I l u kind)
    (hl : Supported I l) (hu : Supported I u) (hx : Converges x l u μ B)
    (s : Node N w) (i : Mode N) (hi : i.val ∈ activeAt (edge s)) (ho : i.val ≠ omitted s) :
    ‖(if i.val = internal s then shared I l u kind (chart s) else 0) - sample I hc x s i‖ ≤
      B * Real.exp (-μ * depth s) := by
  have hc' := profileSlot_covers (s := s) (I (kind s.1)) (hc s.1)
  obtain ⟨j, rfl⟩ := (hc' i).mpr
    ⟨(mem_activeModes s i).mpr hi, fun h => ho (congrArg Subtype.val h)⟩
  rw [sample_apply]
  exact estimate hc hj hl hu hx s j

theorem decay (hj : Joined I l u kind)
    (hl : Supported I l) (hu : Supported I u) (hx : Converges x l u μ B) :
    Residual.ReferenceDecay (data I hc x (shared I l u kind) w δ α R C ρ) μ B := by
  intro s hs i hi ho
  have hv := estimate_mode hc hj hl hu hx s i hi ho
  rw [depth_endpoint hs] at hv
  exact hv


theorem external_bound (hl : Supported I l) (hu : Supported I u)
    (hx : Converges x l u μ B) (s : Node N w) (j : S (kind s.1))
    (hj : j ≠ I (kind s.1)) :
    ‖x (kind s.1) (Wiring.time s).val j‖ ≤ B * Real.exp (-μ * depth s) := by
  have hv := (norm_le_pi_norm _ j).trans (hx (kind s.1) (Wiring.time s).val)
  rw [Wiring.depth_time, Pi.sub_apply] at hv
  split at hv
  · simpa only [hl _ _ hj, sub_zero] using hv
  · simpa only [hu _ _ hj, sub_zero] using hv

theorem endpoints [Kirchhoff.Cascade.Growth] {J : ℕ} {κ : ℝ} (hκ : 0 ≤ κ) (hB : 0 ≤ B)
    (hα : 0 ≤ α) (hμα : α ≤ μ) (hJ : 2 * κ ≤ (μ - α) * J)
    (hsmall : B * Cascade.δ κ J 0 ≤ 1) (hw : ∀ m, H J (m / 4) ≤ (w m : ℝ))
    (hj : Joined I l u kind) (hl : Supported I l) (hu : Supported I u)
    (hx : Converges x l u μ B) :
    (data I hc x (shared I l u kind) w (Cascade.δ κ J) α R C ρ).EndpointBounds :=
  Residual.endpoint_bounds hκ hB hα hμα hJ hsmall rfl hw (decay hc hj hl hu hx)

end Endpoints


section Margin

open Kirchhoff.Modal

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
    (s : Node N w) (o : ι) (e : S (kind s.1) ≃ Axis o)

theorem ambient_sample (h : Fintype.card (Axis o) = slotCount (edge s)) :
    (fun j => sample I hc x s (profileEquiv s o (e (I _)) h j).val) =
      Mark.pad o (coordinates e (x (kind s.1) (Wiring.time s).val)) := by
  funext j
  by_cases hj : j = o
  · subst j
    rw [profileEquiv_omitted, activeMark_val, sample_off I hc x s _ (Or.inr rfl)]
    simp [Mark.pad]
  obtain ⟨a, ha⟩ := e.surjective ⟨j,hj⟩
  have he : (e a).val = j := congrArg Subtype.val ha
  rw [← he, profileEquiv_natural e s (I _) (hc s.1) h a, sample_apply, Mark.pad_apply,
    coordinates_apply, e.symm_apply_apply]


theorem margin_eq (β E : ℝ) :
    Mark.margin β E 0 0 (activeMark s) (fun i => sample I hc x s i.val) =
      Mark.rad β E o (coordinates e (x (kind s.1) (Wiring.time s).val)) := by
  have h : Fintype.card (Axis o) = slotCount (edge s) :=
    (Fintype.card_congr e).symm.trans (hc s.1)
  rw [← profileEquiv_omitted s o (e (I _)) h, margin_equiv, ambient_sample I hc x s o e h]
  rfl

end Margin

end Kirchhoff.Cascade.Trial.Reference
