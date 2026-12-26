module

public import Kirchhoff.Cascade.TrialBand
public import Kirchhoff.Cascade.TrialSlots
public import Kirchhoff.Cascade.Wiring

@[expose] public section

set_option linter.concreteInstances false

/-!
# From the finite correction to the physical active table

The rows of the finite system use profile slots and a signed index. A
trial uses physical mode labels and the chronological pair of indices.
The following maps identify the rows without filling the passive entries.
In particular the internal coordinate is reindexed separately before and
after a central flight.
-/

noncomputable section

namespace Kirchhoff.Cascade.Trial.Active

open ActiveSlots Gluing
open scoped Classical

variable {N J : ℕ} {w : ℕ → ℕ} {κ : ℝ} {K : Type*}
  {kind : Wiring.Edge N → K} {S : K → Type*} [∀ k, Fintype (S k)]
  (I : ∀ k, S k) (hc : ∀ e, Fintype.card (S (kind e)) = slotCount e.val)

/-- Physical mode associated to a profile coordinate. -/
def modeAt (s : Node N w) : S (kind s.1) ↪ Mode N :=
  profileSlot s (I (kind s.1)) (hc s.1)

theorem modeAt_active (s : Node N w) (j : S (kind s.1)) :
    (modeAt I hc s j).val ∈ activeAt (edge s) :=
  profileSlot_active _ _ _

@[simp] theorem modeAt_internal (s : Node N w) :
    (modeAt I hc s (I (kind s.1))).val = internal s :=
  profileSlot_internal _ _

theorem modeAt_internal_iff (s : Node N w) (j : S (kind s.1)) :
    (modeAt I hc s j).val = internal s ↔ j = I (kind s.1) :=
  profileSlot_internal_iff _ _ _

theorem modeAt_covers {s : Node N w} {i : Mode N}
    (hi : i.val ∈ activeAt (edge s)) (hne : i.val ≠ omitted s) :
    i ∈ Set.range (modeAt I hc s) := by
  apply (profileSlot_covers _ _ i).mpr
  exact ⟨(mem_activeModes _ _).mpr hi, fun h => hne (congrArg Subtype.val h)⟩

variable (D : Data N w Pair)

/-- The reference orbit in the retained coordinates. -/
def reference (s : Node N w) : Chart (S (kind s.1)) :=
  extract (modeAt I hc s) (D.ref s)

/-- The physical coordinates supplied by the active solve. -/
def corrected (u : Wiring.Table w kind S) : Table N w Pair :=
  fun s => pad (modeAt I hc s) (reference I hc D s + Wiring.sample u s)

@[simp] theorem corrected_extract (u : Wiring.Table w kind S) (s : Node N w) :
    extract (modeAt I hc s) (corrected I hc D u s) = reference I hc D s + Wiring.sample u s :=
  extract_pad _ _

@[simp] theorem corrected_apply (u : Wiring.Table w kind S) (s : Node N w) (j : S (kind s.1)) :
    corrected I hc D u s (modeAt I hc s j) =
      D.ref s (modeAt I hc s j) + Wiring.sample u s j :=
  pad_apply _ _ _

theorem corrected_zero (u : Wiring.Table w kind S) (s : Node N w) (i : Mode N)
    (hi : i.val = omitted s) : corrected I hc D u s i = 0 := by
  apply pad_off
  rintro ⟨j,rfl⟩
  exact profileSlot_ne_omitted _ _ _ hi

theorem corrected_continuous : Continuous (corrected I hc D) := by
  apply continuous_pi
  intro s
  apply (pad (modeAt I hc s)).continuous.comp
  exact continuous_const.add ((continuous_apply (Wiring.time s)).comp (continuous_apply s.1))


/-- Incoming and outgoing marks in the coordinates of the finite system. -/
abbrev left (w : ℕ → ℕ) (e : Wiring.Edge N) : Node N w :=
  Wiring.node w e (UniformInverse.first _ _)

abbrev right (w : ℕ → ℕ) (e : Wiring.Edge N) : Node N w :=
  Wiring.node w e (UniformInverse.last _ _)

theorem left_endpoint (w : ℕ → ℕ) (e : Wiring.Edge N) :
    Endpoint (left w e) := Or.inl (Wiring.index_first e)

theorem right_endpoint (w : ℕ → ℕ) (e : Wiring.Edge N) :
    Endpoint (right w e) := Or.inr (Wiring.index_last e)

theorem side_cases {s : Node N w} (h : Endpoint s) :
    s = left w s.1 ∨ s = right w s.1 := by
  suffices h' : Wiring.time s = UniformInverse.first _ _ ∨
      Wiring.time s = UniformInverse.last _ _ by
    rcases h' with h' | h'
    · left
      exact (Wiring.node_time s).symm.trans (congrArg (Wiring.node w s.1) h')
    · right
      exact (Wiring.node_time s).symm.trans (congrArg (Wiring.node w s.1) h')
  rcases h with h | h
  · left
    apply Subtype.ext
    rw [Wiring.index_time, h]
    simp [UniformInverse.first, edge]
  · right
    apply Subtype.ext
    rw [Wiring.index_time, h, length]
    change _ = (w (edge s+1):ℤ)+1
    omega

theorem side_join {e f : Wiring.Edge N} (hef : f.val = e.val+1) :
    Join (right w e) (left w f) :=
  ⟨hef, Wiring.index_last e, Wiring.index_first f⟩


theorem scale_eq (hδ : D.δ = δ κ J) (s : Node N w) (j : S (kind s.1)) :
    D.scale s (modeAt I hc s j) = Wiring.unitScale κ J s.1 *
      UniformInverse.Profile.weight D.α (Wiring.external I (kind s.1)) (Wiring.time s).val j := by
  rw [Data.scale, hδ, UniformInverse.Profile.weight, Wiring.depth_time]
  by_cases hj : j = I (kind s.1)
  · subst j
    simp [UniformInverse.Profile.exponent, Wiring.unitScale, gen, edge]
  · rw [ite_eq_right (mt (modeAt_internal_iff I hc s j).mp hj),
      UniformInverse.Profile.exponent, Wiring.external_other _ hj, ite_eq_left rfl]
    rfl

def Small (κ : ℝ) (J : ℕ) (u : Wiring.Table w kind S) : Prop :=
  ∀ s : Node N w, ∀ j : S (kind s.1),
    ‖Wiring.sample u s j‖ ≤ Wiring.unitScale κ J s.1 *
      UniformInverse.Profile.weight D.α (Wiring.external I (kind s.1)) (Wiring.time s).val j

variable {I D} {u : Wiring.Table w kind S}

theorem Small.error (h : Small I D κ J u)
    (hδ : D.δ = δ κ J) (s : Node N w) (i : Mode N)
    (hi : i.val ∈ activeAt (edge s)) (hne : i.val ≠ omitted s) :
    ‖corrected I hc D u s i - D.ref s i‖ ≤ D.scale s i := by
  obtain ⟨j, rfl⟩ := modeAt_covers I hc hi hne
  rw [corrected_apply, add_sub_cancel_left, scale_eq I hc D hδ]
  exact h s j


/-- The unscaled jump of the reference at a duplicated middle, in
physical coordinates and oriented from the left edge to the right edge. -/
def core (s : Node N w) : Mode N :=
  mode (internal s) (active_retained (internal_active s) (edge_lt s))

theorem core_eq (s : Node N w) : core s = modeAt I hc s (I (kind s.1)) :=
  Subtype.ext (modeAt_internal I hc s).symm

theorem core_join {s t : Node N w} (h : Join s t) : core s = core t := by
  apply Subtype.ext
  change internal s = internal t
  rw [internal, internal, h.chart_eq]

def gap (D : Data N w Pair) (e : Wiring.Edge N) : Pair :=
  D.ref (left w (Wiring.following e)) (core (right w e)) - D.ref (right w e) (core (right w e))

theorem gap_eq {s t : Node N w} (h : Join s t) :
    gap D s.1 = D.ref t (core s) - D.ref s (core s) := by
  have h₁ := (Wiring.adjacent (e := s.1) (f := t.1) h.1).1
  have h₂ : right w s.1 = s := by
    rw [right, ← (Wiring.join_time h).1, Wiring.node_time]
  have h₃ : left w t.1 = t := by
    rw [left, ← (Wiring.join_time h).2, Wiring.node_time]
  rw [gap, h₁, h₂, h₃]


theorem gap_bound [Kirchhoff.Cascade.Growth] {μ L : ℝ}
    (hκ : 0 ≤ κ) (hμ : 0 ≤ μ) (hL : 0 ≤ L) (hJ : 2 * κ ≤ μ * J)
    (hδ : D.δ = δ κ J) (hw : ∀ m, H J (m / 4) ≤ (w m : ℝ))
    (href : Residual.ReferenceDecay D μ L)
    (e f : Wiring.Edge N) (hef : f.val = e.val + 1) :
    ‖gap D e‖ / min (Wiring.unitScale κ J e) (Wiring.unitScale κ J f) ≤
      2 * L * δ κ J 0 := by
  have hj := side_join (w := w) hef
  have hi : (core (right w e)).val = internal (right w e) := rfl
  have ht : (core (right w e)).val = internal (left w f) := congrArg Subtype.val (core_join hj)
  have hb := Residual.trial_join hκ hμ hL hJ hδ hw href hj hi
  rw [Data.scale, Data.scale, ite_eq_left hi, ite_eq_left ht, hδ, norm_sub_rev] at hb
  change ‖gap D (right w e).1‖ / _ ≤ _
  rw [gap_eq hj]
  exact hb

def Joined (I : ∀ k, S k) (D : Data N w Pair) (u : Wiring.Table w kind S) : Prop :=
  ∀ e f : Wiring.Edge N, f.val = e.val + 1 →
    u e (UniformInverse.last _ _) (I (kind e)) -
      u f (UniformInverse.first _ _) (I (kind f)) = gap D e


theorem corrected_core (s : Node N w) :
    corrected I hc D u s (core s) =
      D.ref s (core s) + Wiring.sample u s (I (kind s.1)) := by
  rw [core_eq (I := I) hc, corrected_apply]

theorem Joined.eq (h : Joined I D u) (s t : Node N w) (hj : Join s t)
    (i : Mode N) (hi : i.val = internal s) :
    corrected I hc D u s i = corrected I hc D u t i := by
  have hs : i = core s := Subtype.ext hi
  have ht : i = core t := hs.trans (core_join hj)
  have h₁ := h s.1 t.1 hj.1
  rw [gap_eq hj, ← hs] at h₁
  have ha := corrected_core (I := I) (D := D) (u := u) hc s
  have hb := corrected_core (I := I) (D := D) (u := u) hc t
  rw [← hs, Wiring.sample, (Wiring.join_time hj).1] at ha
  rw [← ht, Wiring.sample, (Wiring.join_time hj).2] at hb
  rw [ha, hb, sub_eq_iff_eq_add.mp h₁]
  abel


/-- The active constraints of the trial set follow from the uniform
weighted estimate and the two scalar coupling rows at each middle. -/
theorem bounds [Kirchhoff.Cascade.Growth]
    (hJ : 3 ≤ J) (hκ : 0 ≤ κ) (hα : 0 ≤ D.α)
    (hδ : D.δ = δ κ J) (hR : D.R = R D.α J) (hsmall : ∀ l, 2 * R D.α J l ≤ 1)
    (hw : ∀ m, H J (m / 4) ≤ (w m : ℝ)) (href : D.EndpointBounds)
    (hu : Small I D κ J u) (hj : Joined I D u) :
    ActiveBounds D (corrected I hc D u) := by
  refine ⟨corrected_zero I hc D u, hj.eq hc, hu.error hc hδ, ?_⟩
  intro s hs i hi he
  have hne : i.val ≠ omitted s := by
    intro h
    exact he (by simp [support_chart, h])
  rw [hR]
  refine (Residual.corrected_external_radius hJ hκ hα hδ hw href hs hi he
    (hu.error hc hδ s i hi hne)).trans ?_
  rw [pow_two, ← mul_assoc]
  exact mul_le_of_le_one_left (Real.exp_pos _).le (hsmall _)


section Projection

variable (I) (b : ℕ) (T : ℕ → Mode N → Transfer) (v : Node N w → Mode N → Directions.Plane)

/-- The two exterior forms take their lines from the same chronological
transfer as the later passive solve. -/
def row (s : Node N w) (j : S (kind s.1)) : Pair →L[ℝ] ℝ :=
  boundaryRow b T s (modeAt I hc s j) (v s (modeAt I hc s j))

def rows (e : Wiring.Edge N) (j : S (kind e)) : (Pair →L[ℝ] ℝ) × (Pair →L[ℝ] ℝ) :=
  (row I hc b T v (right w e) j, row I hc b T v (left w e) j)

def datum (D : Data N w Pair) (s : Node N w) (j : S (kind s.1)) : ℝ :=
  -(row I hc b T v s j) (reference I hc D s j)

def targets (D : Data N w Pair) : Wiring.Ends kind S :=
  fun e j => (datum I hc b T v D (right w e) j, datum I hc b T v D (left w e) j)

def Projected (D : Data N w Pair) (u : Wiring.Table w kind S) : Prop :=
  ∀ e : Wiring.Edge N, ∀ j, j ≠ I (kind e) →
    (rows I hc b T v e j).1 (u e (UniformInverse.last _ _) j) = (targets I hc b T v D e j).1 ∧
    (rows I hc b T v e j).2 (u e (UniformInverse.first _ _) j) = (targets I hc b T v D e j).2

variable {I b T v}


theorem Projected.apply (h : Projected I hc b T v D u)
    (s : Node N w) (hs : Endpoint s) (j : S (kind s.1)) (hj : j ≠ I (kind s.1)) :
    row I hc b T v s j (Wiring.sample u s j) = datum I hc b T v D s j := by
  obtain ⟨e,k⟩ := s
  rcases side_cases hs with he | he
  · have hk : k = (left w e).2 := by
      exact eq_of_heq (Sigma.mk.inj he).2
    subst k
    change row I hc b T v (left w e) j (Wiring.sample u (left w e) j) =
      datum I hc b T v D (left w e) j
    rw [show Wiring.sample u (left w e) = u e (UniformInverse.first _ _) from
      Wiring.sample_node u e _]
    exact (h e j hj).2
  · have hk : k = (right w e).2 := by
      exact eq_of_heq (Sigma.mk.inj he).2
    subst k
    change row I hc b T v (right w e) j (Wiring.sample u (right w e) j) =
      datum I hc b T v D (right w e) j
    rw [show Wiring.sample u (right w e) = u e (UniformInverse.last _ _) from
      Wiring.sample_node u e _]
    exact (h e j hj).1

theorem Projected.selected (h : Projected I hc b T v D u) :
    Selected b T v (corrected I hc D u) := by
  intro s hs i hi he
  have ho : i.val ≠ omitted s := by
    intro h
    exact he (by simp [support_chart, h])
  obtain ⟨j, rfl⟩ := modeAt_covers I hc hi ho
  have hj : j ≠ I (kind s.1) := by
    intro h
    subst j
    exact he (by simp [support_chart])
  rw [corrected_apply, map_add]
  change row I hc b T v s j (reference I hc D s j) + row I hc b T v s j (Wiring.sample u s j) = 0
  rw [h.apply hc s hs j hj, datum, add_neg_cancel]


theorem datum_bound [Kirchhoff.Cascade.Growth] {μ L : ℝ}
    (hκ : 0 ≤ κ) (hμα : D.α ≤ μ) (hL : 0 ≤ L) (hJ : 2 * κ ≤ (μ - D.α) * J)
    (hδ : D.δ = δ κ J) (hw : ∀ m, H J (m / 4) ≤ (w m : ℝ))
    (href : Residual.ReferenceDecay D μ L)
    (hd : ∀ k i, (T k i).toContinuousLinearMap.det = 1)
    (hv : ∀ s i, ‖v s i‖ = 1) (s : Node N w) (hs : Endpoint s)
    (j : S (kind s.1)) (hj : j ≠ I (kind s.1)) :
    ‖datum I hc b T v D s j‖ /
      (Wiring.unitScale κ J s.1 * UniformInverse.Profile.weight D.α
        (Wiring.external I (kind s.1)) (Wiring.time s).val j) ≤ L * δ κ J 0 := by
  rw [datum, norm_neg, ← scale_eq I hc D hδ]
  apply Residual.trial_projection (P := row I hc b T v s j) hκ hμα hL hJ hδ hw href hs
    (modeAt_active I hc s j) (profileSlot_external _ _ hj)
  exact normal_le (bandProduct_det (fun k => hd k _) _ _) (hv s _) _


section Continuity

variable {W : Type*} [TopologicalSpace W] (I b)
  {A : W → ℕ → Mode N → Transfer}

theorem row_continuous
    (hA : ∀ k i, Continuous fun x => (A x k i).toContinuousLinearMap)
    (hd : ∀ x k i, (A x k i).toContinuousLinearMap.det = 1)
    (hv : ∀ s i, ‖v s i‖ = 1) (s : Node N w) (j : S (kind s.1)) :
    Continuous (fun x => row I hc b (A x) v s j) := by
  let i := modeAt I hc s j
  apply continuousOn_univ.mp
  exact band_normal_continuousOn (B := fun x k => A x k i)
    (fun k => (hA k i).continuousOn) (fun x _ k => hd x k i) (hv s i) _ _

theorem rows_continuous
    (hA : ∀ k i, Continuous fun x => (A x k i).toContinuousLinearMap)
    (hd : ∀ x k i, (A x k i).toContinuousLinearMap.det = 1)
    (hv : ∀ s i, ‖v s i‖ = 1) :
    Continuous (fun x => rows I hc b (A x) v) := by
  apply continuous_pi
  intro e
  apply continuous_pi
  intro j
  exact (row_continuous I hc b hA hd hv (right w e) j).prodMk
    (row_continuous I hc b hA hd hv (left w e) j)

theorem targets_continuous (D : Data N w Pair)
    (hA : ∀ k i, Continuous fun x => (A x k i).toContinuousLinearMap)
    (hd : ∀ x k i, (A x k i).toContinuousLinearMap.det = 1)
    (hv : ∀ s i, ‖v s i‖ = 1) :
    Continuous (fun x => targets I hc b (A x) v D) := by
  apply continuous_pi
  intro e
  apply continuous_pi
  intro j
  have h (s : Node N w) (j : S (kind s.1)) : Continuous fun x => datum I hc b (A x) v D s j :=
    ((row_continuous I hc b hA hd hv s j).clm_apply continuous_const).neg
  exact (h (right w e) j).prodMk (h (left w e) j)

end Continuity

end Projection


end Kirchhoff.Cascade.Trial.Active
