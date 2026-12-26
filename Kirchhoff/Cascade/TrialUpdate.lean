module

public import Kirchhoff.Cascade.Trial
public import Kirchhoff.Cascade.Brouwer
public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps

@[expose] public section

/-!
# The finite matching map

A corrected active table is filled outwards using the trial transfers.
The two identities in `Matches` express the fixed point in the form needed
to pass to one physical solution. In particular, every passive slot must
satisfy the actual transfer equation.
-/

noncomputable section

namespace Kirchhoff.Cascade.Trial

variable {N : ℕ} {w : ℕ → ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Every active coordinate is fixed and every passive coordinate advances by
the corresponding trial transfer. The latter includes the steps which are
filled backwards from an introduction switch. -/
def Matches (c : Table N w E → Table N w E)
    (T : Table N w E → ℕ → Mode N → E ≃L[ℝ] E) (x : Table N w E) : Prop :=
  (∀ s, ∀ i : Mode N, i.val ∈ activeAt (edge s) → x s i = c x s i) ∧
  (∀ s t, Step s t → ∀ i : Mode N, i.val ∉ activeAt (edge s) →
    T x (stamp s) i (x s i) = x t i)


/-- Product of trial transfers from stamp zero. The cancellation law makes
the action between two stamps independent of everything preceding them. -/
def product (A : ℕ → E ≃L[ℝ] E) : ℕ → E ≃L[ℝ] E
  | 0 => ContinuousLinearEquiv.refl ℝ E
  | r+1 => (product A r).trans (A r)

/-- Action from stamp `r` to stamp `s` in either direction. -/
def move (A : ℕ → E ≃L[ℝ] E) (r s : ℕ) : E ≃L[ℝ] E :=
  (product A r).symm.trans (product A s)

@[simp] theorem move_self (A : ℕ → E ≃L[ℝ] E) (r : ℕ) (v : E) :
    move A r r v = v :=
  (product A r).apply_symm_apply v

theorem move_cancel (A : ℕ → E ≃L[ℝ] E) (r s t : ℕ) (v : E) :
    move A s t (move A r s v) = move A r t v := by
  simp [move]

theorem move_succ (A : ℕ → E ≃L[ℝ] E) (r s : ℕ) (v : E) :
    move A r (s+1) v = A s (move A r s v) := by
  simp [move, product]

theorem move_pred (A : ℕ → E ≃L[ℝ] E) (r s : ℕ) (v : E) :
    move A r s v = (A s).symm (move A r (s+1) v) := by
  rw [move_succ, ContinuousLinearEquiv.symm_apply_apply]


theorem move_interval {A B : ℕ → E ≃L[ℝ] E} {r s : ℕ}
    (h : ∀ k, min r s ≤ k → k < max r s → A k = B k) (v : E) :
    move A r s v = move B r s v := by
  have forward (p q : ℕ) (hpq : p ≤ q)
      (hag : ∀ k, p ≤ k → k < q → A k = B k) (u : E) :
      move A p q u = move B p q u := by
    induction q, hpq using Nat.le_induction with
    | base => simp
    | succ k hk ih =>
      rw [move_succ, move_succ, hag k hk (by omega), ih (fun l hl hlt => hag _ hl (by omega))]
  rcases le_total r s with hrs | hrs
  · rw [min_eq_left hrs, max_eq_right hrs] at h
    exact forward _ _ hrs h v
  · rw [min_eq_right hrs, max_eq_left hrs] at h
    apply (move A s r).injective
    rw [move_cancel, forward _ _ hrs h, move_cancel, move_self, move_self]

theorem intro_lt {s : Node N w} {i : Mode N} (hp : edge s < introEdge i.val) :
    introEdge i.val < 4*N := by
  have h := mem_allLabels.mp i.property
  rcases i with ⟨⟨l, d⟩, hi⟩
  cases d <;> simp [introEdge] at h hp ⊢ <;> omega

/-- A passive slot uses exactly one corrected endpoint. Before introduction it
uses the source of the introduction switch. After removal it uses the target
of the removal switch. An active slot is its own anchor. -/
def anchor (s : Node N w) (i : Mode N) : Node N w :=
  if h : edge s < introEdge i.val then
    node (intro_lt h) (Nat.zero_le _)
  else if k : removeEdge i.val < edge s then
    node (k.trans (edge_lt s)) le_rfl
  else s

theorem anchor_active {s : Node N w} {i : Mode N} (h : i.val ∈ activeAt (edge s)) :
    anchor s i = s := by
  rw [mem_active_iff] at h
  rw [anchor, dite_eq_right (not_lt.mpr h.1), dite_eq_right (not_lt.mpr h.2)]


theorem anchor_past {s : Node N w} {i : Mode N} (h : edge s < introEdge i.val) :
    edge (anchor s i) = introEdge i.val ∧ index (anchor s i) = 0 := by
  rw [anchor, dite_eq_left h]
  exact ⟨rfl, rfl⟩

theorem anchor_future {s : Node N w} {i : Mode N} (h : removeEdge i.val < edge s) :
    edge (anchor s i) = removeEdge i.val ∧
    index (anchor s i) = length w (removeEdge i.val) := by
  have hn := (intro_le_remove i.val).trans h.le
  rw [anchor, dite_eq_right (not_lt.mpr hn), dite_eq_left h]
  exact ⟨rfl, rfl⟩

theorem anchor_mem (s : Node N w) (i : Mode N) : i.val ∈ activeAt (edge (anchor s i)) := by
  have ht := intro_le_remove i.val
  rw [mem_active_iff]
  by_cases hp : edge s < introEdge i.val
  · rw [(anchor_past hp).1]; exact ⟨le_rfl, ht⟩
  by_cases hf : removeEdge i.val < edge s
  · rw [(anchor_future hf).1]; exact ⟨ht, le_rfl⟩
  have ha := (mem_active_iff i.val (edge s)).mpr ⟨le_of_not_gt hp, le_of_not_gt hf⟩
  rw [anchor_active ha]
  exact (mem_active_iff ..).mp ha

theorem anchor_external {s : Node N w} {i : Mode N} (h : i.val ∉ activeAt (edge s)) :
    Endpoint (anchor s i) ∧ i.val ∉ supportAt (chart (anchor s i)) := by
  rw [mem_active_iff] at h
  by_cases hp : edge s < introEdge i.val
  · obtain ⟨he, hi⟩ := anchor_past hp
    refine ⟨Or.inl hi, ?_⟩
    rw [chart_start hi, he]
    have hl : introEdge i.val ≤ 4 * i.val.1 := Nat.sub_le ..
    exact (first_external (i := i.val) (by omega)).1
  · have hf : removeEdge i.val < edge s := by omega
    obtain ⟨he, hi⟩ := anchor_future hf
    rw [← he] at hi
    refine ⟨Or.inr hi, ?_⟩
    rw [chart_end hi, he]
    exact (last_external _).2


theorem Step.anchor_eq {s t : Node N w} (h : Step s t) {i : Mode N}
    (hi : i.val ∉ activeAt (edge s)) : anchor s i = anchor t i := by
  rw [mem_active_iff] at hi
  by_cases hp : edge s < introEdge i.val
  · have hu := anchor_past (s := t) (i := i) (h.1 ▸ hp)
    have hs := anchor_past hp
    exact node_ext (hs.1.trans hu.1.symm) (hs.2.trans hu.2.symm)
  · have hf : removeEdge i.val < edge s := by omega
    have hu := anchor_future (s := t) (i := i) (h.1 ▸ hf)
    have hs := anchor_future hf
    exact node_ext (hs.1.trans hu.1.symm) (hs.2.trans hu.2.symm)


/-- Across a join, a label shared by the active subsystems is in the marked
support. Every other label has the same anchor on the two sides. -/
theorem Join.anchor_eq_or_shared {s t : Node N w} (h : Join s t) (i : Mode N) :
    anchor s i = anchor t i ∨ i.val ∈ supportAt (chart s) := by
  have he := h.1
  have hr := intro_le_remove i.val
  by_cases hp : edge s < introEdge i.val
  · left
    have hs := anchor_past hp
    by_cases hu : edge t < introEdge i.val
    · have ht := anchor_past hu
      exact node_ext (hs.1.trans ht.1.symm) (hs.2.trans ht.2.symm)
    have ha : i.val ∈ activeAt (edge t) := by rw [mem_active_iff]; omega
    rw [anchor_active ha]
    exact node_ext (hs.1.trans (by omega)) (hs.2.trans h.2.2.symm)
  by_cases hf : removeEdge i.val < edge t
  · left
    have ht := anchor_future hf
    by_cases hu : removeEdge i.val < edge s
    · have hs := anchor_future hu
      exact node_ext (hs.1.trans ht.1.symm) (hs.2.trans ht.2.symm)
    have ha : i.val ∈ activeAt (edge s) := by rw [mem_active_iff]; omega
    rw [anchor_active ha]
    have hh : edge s = removeEdge i.val := by omega
    exact node_ext (hh.trans ht.1.symm)
      (h.2.1.trans ((congrArg (length w) hh).trans ht.2.symm))
  right
  rw [chart_end h.2.1, mem_support_iff]
  exact ⟨Or.inr (by omega), by omega⟩


/-- The same family of maps acts in both directions. -/
def fill (c : Table N w E) (T : ℕ → Mode N → E ≃L[ℝ] E) : Table N w E :=
  fun s i => move (fun r => T r i) (stamp (anchor s i)) (stamp s) (c (anchor s i) i)

variable {c : Table N w E} {T : ℕ → Mode N → E ≃L[ℝ] E}

theorem fill_active {s : Node N w} {i : Mode N} (h : i.val ∈ activeAt (edge s)) :
    fill c T s i = c s i := by
  rw [fill, anchor_active h, move_self]

theorem fill_passive {s t : Node N w} (h : Step s t) {i : Mode N}
    (hi : i.val ∉ activeAt (edge s)) :
    T (stamp s) i (fill c T s i) = fill c T t i := by
  rw [fill, fill, h.anchor_eq hi, h.stamp_eq, move_succ]

/-- It suffices to enforce equality of the internal pair, since the omitted
slot is zero by construction and external slots are filled from the same
physical endpoint on both incident edges. -/
theorem fill_join (ho : ∀ s, ∀ i : Mode N, i.val = omitted s → c s i = 0)
    (hj : ∀ s t, Join s t → ∀ i : Mode N, i.val = internal s → c s i = c t i)
    {s t : Node N w} (h : Join s t) : fill c T s = fill c T t := by
  funext i
  rcases h.anchor_eq_or_shared i with ha | hs
  · rw [fill, fill, ha, h.stamp_eq]
  have ht := hs
  rw [h.chart_eq] at ht
  rw [fill_active (support_subset s hs), fill_active (support_subset t ht)]
  rw [support_chart, Finset.mem_insert, Finset.mem_singleton] at hs
  rcases hs with hs | hs
  · have ht' : i.val = omitted t := by rw [hs, omitted, omitted, h.chart_eq]
    rw [ho _ _ hs, ho _ _ ht']
  · exact hj s t h i hs


section Continuity

variable {X : Type*} [TopologicalSpace X] {U : Set X}
  {A : X → ℕ → E ≃L[ℝ] E} {v : X → E}

theorem product_continuousOn
    (ha : ∀ k, ContinuousOn (fun x => (A x k).toContinuousLinearMap) U)
    (hv : ContinuousOn v U) (r : ℕ) :
    ContinuousOn (fun x => product (A x) r (v x)) U := by
  induction r with
  | zero => exact hv
  | succ r ih => exact (ha r).clm_apply ih

theorem product_symm_continuousOn
    (ha : ∀ k, ContinuousOn (fun x => (A x k).symm.toContinuousLinearMap) U)
    (hv : ContinuousOn v U) (r : ℕ) :
    ContinuousOn (fun x => (product (A x) r).symm (v x)) U := by
  induction r generalizing v with
  | zero => exact hv
  | succ r ih => exact ih ((ha r).clm_apply hv)

theorem move_continuousOn
    (ha : ∀ k, ContinuousOn (fun x => (A x k).toContinuousLinearMap) U)
    (hb : ∀ k, ContinuousOn (fun x => (A x k).symm.toContinuousLinearMap) U)
    (hv : ContinuousOn v U) (r s : ℕ) :
    ContinuousOn (fun x => move (A x) r s (v x)) U :=
  product_continuousOn ha (product_symm_continuousOn hb hv r) s


theorem fill_continuousOn {c : X → Table N w E} {T : X → ℕ → Mode N → E ≃L[ℝ] E}
    (hc : ContinuousOn c U)
    (ha : ∀ k i, ContinuousOn (fun x => (T x k i).toContinuousLinearMap) U)
    (hb : ∀ k i, ContinuousOn (fun x => (T x k i).symm.toContinuousLinearMap) U) :
    ContinuousOn (fun x => fill (c x) (T x)) U := by
  refine continuousOn_pi.mpr fun s => continuousOn_pi.mpr fun i => ?_
  have hci := continuousOn_pi.mp (continuousOn_pi.mp hc (anchor s i)) i
  exact move_continuousOn (A := fun x k => T x k i)
    (fun k => ha k i) (fun k => hb k i) hci _ _

end Continuity


/-- Bounds on the output of the active linear solve at one trial.
The equality concerns only the internal component at a shared middle. -/
structure ActiveBounds (D : Data N w E) (y : Table N w E) : Prop where
  omitted_zero : ∀ s, ∀ i : Mode N, i.val = omitted s → y s i = 0
  join : ∀ s t, Join s t → ∀ i : Mode N, i.val = internal s → y s i = y t i
  error : ∀ s, ∀ i : Mode N, i.val ∈ activeAt (edge s) → i.val ≠ omitted s →
    ‖y s i - D.ref s i‖ ≤ D.scale s i
  endpoint : ∀ s, Endpoint s → ∀ i : Mode N, i.val ∈ activeAt (edge s) →
    i.val ∉ supportAt (chart s) → ‖y s i‖ ≤ D.R i.val.1

/-- The two passive estimates for the same transfer matrices. -/
structure PropagationBounds (D : Data N w E) (y : Table N w E)
    (A : ℕ → Mode N → E ≃L[ℝ] E) : Prop where
  outward : ∀ s, ∀ i : Mode N, i.val ∉ activeAt (edge s) →
    ‖move (fun r => A r i) (stamp (anchor s i)) (stamp s) (y (anchor s i) i)‖ ≤ D.R i.val.1
  step : ∀ s t, Step s t → ∀ i : Mode N, i.val.1 < gen s → ∀ v : E,
    ‖v‖ ≤ D.R i.val.1 → ‖A (stamp s) i v - v‖ ≤ D.slow s i


/-- The outer timestamp of the band used to fill a passive slot. -/
def bandEnd (K : ℕ) (s : Node N w) (i : Mode N) : ℕ :=
  if edge s < introEdge i.val then offset w (4*(i.val.1-K))
  else offset w (4*min N (i.val.1+K+1))

theorem fill_mem {D : Data N w E} (hc : ActiveBounds D c) (hp : PropagationBounds D c T) :
    fill c T ∈ D.box := by
  refine ⟨?_, ?_, ?_, fun _ _ h => fill_join hc.omitted_zero hc.join h⟩
  · intro s i
    by_cases h : i.val ∈ activeAt (edge s)
    · rw [fill_active h]
      by_cases ho : i.val = omitted s
      · simp [hc.omitted_zero s i ho, Data.center, Data.radius, ho]
      · simpa [Data.center, Data.radius, ho, h] using hc.error s i h ho
    · have ho : i.val ≠ omitted s := fun e => h (e.symm ▸ omitted_active s)
      have hb : ‖fill c T s i‖ ≤ D.R i.val.1 := hp.outward s i h
      simpa [Data.center, Data.radius, ho, h] using hb
  · intro s hs i hi
    by_cases h : i.val ∈ activeAt (edge s)
    · rw [fill_active h]
      exact hc.endpoint s hs i h hi
    · exact hp.outward s i h
  · intro s t h i hi
    have hh := slow_inactive hi
    rw [← fill_passive h hh]
    exact hp.step s t h i hi _ (hp.outward s i hh)


/-- The update reinstates every passive mode using the actual trial matrices. -/
def update (u : Table N w E → Table N w E)
    (A : Table N w E → ℕ → Mode N → E ≃L[ℝ] E) (x : Table N w E) :=
  fill (u x) (A x)

theorem matches_of_fixed {u : Table N w E → Table N w E}
    {A : Table N w E → ℕ → Mode N → E ≃L[ℝ] E} {x : Table N w E}
    (h : update u A x = x) : Matches u A x := by
  constructor
  · intro s i hi
    exact (congrFun (congrFun h s) i).symm.trans (fill_active hi)
  · intro s t hs i hi
    have hp : A x (stamp s) i (update u A x s i) = update u A x t i :=
      fill_passive hs hi
    rwa [h] at hp

/-- Apply Brouwer on the actual finite table. The inputs are estimates for
the active corrections and the passive transport, together with continuity
of those corrections and of the individual transfer matrices. -/
theorem exists_matches [FiniteDimensional ℝ E] {D : Data N w E}
    {u : Table N w E → Table N w E}
    {A : Table N w E → ℕ → Mode N → E ≃L[ℝ] E}
    (hne : D.box.Nonempty) (hu : ContinuousOn u D.box)
    (ha : ∀ k i, ContinuousOn (fun x => (A x k i).toContinuousLinearMap) D.box)
    (hb : ∀ k i, ContinuousOn (fun x => (A x k i).symm.toContinuousLinearMap) D.box)
    (hc : ∀ x ∈ D.box, ActiveBounds D (u x))
    (hp : ∀ x ∈ D.box, PropagationBounds D (u x) (A x)) :
    ∃ x ∈ D.box, Matches u A x := by
  have hf : ContinuousOn (update u A) D.box := fill_continuousOn hu ha hb
  have hm : Set.MapsTo (update u A) D.box D.box :=
    fun x hx => fill_mem (hc x hx) (hp x hx)
  obtain ⟨x, hx, hfix⟩ := brouwer_fixed_point D.box_isCompact D.box_convex hne hf hm
  exact ⟨x, hx, matches_of_fixed hfix⟩

end Kirchhoff.Cascade.Trial
