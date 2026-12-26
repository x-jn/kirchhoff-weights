module

public import Kirchhoff.Gevrey.ClippingStability

@[expose] public section

/-!
# Assembly on the original finite trial table

For the purpose of applying the existing far estimates, propagate an
auxiliary endpoint pair on the *whole* band, even at the switch. The
actual stored value at the switch, on both incident edges, is always the
corrected active pair.

The only possible failed passive steps are adjacent to the anchor. In
the four-edge schedule every step subject to a slow-increment inequality
starts strictly after that anchor. Thus those inequalities use exact
transfer, without any change to the prescribed slow constant.
-/

noncomputable section

namespace Kirchhoff.Cascade.Clipping

open Directions Trial
open scoped RealInnerProductSpace InnerProduct

variable {b M : ℝ} {A : ℕ → Transfer} {d : ℕ → ℝ} {o p r : ℕ} {u : Plane} {v : Pair}

/-- Auxiliary switch value for the unchanged, whole-path far estimates. -/
def seed (b : ℝ) (A : ℕ → Transfer) (d : ℕ → ℝ) (o p : ℕ) (u : Plane) (v : Pair) : Pair :=
  if o = p then v else forecast b (bandBlock A d o p) u v

theorem seed_exact (hb : 0 < b) (hu : ‖u‖ = 1)
    (hl : b ≤ ‖((bandBlock A d o p)†) u‖) (hv : row b A d o p u v = 0) :
    seed b A d o p u v = v := by
  rw [seed, forecast_exact hb hu hl ((row_zero hu _ _ _ _ _ _).mp hv), ite_self]

theorem seed_bound (hb : 0 < b) (hbM : b ≤ M) (hu : ‖u‖ = 1)
    (hd : ∀ j, (A j).toContinuousLinearMap.det = 1) (hg : ∀ j, 1 ≤ d j)
    (hk : ∀ k ≤ spanLength o p, ‖block (inward A o p) d k‖ ≤ M)
    (hr : r ∈ Set.uIcc p o) (v : Pair) :
    ‖move A p r (seed b A d o p u v)‖ ≤ 2 * (M/b) * ‖v‖ := by
  by_cases h : o = p
  · subst o
    rw [seed, ite_eq_left rfl]
    simpa only [propagate_empty] using propagate_bound hb hbM hu hd hg hk hr v
  rw [seed, ite_eq_right h]
  have hx : path b (inward A o p) d (spanLength o p) u (asPair.symm v) (spanLength o p) =
      asPair.symm (forecast b (bandBlock A d o p) u v) := by
    rw [forecast, ContinuousLinearEquiv.symm_apply_apply, path_end hg]
    rfl
  have he := extend_unique (z := path b (inward A o p) d (spanLength o p) u (asPair.symm v))
    (inward_det hd o p) (fun _ _ => path_step hg _ _ _ _ _ _) hx (coord_le hr)
  have ha := asPair_bound (asPair.symm (move A p r (forecast b (bandBlock A d o p) u v)))
  rw [ContinuousLinearEquiv.apply_symm_apply, move_coord hd _ hr, ← he] at ha
  have hM := hb.trans_le hbM
  exact ha.trans ((path_bound hb hu hg (coord_le hr) (hk _ (coord_le hr)) _).trans
    ((mul_le_mul_of_nonneg_left (asPair_symm_bound v) (by positivity : 0 ≤ M/b)).trans_eq
      (by ring)))

variable {N K : ℕ} {w : ℕ → ℕ} {s t : Node N w} {i : Mode N}
  {T : ℕ → Mode N → Transfer} {g : Node N w → Mode N → ℕ → ℝ}
  {e : Node N w → Mode N → Plane} {c : Table N w Pair} {D : Data N w Pair}

def boundary (b : ℝ) (K : ℕ) (T : ℕ → Mode N → Transfer) (g : Node N w → Mode N → ℕ → ℝ)
    (s : Node N w) (i : Mode N) (v : Plane) : Pair →L[ℝ] ℝ :=
  row b (fun j => T j i) (g s i) (outerStamp K s i) (stamp s) v

def Selected (b : ℝ) (K : ℕ) (T : ℕ → Mode N → Transfer)
    (g : Node N w → Mode N → ℕ → ℝ) (e : Node N w → Mode N → Plane)
    (c : Table N w Pair) : Prop :=
  ∀ s, Endpoint s → ∀ i : Mode N, i.val ∈ activeAt (edge s) →
    i.val ∉ supportAt (chart s) → boundary b K T g s i (e s i) (c s i) = 0

def Safe (b : ℝ) (K : ℕ) (T : ℕ → Mode N → Transfer)
    (g : Node N w → Mode N → ℕ → ℝ) (e : Node N w → Mode N → Plane) : Prop :=
  ∀ s, Endpoint s → ∀ i : Mode N, i.val ∈ activeAt (edge s) →
    i.val ∉ supportAt (chart s) →
      b ≤ ‖((bandBlock (fun j => T j i) (g s i) (outerStamp K s i) (stamp s))†) (e s i)‖

def PrefixBounds (K : ℕ) (T : ℕ → Mode N → Transfer)
    (g : Node N w → Mode N → ℕ → ℝ) (M : ℝ) : Prop :=
  ∀ s, Endpoint s → ∀ i : Mode N, i.val ∈ activeAt (edge s) →
    i.val ∉ supportAt (chart s) → ∀ k ≤ spanLength (outerStamp K s i) (stamp s),
      ‖block (inward (fun j => T j i) (outerStamp K s i) (stamp s)) (g s i) k‖ ≤ M

def seeds (b : ℝ) (K : ℕ) (T : ℕ → Mode N → Transfer) (g : Node N w → Mode N → ℕ → ℝ)
    (e : Node N w → Mode N → Plane) (c : Table N w Pair) : Table N w Pair :=
  fun s i => seed b (fun j => T j i) (g s i) (outerStamp K s i) (stamp s) (e s i) (c s i)

/-- Retain the corrected value at every node with the anchor's stamp.
This includes active nodes and both representatives of a switch. -/
def assign (b : ℝ) (K : ℕ) (T : ℕ → Mode N → Transfer) (g : Node N w → Mode N → ℕ → ℝ)
    (e : Node N w → Mode N → Plane) (c : Table N w Pair) : Table N w Pair :=
  fun s i => if stamp s = stamp (anchor s i) then c (anchor s i) i
    else Trial.fill (seeds b K T g e c) T s i

theorem assign_active (hi : i.val ∈ activeAt (edge s)) :
    assign b K T g e c s i = c s i := by
  rw [assign, anchor_active hi, ite_eq_left rfl]

theorem assign_join (hc : ActiveBounds D c) (h : Join s t) :
    assign b K T g e c s = assign b K T g e c t := by
  funext i
  rcases h.anchor_eq_or_shared i with ha | hs
  · simp only [assign, Trial.fill, ha, h.stamp_eq]
  have ht := hs
  rw [h.chart_eq] at ht
  rw [assign_active (support_subset s hs), assign_active (support_subset t ht)]
  rw [support_chart, Finset.mem_insert, Finset.mem_singleton] at hs
  rcases hs with hs | hs
  · have ht' : i.val = omitted t := by rw [hs, omitted, omitted, h.chart_eq]
    rw [hc.omitted_zero _ _ hs, hc.omitted_zero _ _ ht']
  · exact hc.join s t h i hs

/-- Both band and far values in the stored table agree with the
chronological propagation rule. -/
theorem assign_eq_propagate (hK : 0 < K) (b : ℝ) (T : ℕ → Mode N → Transfer)
    (g : Node N w → Mode N → ℕ → ℝ) (e : Node N w → Mode N → Plane)
    (c : Table N w Pair) (s : Node N w) (i : Mode N) :
    assign b K T g e c s i =
      propagate b (fun j => T j i) (g (anchor s i) i)
        (outerStamp K (anchor s i) i) (stamp (anchor s i))
        (e (anchor s i) i) (c (anchor s i) i) (stamp s) := by
  by_cases heq : stamp s = stamp (anchor s i)
  · rw [assign, ite_eq_left heq, heq, propagate_self]
  have hi : i.val ∉ activeAt (edge s) := fun ha => heq (by rw [anchor_active ha])
  rw [assign, ite_eq_right heq, Trial.fill, seeds, seed, propagate]
  by_cases h : outerStamp K (anchor s i) i = stamp (anchor s i)
  · rw [ite_eq_left h, ite_eq_right (by unfold away; omega)]
  have ha : away (outerStamp K (anchor s i) i) (stamp (anchor s i)) (stamp s) := by
    rw [anchor_stamp K hi] at h ⊢
    unfold away
    by_cases hp : edge s < introEdge i.val
    · have hs := (stamp_range s).2.trans ((offset_strictMono w).monotone
        (show edge s + 1 ≤ edge (anchor s i) by rw [(anchor_past hp).1]; exact hp))
      have h₀ := (stamp_range (anchor s i)).1
      have hu : 4 * (i.val.1 - K) ≤ introEdge i.val := by
        unfold introEdge
        cases i.val.2 <;> simp only <;> omega
      rw [bandEnd, ite_eq_left hp] at h ⊢
      rw [(anchor_past hp).1] at hs h₀
      have := (offset_strictMono w).monotone hu
      omega
    · rw [mem_active_iff] at hi
      have hf : removeEdge i.val < edge s := by omega
      have hs := (stamp_range (anchor s i)).2
      rw [(anchor_future hf).1] at hs
      have h₀ := (stamp_range s).1
      have h₁ : offset w (removeEdge i.val + 1) ≤ offset w (edge s) :=
        (offset_strictMono w).monotone hf
      have he := edge_lt s
      have hm : removeEdge i.val ≤ 4 * i.val.1 + 2 := by
        unfold removeEdge
        cases i.val.2 <;> simp only <;> omega
      have hu : removeEdge i.val + 1 ≤ 4 * min N (i.val.1 + K + 1) := by omega
      have := (offset_strictMono w).monotone hu
      rw [bandEnd, ite_eq_right hp] at h ⊢
      omega
  rw [ite_eq_right h, ite_eq_left ha]

theorem assign_passive (hK : 0 < K) (h : Step s t) (hi : i.val ∉ activeAt (edge s))
    (hn : ¬adjacent (outerStamp K (anchor s i) i) (stamp (anchor s i)) (stamp s)) :
    T (stamp s) i (assign b K T g e c s i) = assign b K T g e c t i := by
  rw [assign_eq_propagate hK, assign_eq_propagate hK, ← h.anchor_eq hi, h.stamp_eq]
  exact propagate_step hn _ (fun j => T j i) _ _ _

/-- Removal occurs no later than edge `4*l+2`; the first edge with the
slow constraint has index at least `4*l+4`. -/
theorem slow_after_anchor (hi : i.val.1 < gen s) : stamp (anchor s i) < stamp s := by
  unfold gen at hi
  have hu : removeEdge i.val ≤ 4 * i.val.1 + 2 := by
    unfold removeEdge
    cases i.val.2 <;> simp only <;> omega
  have hp : removeEdge i.val < edge s := by omega
  refine lt_of_le_of_lt (stamp_range (anchor s i)).2
    (lt_of_lt_of_le ((offset_strictMono w) ?_) (stamp_range s).1)
  rw [(anchor_future hp).1]
  omega

theorem assign_slow_step (h : Step s t) (hi : i.val.1 < gen s) :
    T (stamp s) i (assign b K T g e c s i) = assign b K T g e c t i := by
  have hs := slow_after_anchor hi
  have ht := h.stamp_eq
  have ha := h.anchor_eq (i := i) (slow_inactive hi)
  rw [assign, ite_eq_right (by omega), assign, ← ha, ht, ite_eq_right (by omega)]
  exact Trial.fill_passive h (slow_inactive hi)

/-- A trial with no clipping uses the original scalar boundary equations. -/
theorem selected_exact (hb : 0 < b) (he : ∀ s i, ‖e s i‖ = 1)
    (hg : ∀ s i j, 1 ≤ g s i j) (hs : Selected b K T g e c) (hl : Safe b K T g e) :
    Trial.Selected K T e c := by
  intro s h i ha hx
  have hv := hs s h i ha hx
  rw [boundary, row_exact hb (he s i) (hg s i) (hl s h i ha hx)] at hv
  exact hv

theorem assign_exact (hb : 0 < b) (he : ∀ s i, ‖e s i‖ = 1)
    (hs : Selected b K T g e c) (hl : Safe b K T g e) :
    assign b K T g e c = Trial.fill c T := by
  funext s i
  by_cases ha : i.val ∈ activeAt (edge s)
  · rw [assign_active ha, Trial.fill_active ha]
  obtain ⟨hp, hx⟩ := anchor_external ha
  have hm := anchor_mem s i
  have hz := seed_exact hb (he _ _) (hl _ hp i hm hx) (hs _ hp i hm hx)
  by_cases h : stamp s = stamp (anchor s i)
  · rw [assign, ite_eq_left h, Trial.fill, h, move_self]
  · rw [assign, ite_eq_right h, Trial.fill, Trial.fill, seeds, hz]

theorem assign_mem (hc : ActiveBounds D c)
    (hp : PropagationBounds D (seeds b K T g e c) T) : assign b K T g e c ∈ D.box := by
  have hbound : ∀ s, ∀ i : Mode N, i.val ∉ activeAt (edge s) →
      ‖assign b K T g e c s i‖ ≤ D.R i.val.1 := by
    intro s i hi
    by_cases h : stamp s = stamp (anchor s i)
    · obtain ⟨he, hx⟩ := anchor_external hi
      rw [assign, ite_eq_left h]
      exact hc.endpoint _ he i (anchor_mem s i) hx
    · rw [assign, ite_eq_right h]
      exact hp.outward s i hi
  refine ⟨?_, ?_, ?_, fun _ _ h => assign_join hc h⟩
  · intro s i
    by_cases h : i.val ∈ activeAt (edge s)
    · rw [assign_active h]
      by_cases ho : i.val = omitted s
      · simp [hc.omitted_zero s i ho, Data.center, Data.radius, ho]
      · simpa [Data.center, Data.radius, ho, h] using hc.error s i h ho
    · have ho : i.val ≠ omitted s := fun hh => h (hh.symm ▸ omitted_active s)
      simpa [Data.center, Data.radius, ho, h] using hbound s i h
  · intro s hs i hi
    by_cases h : i.val ∈ activeAt (edge s)
    · rw [assign_active h]
      exact hc.endpoint s hs i h hi
    · exact hbound s i h
  · intro s t h i hi
    rw [← assign_slow_step h hi]
    exact hp.step s t h i hi _ (hbound s i (slow_inactive hi))

end Kirchhoff.Cascade.Clipping
