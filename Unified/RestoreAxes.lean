module

public import Unified.RestoreRoles
public import Kirchhoff.Cascade.ActiveSlots
public import Kirchhoff.Cascade.TrialMargin

@[expose] public section

/-!
# The ambient active coordinates on both sides of the flight

There is one ordered embedding of the full two or three dimensional
active set. Only the retained chart changes at the flight.
-/

noncomputable section
namespace Kirchhoff.Unified.Stage.Restore

open Cascade Cascade.EdgeTypes
open Finset

variable {σ : Type} (p : ℕ) [NeZero p] (tag : ℕ → σ)

/-- Physical labels of the ambient axes, independent of the chart. -/
def physical (m : ℕ) : Axis (atIndex p tag m) ↪ Label :=
  let k := atIndex p tag m
  let e := Trial.profileEquiv (model m false) (pair k false 0) (inside k false)
    (profile_card p tag (model m false) false)
  ⟨fun j => (e j).val.val,
    fun _ _ h => e.injective (Subtype.ext (Subtype.ext h))⟩

theorem physical_endpoint (m : ℕ) (d : Bool) (i : Fin 2) :
    physical p tag m (pair (atIndex p tag m) d i) = endpointLabel m d i :=
  profile_label p tag (model m false) false (model_chart m false) d i

theorem physical_low (m : ℕ) (d : Bool) :
    physical p tag m (pair (atIndex p tag m) d 0) = low (m + d.toNat) :=
  (physical_endpoint p tag m d 0).trans (ite_eq_left rfl)

theorem physical_high (m : ℕ) (d : Bool) :
    physical p tag m (pair (atIndex p tag m) d 1) = high (m + d.toNat) :=
  (physical_endpoint p tag m d 1).trans (ite_eq_right (by decide : (1 : Fin 2) ≠ 0))

theorem physical_kept (m : ℕ) (d : Bool) (i : S (atIndex p tag m)) :
    physical p tag m (axes (atIndex p tag m) d i).val = kept p tag m d i := by
  have he := profile_equiv_same (k := atIndex p tag m) (model m false) (model m d)
    (phase_index p tag m) rfl false d (model_chart m false) (model_chart m d)
    (profile_card p tag (model m false) false) (profile_card p tag (model m d) d)
    (axes (atIndex p tag m) d i).val
  exact congrArg Subtype.val (he.trans (profile_equiv_kept (model m d) d
    (kind_card p tag (model m d).1) (profile_card p tag (model m d) d) i))

theorem physical_active (m : ℕ) (j : Axis (atIndex p tag m)) :
    physical p tag m j ∈ activeAt m := by
  obtain ⟨d,i,rfl⟩ := covers _ j
  fin_cases i
  · change physical p tag m (pair (atIndex p tag m) d 0) ∈ activeAt m
    rw [physical_low]
    exact low_mem _ _
  · change physical p tag m (pair (atIndex p tag m) d 1) ∈ activeAt m
    rw [physical_high]
    cases d
    · exact mem_union.mpr (.inl (high_support _))
    · exact mem_union.mpr (.inr (high_support _))

theorem physical_map (m : ℕ) : activeAt m = univ.map (physical p tag m) := by
  ext l
  rw [mem_map]
  refine ⟨fun hl => ?_,fun ⟨j,_,h⟩ => h ▸ physical_active p tag m j⟩
  by_cases ho : l = low (m+false.toNat)
  · exact ⟨_,mem_univ _,(physical_low p tag m false).trans ho.symm⟩
  obtain ⟨i,hi⟩ := kept_covers p tag m false hl ho
  exact ⟨_,mem_univ _,(physical_kept p tag m false i).trans hi⟩

theorem physical_frequency {a : ℝ} (ha : 0 < a) (f g : ℝ) (b : Factors.Values p)
    (m : ℕ) (j : Axis (atIndex p tag m)) :
    EdgeTypes.freq a f g b (atIndex p tag m) j =
      Factors.localFreq a f g b m (physical p tag m j) :=
  profile_frequency ha f g b tag (model m false) false (model_chart m false) j

namespace Clock

variable {p} {M : ℕ} (c : Clock σ p M)

abbrev ambient (e : Fin M) := EdgeTypes.Axis (c.m.kind e)

abbrev axisLabel (e : Fin M) : c.ambient e ↪ Label := physical p c.tag e.val

abbrev omitAxis (e : Fin M) (i : c.Time e) : c.ambient e :=
  pair (c.m.kind e) (side i.val) 0

def retain (e : Fin M) (i : c.Time e) : c.Axis e ↪ c.ambient e :=
  (axes (c.m.kind e) (side i.val)).toEmbedding.trans (Function.Embedding.subtype _)

theorem axis_map (e : Fin M) : activeAt e.val = univ.map (c.axisLabel e) :=
  physical_map p c.tag e.val

theorem axis_active (e : Fin M) (j : c.ambient e) : c.axisLabel e j ∈ activeAt e.val :=
  physical_active p c.tag e.val j

theorem axis_mem (e : Fin M) (j : c.ambient e) : c.axisLabel e j ∈ support M :=
  active_subset e.isLt (c.axis_active e j)

theorem axis_omit (e : Fin M) (i : c.Time e) :
    c.axisLabel e (c.omitAxis e i) = c.omitted (c.stamp e i) := by
  rw [omitted,c.mark_stamp]
  exact physical_low p c.tag e.val (side i.val)

theorem axis_retain (e : Fin M) (i : c.Time e) (j : c.Axis e) :
    c.axisLabel e (c.retain e i j) = c.label e i j :=
  physical_kept p c.tag e.val (side i.val) j

theorem retain_ne (e : Fin M) (i : c.Time e) (j : c.Axis e) :
    c.retain e i j ≠ c.omitAxis e i :=
  (axes (c.m.kind e) (side i.val) j).property

theorem retain_onto (e : Fin M) (i : c.Time e) {j : c.ambient e} (h : j ≠ c.omitAxis e i) :
    ∃ k : c.Axis e, c.retain e i k = j := by
  obtain ⟨k,hk⟩ := (axes (c.m.kind e) (side i.val)).surjective ⟨j,h⟩
  exact ⟨k,congrArg Subtype.val hk⟩

/-- This holds at every matching trial point, even before lifting
the energy to a real signed low velocity. -/
theorem chart_axes {z : c.Path} (hz : c.Matches z) (e : Fin M) (i : c.Time e) :
    (fun j => c.chart z (c.stamp e i) (c.axisLabel e j)) =
      ActiveSlots.pad (c.retain e i) (z.1 e i) := by
  funext j
  by_cases ho : j = c.omitAxis e i
  · subst j
    rw [c.axis_omit,chart,omitted,c.read_low,ActiveSlots.pad_off]
    · rfl
    · rintro ⟨k,hk⟩
      exact c.retain_ne e i k hk
  obtain ⟨k,rfl⟩ := c.retain_onto e i ho
  rw [ActiveSlots.pad_apply,c.axis_retain]
  exact c.read_active hz e i k

end Clock
end Kirchhoff.Unified.Stage.Restore

namespace Kirchhoff.Unified.Stage.Restore.Clock

open Cascade Damping.Arcs Finset

variable {σ : Type} {p M : ℕ} [NeZero p] (c : Clock σ p M)
    {z : c.Path} {β : ℝ} {ε : ℕ → ℝ}

theorem split_active_sum (e : Fin M) (i : c.Time e) (f : Label → ℝ) :
    (∑ l ∈ (support M).erase (c.omitted (c.stamp e i)), f l) =
      (∑ l ∈ passive M e.val, f l) +
      ∑ j ∈ univ.erase (c.omitAxis e i), f (c.axisLabel e j) := by
  have ho := c.axis_mem e (c.omitAxis e i)
  rw [c.axis_omit] at ho
  have hcancel (x y : ℝ) (h : x + f (c.omitted (c.stamp e i)) =
      y + f (c.omitted (c.stamp e i))) : x = y := add_right_cancel h
  apply hcancel
  rw [sum_erase_add _ _ ho,add_assoc,← c.axis_omit e i,
    sum_erase_add _ (fun j => f (c.axisLabel e j)) (mem_univ _)]
  have hactive : (∑ j, f (c.axisLabel e j)) = ∑ l ∈ activeAt e.val, f l := by
    rw [c.axis_map,sum_map]
  rw [hactive]
  exact (sum_sdiff (active_subset e.isLt)).symm

/-- Local parameters computed strictly before taking a square root. -/
def chartParam (β : ℝ) (z : c.Path) (e : Fin M) (i : c.Time e) : ℝ × ℝ :=
  Bootstrap.localParameter β (c.energyAt z (c.stamp e i))
    (∑ l ∈ passive M e.val, (c.chart z (c.stamp e i) l).1 ^ 2)
    (∑ l ∈ passive M e.val, (c.chart z (c.stamp e i) l).2 ^ 2)

theorem chartParam_eq (e : Fin M) (i : c.Time e)
    (hε : |ε (c.stamp e i)| = 1) (hm : 0 ≤ c.margin β z (c.stamp e i)) :
    c.chartParam β z e i = c.parameters β ε z e i :=
  (c.parameters_chart e i hε hm).symm

theorem margin_axes (β : ℝ) (hz : c.Matches z) (e : Fin M) (i : c.Time e) :
    c.margin β z (c.stamp e i) =
      Modal.Mark.margin (c.chartParam β z e i).1 (c.chartParam β z e i).2 0 0
        (c.omitAxis e i) (ActiveSlots.pad (c.retain e i) (z.1 e i)) := by
  rw [← c.chart_axes hz e i,margin,available,c.split_active_sum,c.split_active_sum]
  simp only [Modal.Mark.margin,chartParam,Bootstrap.localParameter,potential]
  ring

theorem state_axes (β : ℝ) (ε : ℕ → ℝ) (hz : c.Matches z) (e : Fin M) (i : c.Time e)
    (j : c.ambient e) :
    let q := c.chartParam β z e i
    let y := start (c.omitAxis e i) (ε (c.stamp e i)) q.1 q.2
      (ActiveSlots.pad (c.retain e i) (z.1 e i))
    c.state β ε z (c.stamp e i) (c.axisLabel e j) = (y.1 j,y.2 j) := by
  intro q y
  by_cases ho : j = c.omitAxis e i
  · subst j
    have hy := start_low (c.omitAxis e i) (ε (c.stamp e i)) q.1 q.2
      (ActiveSlots.pad (c.retain e i) (z.1 e i))
    rw [c.axis_omit,c.state_low,c.margin_axes β hz]
    exact Prod.ext hy.1.symm hy.2.symm
  have hn : c.axisLabel e j ≠ c.omitted (c.stamp e i) := by
    rw [← c.axis_omit]
    exact fun h => ho ((c.axisLabel e).injective h)
  dsimp only [y]
  rw [start_other _ _ _ _ ho,← c.chart_axes hz e i]
  exact sectionPair_other hn

end Kirchhoff.Unified.Stage.Restore.Clock

namespace Kirchhoff.Unified.Stage.Restore

open Cascade Damping.Arcs Finset

/-- Stability under an independent change of the two parameters.
The mass estimate follows from the old radicand alone. -/
theorem margin_shift {ι : Type*} [Fintype ι] [DecidableEq ι] (j : ι)
    (y : Modal.Mark.Chart ι) {q q₀ : ℝ × ℝ} {η : ℝ}
    (hb : 0 ≤ q₀.1) (hr : 0 ≤ Modal.Mark.margin q₀.1 q₀.2 0 0 j y)
    (hq : dist q q₀ ≤ η) :
    Modal.Mark.margin q₀.1 q₀.2 0 0 j y - (q₀.2+2)*η ≤
      Modal.Mark.margin q.1 q.2 0 0 j y := by
  let X := ∑ k ∈ univ.erase j, (y k).1 ^ 2
  let V := ∑ k ∈ univ.erase j, (y k).2 ^ 2
  have hx : 0 ≤ X := sum_nonneg fun _ _ => sq_nonneg _
  have hv : 0 ≤ V := sum_nonneg fun _ _ => sq_nonneg _
  change 0 ≤ q₀.2+0-V-q₀.1*(X-0)-(X-0)^2/2 at hr
  have hmass : X ≤ q₀.2 + 1 := by linarith only [hr,hv,mul_nonneg hb hx,sq_nonneg (X-1)]
  have hη := dist_nonneg.trans hq
  rw [dist_eq_norm] at hq
  have h₁ : q.1-q₀.1 ≤ η :=
    (le_abs_self _).trans ((le_amp_fst _ _).trans hq)
  have h₂ : q₀.2-q.2 ≤ η := by
    rw [← neg_sub]
    exact (neg_le_abs _).trans ((le_amp_snd _ _).trans hq)
  change (q₀.2+0-V-q₀.1*(X-0)-(X-0)^2/2) - (q₀.2+2)*η ≤
    q.2+0-V-q.1*(X-0)-(X-0)^2/2
  linarith only [h₂,mul_le_mul_of_nonneg_right h₁ hx,mul_le_mul_of_nonneg_left hmass hη]

namespace Clock

variable {σ : Type} {p M : ℕ} [NeZero p] (c : Clock σ p M)
    {z : c.Path} {β η d b : ℝ} {q : ℝ × ℝ}

theorem ambient_card (e : Fin M) : Fintype.card (c.ambient e) ≤ 3 := by
  have h : (activeAt e.val).card ≤ 3 := by rw [active_card]; split <;> decide
  rwa [c.axis_map,card_map,card_univ] at h

/-- A positive lower bound in the full physical chart from one
nearby active reference and its passive parameters. -/
theorem margin_of_model (hz : c.Matches z) (e : Fin M) (i : c.Time e)
    (y : c.Axis e → Cascade.Directions.Pair)
    (hq : 0 ≤ q.1) (he : 0 ≤ q.2) (hb : 0 ≤ b)
    (hd : 0 ≤ d) (hd' : d ≤ 1) (hd'' : Trial.squareFactor q.2 * d ≤ 1)
    (hshift : dist (c.chartParam β z e i) q ≤ η)
    (hnear : ‖z.1 e i - y‖ ≤ d)
    (hm : b + (q.2 + 2)*η + (q.1 + q.2 + 3)*(Trial.squareFactor q.2 * d) ≤
      Modal.Mark.margin q.1 q.2 0 0 (c.omitAxis e i) (ActiveSlots.pad (c.retain e i) y)) :
    b ≤ c.margin β z (c.stamp e i) := by
  have hη := dist_nonneg.trans hshift
  have hf := Trial.squareFactor_pos he
  have hs : 0 ≤ b + (q.2 + 2)*η := by positivity
  have h₀ : 0 ≤ Modal.Mark.margin q.1 q.2 0 0 (c.omitAxis e i)
      (ActiveSlots.pad (c.retain e i) y) :=
    (hs.trans (le_add_of_nonneg_right (by positivity))).trans hm
  have hc := Trial.ideal_margin_close (c.omitAxis e i)
    (ActiveSlots.pad (c.retain e i) y) (ActiveSlots.pad (c.retain e i) (z.1 e i))
    (c.ambient_card e) he hq hd hd' hd'' h₀ (by
      intro j _
      rw [← Pi.sub_apply,← map_sub]
      exact (norm_le_pi_norm _ j).trans ((ActiveSlots.norm_pad _ _).trans_le hnear))
  have hy : b + (q.2 + 2)*η ≤ Modal.Mark.margin q.1 q.2 0 0 (c.omitAxis e i)
      (ActiveSlots.pad (c.retain e i) (z.1 e i)) := by
    linarith only [hm,(abs_le.mp hc).1]
  rw [c.margin_axes β hz]
  exact (le_sub_iff_add_le.mpr hy).trans
    (margin_shift _ _ hq (hs.trans hy) hshift)

end Clock
end Kirchhoff.Unified.Stage.Restore
