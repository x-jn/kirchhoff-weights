module

public import Kirchhoff.Cascade.TrialUpdate
public import Kirchhoff.Cascade.Directions
public import Kirchhoff.Cascade.Residual

@[expose] public section

set_option linter.concreteInstances false

/-!
# Trial transport within a band

Each product is evaluated in the chronological frame of a single physical
label. We orient it from the outer stamp toward the switch. The transfer on
the physical table is then identified with the extension in that same product.
This includes a band with identical endpoints and zero transfer steps.
-/

noncomputable section

namespace Kirchhoff.Cascade.Trial

open Directions Products Finset Filter
open scoped Topology

abbrev Transfer := Pair ≃L[ℝ] Pair

/-- Consecutive chronological factors in the Euclidean frame. -/
def factors (A : ℕ → Transfer) (start j : ℕ) : Op :=
  ofPairOp (A (start + j)).toContinuousLinearMap

/-- Number of elementary transfers in a band. -/
def spanLength (outer inner : ℕ) : ℕ := max outer inner - min outer inner

/-- Travel from the outer endpoint to the switch. -/
def inward (A : ℕ → Transfer) (outer inner : ℕ) : ℕ → Op :=
  if outer ≤ inner then factors A outer
  else reversed (factors A inner) (outer-inner)

variable {A : ℕ → Transfer} {outer inner r n k : ℕ}

theorem factors_det (h : ∀ j, (A j).toContinuousLinearMap.det = 1) (start j : ℕ) :
    (factors A start j).det = 1 := by
  rw [factors, ofPairOp_det, h]

theorem inward_det (h : ∀ j, (A j).toContinuousLinearMap.det = 1)
    (outer inner j : ℕ) : (inward A outer inner j).det = 1 := by
  unfold inward
  split
  · exact factors_det h _ _
  · exact reversed_det (factors_det h _) _ _


theorem factors_move (A : ℕ → Transfer) (start k : ℕ) (v : Pair) :
    asPair.symm (move A start (start+k) v) = segment (factors A start) 0 k (asPair.symm v) := by
  induction k with
  | zero => rw [Nat.add_zero, move_self, segment_zero]; rfl
  | succ k ih =>
    rw [Nat.add_succ, move_succ, segment_succ, zero_add]
    change _ = factors A start k (segment (factors A start) 0 k (asPair.symm v))
    rw [← ih, factors, ofPairOp_apply, ContinuousLinearEquiv.apply_symm_apply]
    rfl

/-- The trial table uses the identical product which defined the line,
including when the band is visited in reverse. -/
theorem move_extend (h : ∀ j, (A j).toContinuousLinearMap.det = 1)
    (v : Pair) (hr : r ∈ Set.uIcc inner outer) :
    ∃ k ≤ spanLength outer inner, asPair.symm (move A inner r v) =
      Directions.extend (inward A outer inner) (spanLength outer inner) (asPair.symm v) k := by
  rw [Set.mem_uIcc] at hr
  by_cases ho : outer ≤ inner
  · rw [inward, ite_eq_left ho, spanLength, max_eq_right ho, min_eq_left ho]
    refine ⟨r-outer, by omega, ?_⟩
    let z := fun i => asPair.symm (move A inner (outer+i) v)
    have hz : ∀ i < inner-outer, factors A outer i (z i) = z (i+1) := by
      intro i _
      rw [factors, ofPairOp_apply]
      dsimp only [z]
      rw [ContinuousLinearEquiv.apply_symm_apply, Nat.add_succ, move_succ]
      rfl
    have hx : z (inner-outer) = asPair.symm v := by
      dsimp only [z]
      rw [Nat.add_sub_of_le ho, move_self]
    rw [← extend_unique (factors_det h outer) hz hx (show r-outer ≤ inner-outer by omega)]
    simp only [z, Nat.add_sub_of_le (show outer ≤ r by omega)]
  · have hio := (not_le.mp ho).le
    rw [inward, ite_eq_right ho, spanLength, max_eq_left hio, min_eq_right hio]
    refine ⟨outer-inner-(r-inner), by omega, ?_⟩
    rw [extend_reversed _ (show r-inner ≤ outer-inner by omega), ← factors_move,
      Nat.add_sub_of_le (show inner ≤ r by omega)]


/-- Matrix at whose image the corrected external coordinate is constrained. -/
def bandProduct (A : ℕ → Transfer) (outer inner : ℕ) : Op :=
  segment (inward A outer inner) 0 (spanLength outer inner)

@[simp] theorem bandProduct_empty (A : ℕ → Transfer) (inner : ℕ) :
    bandProduct A inner inner = 1 := by simp [bandProduct, spanLength]

theorem bandProduct_det (h : ∀ j, (A j).toContinuousLinearMap.det = 1)
    (outer inner : ℕ) : (bandProduct A outer inner).det = 1 :=
  segment_det_one (inward_det h outer inner) _ _

/-- Turn the normalized prefix estimate into a bound at a specified
physical time stamp. Only a factor two is lost by changing norms. -/
theorem move_le_of_line {B : ℝ} {e : Plane} {v : Pair}
    (hd : ∀ j, (A j).toContinuousLinearMap.det = 1) (hB : 0 ≤ B)
    (hb : ∀ k ≤ spanLength outer inner, ∀ z ∈ line (bandProduct A outer inner) e,
      ‖backwards (inward A outer inner) k (spanLength outer inner - k) z‖ ≤ B * ‖z‖)
    (hv : asPair.symm v ∈ line (bandProduct A outer inner) e)
    (hr : r ∈ Set.uIcc inner outer) : ‖move A inner r v‖ ≤ (2*B) * ‖v‖ := by
  obtain ⟨k, hk, h⟩ := move_extend hd v hr
  have hx := asPair_bound (asPair.symm (move A inner r v))
  rw [ContinuousLinearEquiv.apply_symm_apply, h] at hx
  exact hx.trans ((hb k hk _ hv).trans ((mul_le_mul_of_nonneg_left (asPair_symm_bound v) hB).trans_eq
    (by ring)))


/-- Concrete nonempty and empty bands, both travel directions, with a
specified total perturbation, reference subproduct bound and rank-one gap. -/
theorem move_band_bound {K c ξ ε : ℝ} {g : ℕ → ℝ} {F : ℕ → Op}
    {e : Plane} {v : Pair}
    (he : ‖e‖ = 1) (hK : 0 ≤ K) (hc : 0 < c) (hc' : c ≤ 2)
    (hg : ∀ j, 1 ≤ g j) (hd : ∀ j, (A j).toContinuousLinearMap.det = 1)
    (hF : ∀ i j, i + j ≤ spanLength outer inner → ‖segment (scaled F g) i j‖ ≤ K)
    (hξ : ∑ j ∈ range (spanLength outer inner), ‖inward A outer inner j - F j‖ ≤ ξ)
    (hgap : spanLength outer inner ≠ 0 →
      c ≤ ‖segment (scaled F g) 0 (spanLength outer inner)‖ ∧
      ‖defect (segment (scaled F g) 0 (spanLength outer inner)) e‖ ≤ ε)
    (hε : 0 ≤ ε) (hs : ε + 2 * (K * (Real.exp (K * ξ) - 1)) ≤ c / 2)
    (hv : asPair.symm v ∈ line (bandProduct A outer inner) e)
    (hr : r ∈ Set.uIcc inner outer) :
    ‖move A inner r v‖ ≤ (2 * (2 * (K * Real.exp (K * ξ)) / c)) * ‖v‖ := by
  have h := band_bound he hK hc hc' hg (inward_det hd outer inner) hF hξ hgap hε hs
  exact move_le_of_line hd (by positivity)
    (fun k hk z hz => ((h.2.2.2 k hk).2 z hz).2) hv hr


/-- A common bound over a family with varying numbers of steps. -/
theorem eventually_move_bound {ι : Type*} {l : Filter ι}
    {A : ι → ℕ → Transfer} {o p : ι → ℕ} {e : ι → Plane}
    {F : ι → ℕ → Op} {g : ι → ℕ → ℝ} {err gap : ι → ℝ}
    {K c : ℝ} (hK : 0 ≤ K) (hc : 0 < c) (hc' : c ≤ 2)
    (he : ∀ᶠ i in l, ‖e i‖ = 1)
    (hg : ∀ᶠ i in l, ∀ j, 1 ≤ g i j)
    (hd : ∀ᶠ i in l, ∀ j, (A i j).toContinuousLinearMap.det = 1)
    (hF : ∀ᶠ i in l, ∀ r k, r + k ≤ spanLength (o i) (p i) →
      ‖segment (scaled (F i) (g i)) r k‖ ≤ K)
    (herr : Tendsto err l (𝓝 0)) (hgap : Tendsto gap l (𝓝 0))
    (hξ : ∀ᶠ i in l, ∑ j ∈ range (spanLength (o i) (p i)),
      ‖inward (A i) (o i) (p i) j - F i j‖ ≤ err i)
    (hε : ∀ᶠ i in l, spanLength (o i) (p i) ≠ 0 →
      c ≤ ‖segment (scaled (F i) (g i)) 0 (spanLength (o i) (p i))‖ ∧
      ‖defect (segment (scaled (F i) (g i)) 0 (spanLength (o i) (p i))) (e i)‖ ≤ gap i) :
    ∀ᶠ i in l, ∀ v : Pair, asPair.symm v ∈ line (bandProduct (A i) (o i) (p i)) (e i) →
      ∀ r ∈ Set.uIcc (p i) (o i),
        ‖move (A i) (p i) r v‖ ≤ (2 * (2 * (K+1) / c)) * ‖v‖ := by
  have hb := uniform_bands (b := fun i => inward (A i) (o i) (p i))
    (m := fun i => spanLength (o i) (p i)) hK hc hc' he hg
    (hd.mono fun i hi => inward_det hi _ _) hF herr hgap hξ hε
  filter_upwards [hd, hb.2.2] with i hi h
  intro v hv r hr
  exact move_le_of_line hi (by positivity) h hv hr


/-- The scalar projection for a physical phase pair. The factor `1/2` keeps
its operator norm at most one in the maximum norm without changing the line. -/
def normal (P : Op) (e : Plane) : Pair →L[ℝ] ℝ :=
  (1 / 2 : ℝ) • (perp P e).comp asPair.symm.toContinuousLinearMap

theorem normal_apply (P : Op) (e : Plane) (v : Pair) :
    normal P e v = (1 / 2 : ℝ) * perp P e (asPair.symm v) := rfl

theorem normal_le {P : Op} {e : Plane} (hp : P.det = 1) (he : ‖e‖ = 1) (v : Pair) :
    ‖normal P e v‖ ≤ ‖v‖ := by
  have h := (perp P e).le_opNorm (asPair.symm v)
  rw [norm_perp (pull_ne_zero hp he), one_mul] at h
  rw [normal_apply, norm_mul, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
  linarith [h.trans (asPair_symm_bound v)]

theorem normal_zero {P : Op} {e : Plane} (hp : P.det = 1) (he : ‖e‖ = 1) (v : Pair) :
    normal P e v = 0 ↔ asPair.symm v ∈ line P e := by
  rw [normal_apply, mem_line_iff_perp (pull_ne_zero hp he)]
  norm_num


section TrialContinuity

variable {X : Type*} [TopologicalSpace X] {U : Set X} {B : X → ℕ → Transfer}

theorem inward_continuous
    (hc : ∀ j, Continuous fun x => (B x j).toContinuousLinearMap)
    (o p j : ℕ) : Continuous fun x => inward (B x) o p j := by
  have hf : ∀ m k : ℕ, Continuous fun x => factors (B x) m k :=
    fun m k => ofPairOp.continuous.comp (hc (m+k))
  by_cases h : o ≤ p
  · simp only [inward, ite_eq_left h]
    exact hf o j
  · simp only [inward, ite_eq_right h]
    exact continuous_reversed (B := fun x => factors (B x) p) (hf p) _ _

theorem band_normal_continuousOn
    (hc : ∀ j, ContinuousOn (fun x => (B x j).toContinuousLinearMap) U)
    (hd : ∀ x ∈ U, ∀ j, (B x j).toContinuousLinearMap.det = 1)
    {e : Plane} (he : ‖e‖ = 1) (o p : ℕ) :
    ContinuousOn (fun x => normal (bandProduct (B x) o p) e) U := by
  apply continuousOn_iff_continuous_domRestrict.mpr
  have h : Continuous (fun x : U => perp (bandProduct (B x.val) o p) e) :=
    continuous_boundary (B := fun x : U => inward (B x.val) o p)
      (inward_continuous (B := fun x : U => B x.val) (fun j => (hc j).domRestrict) o p)
      (fun x j => inward_det (hd x.val x.property) _ _ j)
      continuous_const (fun _ => he) _
  have hg : Continuous (fun _ : U => asPair.symm.toContinuousLinearMap) := continuous_const
  exact (continuous_const (y := (1/2 : ℝ))).smul (h.clm_comp hg)

end TrialContinuity


variable {N : ℕ} {w : ℕ → ℕ}

/-- At a switch endpoint one reads the relevant band from the side of
that endpoint. This rule also gives the empty band at the global start. -/
def outerStamp (K : ℕ) (s : Node N w) (i : Mode N) : ℕ :=
  if index s = 0 then offset w (4*(i.val.1-K))
  else offset w (4*min N (i.val.1+K+1))

theorem anchor_stamp (K : ℕ) {s : Node N w} {i : Mode N}
    (hi : i.val ∉ activeAt (edge s)) : outerStamp K (anchor s i) i = bandEnd K s i := by
  by_cases hp : edge s < introEdge i.val
  · rw [bandEnd, ite_eq_left hp, outerStamp, ite_eq_left (anchor_past hp).2]
  · rw [mem_active_iff] at hi
    have hf : removeEdge i.val < edge s := by omega
    have hne : index (anchor s i) ≠ 0 := by
      rw [(anchor_future hf).2]
      exact (length_pos ..).ne'
    rw [bandEnd, ite_eq_right hp, outerStamp, ite_eq_right hne]

/-- A boundary row to use in the active linear solve. -/
def boundaryRow (K : ℕ) (T : ℕ → Mode N → Transfer)
    (s : Node N w) (i : Mode N) (e : Plane) : Pair →L[ℝ] ℝ :=
  normal (bandProduct (fun r => T r i) (outerStamp K s i) (stamp s)) e


/-- Each corrected external endpoint belongs to its selected line. -/
def Selected (K : ℕ) (T : ℕ → Mode N → Transfer) (e : Node N w → Mode N → Plane)
    (c : Table N w Pair) : Prop :=
  ∀ s, Endpoint s → ∀ i : Mode N, i.val ∈ activeAt (edge s) →
    i.val ∉ supportAt (chart s) → boundaryRow K T s i (e s i) (c s i) = 0

/-- A uniform line bound, stated in the maximum norm of the trial table. -/
def BandCost (K : ℕ) (T : ℕ → Mode N → Transfer) (e : Node N w → Mode N → Plane)
    (M : ℝ) : Prop :=
  ∀ s, Endpoint s → ∀ i : Mode N, i.val ∈ activeAt (edge s) →
    i.val ∉ supportAt (chart s) → ∀ v : Pair,
    asPair.symm v ∈ line (bandProduct (fun k => T k i) (outerStamp K s i) (stamp s)) (e s i) →
    ∀ r ∈ Set.uIcc (stamp s) (outerStamp K s i),
      ‖move (fun k => T k i) (stamp s) r v‖ ≤ M * ‖v‖


/-- Every trial vector in the near region is bounded using the corrected
endpoint and the product that was used to impose its boundary equation. -/
theorem nearBand [Kirchhoff.Cascade.Growth] {D : Data N w Pair} {K J : ℕ} {κ M : ℝ}
    {T : ℕ → Mode N → Transfer} {e : Node N w → Mode N → Plane} {c : Table N w Pair}
    (hJ : 3 ≤ J) (hκ : 0 ≤ κ) (hα : 0 ≤ D.α) (hM : 0 ≤ M)
    (hδ : D.δ = δ κ J) (hw : ∀ m, H J (m / 4) ≤ (w m : ℝ))
    (href : D.EndpointBounds) (hc : ActiveBounds D c)
    (hd : ∀ j i, (T j i).toContinuousLinearMap.det = 1)
    (he : ∀ s i, ‖e s i‖ = 1)
    (hs : Selected K T e c) (hb : BandCost K T e M) :
    ∀ s, ∀ i : Mode N, i.val ∉ activeAt (edge s) →
      ∀ r ∈ Set.uIcc (stamp (anchor s i)) (bandEnd K s i),
      ‖move (fun k => T k i) (stamp (anchor s i)) r (c (anchor s i) i)‖ ≤
        2 * M * Real.exp (-D.α * H J i.val.1 / 2) := by
  intro s i hi r hr
  obtain ⟨hend, hex⟩ := anchor_external hi
  have ha := anchor_mem s i
  have ho : i.val ≠ omitted (anchor s i) := by
    intro h
    exact hex (by simp [support_chart, h])
  have hc' := Residual.corrected_external hJ hκ hα hδ hw href hend ha hex
    (hc.error _ _ ha ho)
  have hmem := (normal_zero (bandProduct_det (A := fun k => T k i)
    (fun j => hd j i) (outerStamp K (anchor s i) i) (stamp (anchor s i)))
    (he (anchor s i) i) (c (anchor s i) i)).mp (hs _ hend i ha hex)
  rw [← anchor_stamp K hi] at hr
  refine (hb _ hend i ha hex _ hmem r hr).trans ?_
  exact (mul_le_mul_of_nonneg_left hc' hM).trans_eq (by ring)


/-- Quantitative control of the scalar boundary row by the direction
error, in the phase-pair norm used in the finite matching matrix. -/
theorem normal_close {P : Op} {e : Plane} (hp : P.det = 1) (he : ‖e‖ = 1) :
    ‖normal P e - normal 1 e‖ ≤ 2 * ‖axis P e - e‖ := by
  have hb : ‖perp P e - perp 1 e‖ ≤ 2 * ‖axis P e - e‖ := by
    have h := perp_error he (pull_ne_zero hp he)
    simpa only [perp, (empty_band he).2.1, he, inv_one, one_smul] using h
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  change ‖normal P e v - normal 1 e v‖ ≤ _
  rw [normal_apply, normal_apply, ← mul_sub, norm_mul,
    Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
  have hv := (perp P e - perp 1 e).le_opNorm (asPair.symm v)
  exact (mul_le_mul_of_nonneg_left
    (hv.trans (mul_le_mul hb (asPair_symm_bound v) (norm_nonneg _) (by positivity)))
    (by norm_num : (0:ℝ) ≤ 1/2)).trans_eq (by ring)

end Kirchhoff.Cascade.Trial
