module

public import Kirchhoff.Cascade.TrialBandReference
public import Kirchhoff.Cascade.TrialItinerary
public import Kirchhoff.Cascade.TrialReferenceArc

@[expose] public section

/-!
# Reference and trial crossings on the same return branch

The reference coordinates need not form a joined trial table. The local
coordinate segment from the reference input to the trial input suffices
to compare the two section times.
-/

noncomputable section

namespace Kirchhoff.Cascade.TrialArc.Branches

open Trial Modal ReturnResidual Set Factors

variable {N P : ℕ} {w : ℕ → ℕ} [NeZero P]
  {β E a f g D m v r R : ℝ} {b : Values P} {d : Data N w Pair}
  {B : Branches N w}

/-- Safety in the same local branch, throughout the segment used to
compare the trial input to the reference input at one step. -/
structure ValidSegment (B : Branches N w) (β E a f g D m r : ℝ)
    (b : Values P) (d : Data N w Pair) : Prop where
  switch : ∀ s t, ∀ h : Step s t, ∀ hs : edge s % 2 = 0, ∀ x ∈ d.box,
    ∀ q ∈ segment ℝ (switchCoords d.ref s hs) (switchCoords x s hs),
      Safe (B.switch s t h hs) (switchParams β E a f g b s, q) D m r
  planar : ∀ s t, ∀ h : Step s t, ∀ hs : edge s % 2 ≠ 0, ∀ x ∈ d.box,
    ∀ q ∈ segment ℝ (planarCoords d.ref s hs) (planarCoords x s hs),
      Safe (B.planar s t h hs) (planarParams β E a f g b s, q) D m r

private theorem segment_interval {ι : Type*} [Fintype ι] [DecidableEq ι] {o k : ι}
    {c : Mark.Branch o k} {p : ReturnResidual.Parameters ι} {x y : Mark.Coords o} {t : ℝ}
    (h : ∀ q ∈ segment ℝ x y, Safe c (p,q) D m r) (hv : v ≤ c.speed) (hR : R ≤ r)
    (ht : t ∈ Ioo (c.time (p,y) - R) (c.time (p,y) + R)) :
    ∃ lo hi, Icc lo hi ⊆ Icc 0 D ∧ t ∈ Icc lo hi ∧ c.time (p,x) ∈ Icc lo hi ∧
      ∀ z ∈ Icc lo hi, v ≤ (Mark.arc (p,x) z).2 k := by
  have hs : ∀ z ∈ segment ℝ (p,x) (p,y), Safe c z D m r := by
    rintro _ ⟨u, w, hu, hw, huw, rfl⟩
    change Safe c (u • p + w • p, u • x + w • y) D m r
    rw [← add_smul, huw, one_smul]
    exact h _ ⟨u,w,hu,hw,huw,rfl⟩
  have ht' := Icc_subset_Icc (sub_le_sub_left hR (c.time (p,y))) (add_le_add_right hR _)
    (Ioo_subset_Icc_self ht)
  obtain ⟨lo, hi, hwin, hq, hp, hw⟩ := reference_interval c _ _ hs ht'
  exact ⟨lo, hi, hwin, hq, hp, fun z hz =>
    hv.trans (c.speed_lt _ (h x (left_mem_segment ..)).source _ (hw hz)).le⟩

/-- Select the same switch or planar branch at the reference table and
at the trial table. A component of its time window contains both hits. -/
theorem Valid.bracket (h : B.Valid β E a f g D m v r b d)
    (hs : B.ValidSegment β E a f g D m r b d) (hne : d.box.Nonempty) (hR : R ≤ r) :
    Far.Bracket β E a D v R (Ω a f g b) d (B.time β E a f g b)
      (B.time β E a f g b d.ref) := by
  constructor
  · intro s t st
    obtain ⟨x, hx⟩ := hne
    by_cases he : edge s % 2 = 0
    · have hc := hs.switch s t st he x hx _ (left_mem_segment ..)
      rw [B.time_switch β E a f g b st he, ← switch_target st he]
      change (reorder (switchEquiv s he)
        (ideal β E d.ref s (idealRates a (Ω a f g b) s) _)).1 (switchOmission t) = 0
      rw [switch_ideal_all]
      exact (B.switch s t st he).height_zero hc.source
    · have hc := hs.planar s t st he x hx _ (left_mem_segment ..)
      rw [B.time_planar β E a f g b st he, ← planar_target st he]
      change (reorder (planarEquiv s he)
        (ideal β E d.ref s (idealRates a (Ω a f g b) s) _)).1 0 = 0
      rw [planar_ideal_all]
      exact (B.planar s t st he).height_zero hc.source
  · intro x hx s t st q hq
    by_cases he : edge s % 2 = 0
    · rw [B.time_switch β E a f g b st he] at hq ⊢
      obtain ⟨lo, hi, hw, hqt, ht, hv⟩ := segment_interval
        (hs.switch s t st he x hx) (h.switch s t st he).1 hR hq
      refine ⟨lo, hi, hw, hqt, ht, ?_⟩
      intro z hz
      rw [← switch_target st he]
      change v ≤ (reorder (switchEquiv s he)
        (ideal β E d.ref s (idealRates a (Ω a f g b) s) z)).2 (switchOmission t)
      rw [switch_ideal_all]
      exact hv z hz
    · rw [B.time_planar β E a f g b st he] at hq ⊢
      obtain ⟨lo, hi, hw, hqt, ht, hv⟩ := segment_interval
        (hs.planar s t st he x hx) (h.planar s t st he).1 hR hq
      refine ⟨lo, hi, hw, hqt, ht, ?_⟩
      intro z hz
      rw [← planar_target st he]
      change v ≤ (reorder (planarEquiv s he)
        (ideal β E d.ref s (idealRates a (Ω a f g b) s) z)).2 0
      rw [planar_ideal_all]
      exact hv z hz

end Kirchhoff.Cascade.TrialArc.Branches
