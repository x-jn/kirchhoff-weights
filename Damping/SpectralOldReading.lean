module

public import Damping.SpectralOldDistance
public import Unified.TrialBridge

@[expose] public section

/-!
# Old observations from the actual signed trial box

Only the three prescribed families of centres are inspected. The old
packet has been enlarged by zero. Its suppressed velocity is restored
in the model point and removed again by the marked chart.
-/

noncomputable section
namespace Kirchhoff.Unified.Stage.Restore.Clock.PacketSystem

open MeasureTheory Set Cascade Cascade.EdgeTypes Weights.Cluster Weights.Inverse
open Damping.Waits (cutoff)

variable {σ σ₀ : Type} {p p₀ M N k i : ℕ} [NeZero p] [NeZero p₀]

def activeSet (c : Clock σ p N) (i : ℕ) : Finset (support N) :=
  Finset.univ.filter fun j => j.val ∈ activeAt (c.owner i)

section
variable {c : Clock σ p N} {D : support N → Param} {r : support N → ℝ}
  {ν : ∀ j, Measure (Band (D j) (r j))} [∀ j, IsProbabilityMeasure (ν j)]
  (g : c.PacketSystem D r ν) (z : c.Path) (κ : ℕ → Packets D r → ℝ)

omit [NeZero p] in
@[simp] theorem mem_activeSet {j : support N} : j ∈ activeSet c i ↔
    j.val ∈ activeAt (c.owner i) := by simp [activeSet]

omit [NeZero p] in
theorem card_activeSet (c : Clock σ p N) (i : ℕ) : (activeSet c i).card ≤ 3 := by
  let f : support N ↪ Label := ⟨Subtype.val,Subtype.val_injective⟩
  have hs : (activeSet c i).map f ⊆ activeAt (c.owner i) := by
    intro j hj
    obtain ⟨q,hq,rfl⟩ := Finset.mem_map.mp hj
    exact mem_activeSet.mp hq
  rw [← Finset.card_map (f := f)]
  exact (Finset.card_le_card hs).trans (by rw [Cascade.active_card]; split <;> decide)

def pointAt (j : Label) (i : ℕ) : Pair :=
  if hj : j ∈ support N then g.point z κ i ⟨j,hj⟩ else 0

theorem pointAt_mem (j : support N) (i : ℕ) :
    g.pointAt z κ j.val i = g.point z κ i j := dite_eq_left j.property

theorem pointAt_off (j : Label) (hj : j ∉ support N) (i : ℕ) :
    g.pointAt z κ j i = 0 := dite_eq_right hj

theorem pointAt_other (hi : i ≤ c.N) {j : Label} (hj : j ≠ c.omitted i) :
    g.pointAt z κ j i = c.read i j z := by
  by_cases hm : j ∈ support N
  · have hn : (⟨_,hm⟩ : support N) ≠ c.marked g.start i := by
      intro he
      exact hj ((congrArg Subtype.val he).trans (c.marked_val g.start hi))
    have ha := congrFun (g.trimmed z κ hi) ⟨_,hm⟩
    rw [replaceV,ite_eq_right hn] at ha
    rw [pointAt,dite_eq_left hm]
    exact ha
  rw [pointAt_off _ _ _ _ hm,c.read_off i hm]
  rfl

theorem pointAt_update (h : (c.packetPath z κ).Agreement g.elastic g.damping g.time
    (c.marked g.start) g.θ c.N)
    (hi : i ≤ c.N) :
    c.energyAt z i = Damping.Extension.update (c.energyAt z 0) (g.cost z κ) i := by
  induction i with
  | zero => exact (Damping.Extension.update_zero ..).symm
  | succ i ih =>
    rw [Damping.Extension.update_succ,← ih (Nat.le_of_succ_le hi)]
    exact eq_sub_of_add_eq (h.budget _ hi)

end

variable {c : Clock σ p (M+1)} {c₀ : Clock σ₀ p₀ M}
    {b R α μ A J E : ℝ} {V : ℕ → ℝ}
    {Y : c.State} {Z : c.SideValues} {T : Energy c.N}
    {X : Label → ℕ → Pair}

theorem trial_active (hr : Ready b R α V c.short c.long k) (hJ : 0 ≤ J)
    (hY : ∀ e : Fin (M+1), e.val < M → ∀ u j,
      Y e u j = X (c.label e u j) (c.stamp e u))
    (t : (c.trial b R α μ A J E V k Y Z T).box)
    (hi : i < c.center M) {l : Label} (hl : l ∈ activeAt (c.owner i))
    (hn : l ≠ c.omitted i) : ‖c.read i l t.val - X l i‖ ≤ J * c.trialWeight b R α V k i := by
  have ht := hi.trans_le (c.strict.monotone (Nat.le_succ M))
  obtain ⟨e,u,v,rfl,hv⟩ := c.locate ht
  have he : e.val < M := c.strict.lt_iff_lt.mp ((c.stamp_mem e u).1.trans_lt hi)
  rw [c.owner_eq (c.stamp_mem e u).1 (c.stamp_lt hv)] at hl
  obtain ⟨j,rfl⟩ := c.label_covers e u hl hn
  rw [c.read_active (c.matches_box c.trial_anchored t),← hY _ he,mul_comm J]
  have hs := t.property.1 e u j
  change ‖t.val.1 e u j - Y e u j‖ ≤
    width c.m I α (c.trialScale b R α V k) e u.val j * J at hs
  exact hs.trans (mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_right (hr.weight_pos ..).le
      (Cascade.UniformInverse.Profile.weight_le hr.alpha.le _ _ _)) hJ)

theorem trial_passive (hZ : ∀ d : c.Slot, ∀ u : d.Local c.N, d.index u < c.center M →
      Z d u = X (c.slotLabel d) (d.index u))
    (t : (c.trial b R α μ A J E V k Y Z T).box)
    (hi : i < c.center M) {l : Label} (hl : l ∈ support (M+1))
    (hn : l ∉ activeAt (c.owner i)) :
    ‖c.read i l t.val‖ ≤ cutoff α c.short l.1 ∧
    ‖c.read i l t.val - X l i‖ ≤
      Real.sqrt (cutoff α c.short l.1) * c.trialWeight b R α V k i := by
  have ht := hi.trans_le (c.strict.monotone (Nat.le_succ M))
  obtain ⟨e,u,v,rfl,hv⟩ := c.locate ht
  rw [c.owner_eq (c.stamp_mem e u).1 (c.stamp_lt hv)] at hn
  obtain ⟨d,w,_,rfl,hu,_⟩ := c.passive_step hl e u v hv hn
  rw [← hu] at hi ⊢
  rw [c.read_passive (c.matches_box c.trial_anchored t),← hZ d w hi]
  exact ⟨t.property.2.2.1.1 d w,t.property.2.2.1.2.1 d w⟩

theorem trial_level {z₀ : c₀.Path} (hT : ∀ u : Fin (c.N+1), u.val ≤ c.center M → T u = c₀.energyAt z₀ u.val)
    (t : (c.trial b R α μ A J E V k Y Z T).box)
    (hi : i < c.center M) :
    |c₀.energyAt z₀ i - c.energyAt t.val i| ≤
      energyCap b A μ * c.trialWeight b R α V k i := by
  have hn : i < c.N := hi.trans_le (c.strict.monotone (Nat.le_succ M))
  let u : Fin (c.N+1) := ⟨i,hn.trans (Nat.lt_succ_self _)⟩
  have ht := t.property.2.2.2.1 u
  change ‖t.val.2.2 u - T u‖ ≤ energyCap b A μ * c.trialWeight b R α V k i at ht
  rw [hT _ hi.le,Real.norm_eq_abs] at ht
  rw [abs_sub_comm,c.energyAt_eq t.val hn.le]
  exact ht

theorem trial_reading {D : support M → Param} {r : support M → ℝ}
    {ν : ∀ j, Measure (Band (D j) (r j))} [∀ j, IsProbabilityMeasure (ν j)]
    {g : c₀.PacketSystem D r ν} {z₀ : c₀.Path} {κ₀ : ℕ → Packets D r → ℝ}
    (h : RetainedClock c₀ c)
    (hr : Ready b R α V c.short c.long k) (hJ : 0 ≤ J)
    (hY : ∀ e : Fin (M+1), e.val < M → ∀ u j,
      Y e u j = g.pointAt z₀ κ₀ (c.label e u j) (c.stamp e u))
    (hZ : ∀ d : c.Slot, ∀ u : d.Local c.N, d.index u < c.center M →
      Z d u = g.pointAt z₀ κ₀ (c.slotLabel d) (d.index u))
    (hT : ∀ u : Fin (c.N+1), u.val ≤ c.center M → T u = c₀.energyAt z₀ u.val)
    (t : (c.trial b R α μ A J E V k Y Z T).box)
    (hi : i < c₀.N)
    (hp : ∀ j : support M, j.val ∉ activeAt (c₀.owner i) →
      ‖c₀.read i j.val z₀‖ ≤ cutoff α c₀.short j.val.1) :
    Reading c₀ c (activeSet c i) α (energyCap b A μ) J
      (c.trialWeight b R α V k i) z₀ t.val i := by
  have hs : i < c.center M := hi.trans_eq (h.center le_rfl)
  have he : c₀.omitted i = c.omitted i := by rw [omitted,omitted,h.mark hi.le]
  have hk : c.omitted i ∈ activeAt (c.owner i) := by
    have hn := hi.trans_le h.le
    rw [← c.marked_val (show 0 < c.N from (Nat.zero_le _).trans_lt hn) hn.le]
    exact c.marked_active _ hn
  refine ⟨trial_level hT t hs,?_,?_,?_,?_⟩
  · intro j hj
    by_cases hn : j.val = c.omitted i
    · rw [hn,← he,omitted,c₀.read_low,h.mark hi.le,c.read_low]
      change ‖(0 : Pair) - 0‖ ≤ _
      rw [sub_zero,norm_zero]
      exact mul_nonneg hJ (hr.weight_pos ..).le
    rw [norm_sub_rev,← g.pointAt_other z₀ κ₀ hi.le (by rwa [he] : j.val ≠ c₀.omitted i)]
    exact trial_active hr hJ hY t hs (mem_activeSet.mp hj) hn
  · intro j hj
    by_cases hn : j.val ∈ support M
    · rw [← h.short]
      apply hp ⟨_,hn⟩
      rw [h.owner hi]
      exact fun ha => (Finset.mem_compl.mp hj) (mem_activeSet.mpr ha)
    rw [c₀.read_off _ hn]
    change ‖(0 : Pair)‖ ≤ _
    rw [norm_zero]
    exact (cutoff_pos ..).le
  · intro j hj
    exact (trial_passive hZ t hs j.property
      (fun ha => (Finset.mem_compl.mp hj) (mem_activeSet.mpr ha))).1
  intro j hj
  have hn : j.val ∉ activeAt (c.owner i) :=
    fun ha => (Finset.mem_compl.mp hj) (mem_activeSet.mpr ha)
  have hn' : j.val ≠ c₀.omitted i := fun h' => hn ((h'.trans he).symm ▸ hk)
  rw [norm_sub_rev,← g.pointAt_other z₀ κ₀ hi.le hn']
  exact (trial_passive hZ t hs j.property hn).2

end Kirchhoff.Unified.Stage.Restore.Clock.PacketSystem

