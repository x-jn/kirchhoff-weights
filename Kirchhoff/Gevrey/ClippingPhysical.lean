module

public import Kirchhoff.Gevrey.ClippingErase
public import Kirchhoff.Gevrey.ShortFixed
public import Kirchhoff.Gevrey.FixedArcsMatches
public import Kirchhoff.Cascade.FarTransfer

@[expose] public section

/-!
# The capped map for the fixed-energy physical transfers

The passive one-step estimate comes from the actual short arc at fixed
energy. At a fixed point the active corrections cancel, independently of
any caps. Only passive slots touching their switch can fail to match.
-/

noncomputable section

namespace Kirchhoff.Cascade.Clipping

open Directions Trial Trial.ArcTable
open Gluing (slot)
open Gevrey.ShortFixed (Control)

variable {N K : ℕ} {w : ℕ → ℕ} {s t : Node N w} {i : Mode N}
    {D : Data N w Pair} {R : ℕ → ℝ} {χ b β E l u H F : ℝ} {ω : Mode N → ℝ} {σ : ℕ → ℝ}
    {time : Table N w Pair → Node N w → ℝ} {x : Table N w Pair}
    {g : Table N w Pair → Node N w → Mode N → ℕ → ℝ}
    {c : Table N w Pair → Table N w Pair} {e : Node N w → Mode N → Plane}

theorem valid_fixed_arc (hc : Control β E H u ω σ x s)
    {d : ℝ} (hd : d ∈ Set.Icc 0 u) :
    Far.Arc.Valid (β/2) β (ShortArcs.ceiling β E) H u β
      (⟨rates ω σ s, fixedInput β E x s, d⟩ : Far.Arc (Mode N)) :=
  ⟨hd.1, hd.2, hc.hb, hc.hbβ, hc.hρ, hc.he, (activeModes s)ᶜ, hc.hH, hc.hw⟩

theorem Slow.of_fixedControl (hβ : 0 < β)
    (hc : ∀ s t, Step s t → Control β E H u ω σ x s)
    (ht : ∀ s t, Step s t → time x s ∈ Set.Icc 0 u)
    (hF : ∀ s : Node N w, ∀ i : Mode N, i.val.1 < gen s → rates ω σ s i ≤ F)
    (hρ : ∀ s : Node N w, ∀ i : Mode N, i.val.1 < gen s → rates ω σ s i ≤ D.ρ (gen s) i.val)
    (hC : Far.Arc.slowConstant (β/2) β (ShortArcs.ceiling β E) H u F ≤ D.C) :
    Slow D (fixedTransfer β E ω σ time x) := by
  intro s t hst i hi v hv
  have ha := valid_fixed_arc (hc _ _ hst) (ht _ _ hst)
  have hn : 0 ≤ Far.Arc.slowConstant (β/2) β (ShortArcs.ceiling β E) H u F := by
    have hu := (ht _ _ hst).1.trans (ht _ _ hst).2
    have := Far.Arc.control_pos (β/2) β (ShortArcs.ceiling β E) H
    unfold Far.Arc.slowConstant
    positivity
  have hpos := (hc _ _ hst).hρ i
  have hr := hρ _ _ hi
  have hD := hn.trans hC
  rw [fixedTransfer_step _ _ _ _ _ _ hst, Data.slow]
  exact (ha.slow (half_pos hβ) i (hF _ _ hi) v).trans (mul_le_mul
    (mul_le_mul hC hr hpos.le hD) hv (norm_nonneg _) (mul_nonneg hD (hpos.le.trans hr)))

namespace RadialFixed

variable {T : Table N w Pair → ℕ → Mode N → Transfer}

theorem restrict_eq (h : RadialFixed R b K T g e c x)
    (s : Node N w) {A : Finset (Mode N)} (ha : ∀ i ∈ A, i.val ∈ activeAt (edge s)) :
    Gluing.restrict A (markMode s) (x s) = Gluing.restrict A (markMode s) (c x s) := by
  funext j
  unfold Gluing.restrict
  split
  · rename_i hj
    exact h.active (ha j hj.1)
  · rfl

/-- The physical slot equals the actual arc value for every retained
active coordinate. This holds before any unclipping. -/
theorem active_slot (h : RadialFixed R b K T g e c x) (hst : Step s t)
    {d : ℝ} (hc : FixedStepControl β E l u ω σ x (c x) s t d)
    (hi : i.val ∈ activeAt (edge s)) (hne : i ≠ markMode t) :
    slot (fixedArc β E ω σ x s d) i = x t i := by
  obtain ⟨A,ha,hlin,hfix⟩ := hc.correction
  refine Gluing.Correction.fixed_slot hlin ?_ ((ha i).mpr hi) hne
  have hat : ∀ i ∈ A.active, i.val ∈ activeAt (edge t) := by
    rw [← hst.1]
    exact fun i => (ha i).mp
  unfold Gluing.Correction.Fixed
  rw [h.restrict_eq s (fun i => (ha i).mp), h.restrict_eq t hat]
  exact hfix

theorem passive_slot
    (h : RadialFixed R b K (fixedTransfer β E ω σ time) g e c x)
    (hst : Step s t) (hi : i.val ∉ activeAt (edge s))
    (hs : stamp s ≠ stamp (anchor s i)) (ht : stamp t ≠ stamp (anchor s i)) :
    slot (fixedArc β E ω σ x s (time x s)) i = x t i := by
  have hp := h.passive hst hi hs ht
  rw [fixedTransfer_step β E ω σ time x hst i, Gluing.transferEquiv_apply] at hp
  rw [fixedArc, ← Gluing.transfer_push,
    Gevrey.ShortFixed.fixedInput_slot β E x s i (fun h => hi ((mem_activeModes _ _).mp h))]
  exact hp

theorem slow_slot
    (h : RadialFixed R b K (fixedTransfer β E ω σ time) g e c x)
    (hst : Step s t) (hi : i.val.1 < gen s) :
    slot (fixedArc β E ω σ x s (time x s)) i = x t i := by
  have hs := slow_after_anchor hi
  exact h.passive_slot hst (slow_inactive hi) hs.ne' (by rw [hst.stamp_eq]; omega)

theorem slot_mismatch
    (h : RadialFixed R b K (fixedTransfer β E ω σ time) g e c x) (hst : Step s t)
    (hc : FixedStepControl β E l u ω σ x (c x) s t (time x s))
    (hne : i ≠ markMode t) (hm : slot (fixedArc β E ω σ x s (time x s)) i ≠ x t i) :
    i.val ∉ activeAt (edge s) ∧ gen s ≤ i.val.1 ∧
      (stamp s = stamp (anchor s i) ∨ stamp t = stamp (anchor s i)) := by
  have hi : i.val ∉ activeAt (edge s) := fun ha => hm (h.active_slot hst hc ha hne)
  refine ⟨hi, le_of_not_gt (fun hslow => hm (h.slow_slot hst hslow)), ?_⟩
  by_contra! hn
  exact hm (h.passive_slot hst hi hn.1 hn.2)

end RadialFixed

theorem exists_fixedEnergy_capped (hb : 0 < b) (hne : D.box.Nonempty)
    (hR : ∀ j, 0 < D.R j)
    (ht : ∀ s t, Step s t → ContinuousOn (fun x => time x s) D.box)
    (hc : ContinuousOn c D.box)
    (hw : ∀ s i k, ContinuousOn (fun x => g x s i k) D.box)
    (hg : ∀ x ∈ D.box, ∀ s i k, 1 ≤ g x s i k)
    (ha : ∀ x ∈ D.box, ActiveBounds D (c x))
    (hs : ∀ x ∈ D.box,
      ClampedSelected χ b K (fixedTransfer β E ω σ time x) (g x) e (c x))
    (hp : ∀ x ∈ D.box, Slow D (fixedTransfer β E ω σ time x)) :
    ∃ x, CappedFixed D χ b K (fixedTransfer β E ω σ time) g e c x :=
  exists_cappedFixed hb hne hR hc (fixedTransfer_continuousOn β E _ _ ht)
    (fixedTransfer_symm_continuousOn β E _ _ ht) hw hg ha hs hp

end Kirchhoff.Cascade.Clipping
