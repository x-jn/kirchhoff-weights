module

public import Unified.PacketArcOld
public import Unified.PacketArcSwap
public import Damping.SpectralOldEdge

@[expose] public section

/-!
# Extension by zero at a fixed active chart

The oscillation between distinct supports is priced by the energy
and passive terms of the distance alone. There is no dependence
on the active correction constant in this comparison.
-/

noncomputable section
namespace Kirchhoff.Unified.Arc.PacketFace

open Set MeasureTheory Cascade Weights.Cluster
open Weights.Cluster.Extension (law base lift)
open Damping.Arcs (ceiling Hit boost)
open Stage.Restore (support)
open scoped Classical

variable {M N : ℕ} {A : Finset Label}
    {D : Label → Param} {r : Label → ℝ}
    (ν : ∀ j, Measure (Band (D j) (r j))) [∀ j, IsProbabilityMeasure (ν j)]
    (p : Packets D r)
    {H T τ u σ m β θ s t W E δ η q : ℝ} {i l : A}
    {Z : ℝ → Extension.Family (fun j => Band (D j) (r j)) (support M)}
    {Y : ℝ → Extension.Family (fun j => Band (D j) (r j)) (support N)}
    {L : support N → ℝ} {z : support M → Pair} {y : support N → Pair}
    {f : Extension.Family (fun j => Band (D j) (r j)) (support M)}
    {g : Extension.Family (fun j => Band (D j) (r j)) (support N)}
    {x : Modal.Mark.Chart ↥A}

local notation "I₀" => support M
local notation "I₁" => support N
local notation "κ₁" => (fun j : support N => tolerance (r j.val))

theorem hit_label
    (a : PacketFace A H T τ u σ m l (law ν I₀) β (fun j => p j.val) Z t) :
    let j := labelIndex a.included l
    Hit T τ u σ m (central (fun j : support M => p j.val) j).1
      (fun v => (central (Z v) j).1) (fun v => (central (Z v) j).2) t := by
  let j := labelIndex a.included l
  have h := a.hit
  rw [show byLabel (rate (fun j : support M => p j.val)) l.val = _ from
        byLabel_apply _ j,show byLabel (position Z) l.val = _ from byLabel_apply _ j,
      show byLabel (Weights.Cluster.velocity Z) l.val = _ from byLabel_apply _ j] at h
  exact h

set_option maxHeartbeats 600000 in
theorem extension_close
    (a : PacketFace A (ceiling H) T τ u σ m l (law ν I₀) β (fun j => p j.val) Z t)
    (b : PacketFace A (ceiling H) T τ u σ m l (law ν I₁) β (fun j => p j.val) Y s)
    (hIJ : I₀ ⊆ I₁)
    (hp : Weights.Cluster.Profile (law ν I₁) β H T (excess L) (fun j => p j.val))
    (hk : ParameterScale (law ν I₁) H q (fun j => p j.val) L)
    (hZ : Z 0 = assemble z f) (hY : Y 0 = assemble y g)
    (hz : central (Z 0) = z) (hy : central (Y 0) = y)
    (he : energy (law ν I₀) β z f ≤ H) (hu : energy (law ν I₁) β y g ≤ H)
    (hf : ∀ j : support M, ‖f j‖ ≤ tolerance (r j.val))
    (hg : ∀ j : support N, ‖g j‖ ≤ tolerance (r j.val))
    (hf' : boost H T * (ceiling H * (4 * initialBudget L κ₁ (base I₀ I₁ z))) ≤ 1)
    (hg' : boost H T * (ceiling H * (4 * initialBudget L κ₁ y)) ≤ 1)
    (hx : ChartAt (labelIndex a.included i) i (labelIndex a.included)
      (replaceV (labelIndex a.included i) z 0) x)
    (hx' : ChartAt (labelIndex b.included i) i (labelIndex b.included)
      (replaceV (labelIndex b.included i) y 0) x)
    (hθ : θ^2 = 1) (hδ : 0 < δ)
    (hz' : δ ≤ θ * ((z (labelIndex a.included i)).2 +
      meanV (law ν I₀) (labelIndex a.included i) f))
    (hy' : 0 ≤ θ * ((y (labelIndex b.included i)).2 +
      meanV (law ν I₁) (labelIndex b.included i) g))
    (hρ : |(central p l.val).1| ≤ η) (hc : A.card ≤ 3) (hw : 0 ≤ W)
    (hgap : Extension.gap ν I₀ I₁ (retained N A) L κ₁ β 0 z y f g ≤ (E+0+2)*W) :
    b.signal.Close a.signal (oldRate β H T δ η m E 0 * W) := by
  have heq (j : A) :
      replaceV (labelIndex b.included i) (base I₀ I₁ z) 0 (labelIndex b.included j) =
      replaceV (labelIndex a.included i) z 0 (labelIndex a.included j) := by
    have he : labelIndex b.included j = labelIndex b.included i ↔
        labelIndex a.included j = labelIndex a.included i :=
      ⟨fun h => Subtype.ext (congrArg (fun k : support N => k.val) h),
        fun h => Subtype.ext (congrArg (fun k : support M => k.val) h)⟩
    have hu := Extension.base_in z (labelIndex b.included j) (a.included j.property)
    by_cases h : labelIndex b.included j = labelIndex b.included i
    · simp only [replaceV,ite_eq_left h,ite_eq_left (he.mp h),hu]
      rfl
    simp only [replaceV,ite_eq_right h,ite_eq_right (mt he.mpr h),hu]
    rfl
  have hmem (j : A) : labelIndex b.included j ∈ retained N A :=
    (mem_retained _).mpr j.property
  have ha (k : support N) (hk : k ∈ retained N A) :
      ‖replaceV (labelIndex b.included i) (base I₀ I₁ z) 0 k -
        replaceV (labelIndex b.included i) y 0 k‖ ≤ 0 := by
    obtain ⟨j,rfl⟩ := (labelIndex_section b.included (i := i)
      (low := labelIndex b.included i) rfl).cover k hk
    rw [heq]
    by_cases hj : j = i
    · subst j
      rw [hx.zero,hx'.zero,sub_self,norm_zero]
    rw [hx.read j hj,hx'.read j hj,sub_self,norm_zero]
  have hd := b.damping _ (hmem l)
  have hh := Extension.lift_close ν p (d := 0) (κ := κ₁)
    (q := centre D r l.val) hIJ a.solves b.solves hp hk hZ hY he hu (fun _ h => hf ⟨_,h⟩)
    hg hf' hg' (hmem i) (hmem l) (a.included i.property) (a.included l.property)
    ha hθ hδ hz' hy' hd hρ (hit_label ν p a) (hit_label ν p b)
    ((retained_card b.included).trans_le hc) hw hgap
  refine b.close a (fun _ => rfl) (fun _ => rfl) ?_ ?_
  · intro j
    have h := (le_add_of_nonneg_right (norm_nonneg _)).trans (hh.2.1 _ (hmem j))
    rw [Extension.base_in z (labelIndex b.included j) (a.included j.property)] at h
    rw [hy,hz,norm_sub_rev]
    exact h
  intro v hv
  rw [abs_sub_comm s,abs_sub_comm (rigidity _ _ Y v)]
  exact hh.1 v hv

end Kirchhoff.Unified.Arc.PacketFace
