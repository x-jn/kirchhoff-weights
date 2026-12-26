module

public import Unified.PacketArcAlternate
public import Unified.PacketArcInitial
public import Unified.PacketArcSwap
public import Weights.ClusterFlow

@[expose] public section

/-!
# The auxiliary flight over old packet data

Keep the energy, the passive input and the deviations of the old flight.
A new marked velocity is chosen from the energy equation after replacing
the active chart. The new trajectory hits the same transverse window.
-/

noncomputable section
namespace Kirchhoff.Unified.Arc.PacketFace

open Set MeasureTheory Cascade Weights.Cluster
open Damping.Arcs (ceiling Reference Radius boost)
open Stage.Restore (support)
open Stage.Restore.Clock.PacketSystem (offsetLimit)
open scoped Classical

variable {M : ℕ} {A : Finset Label} {D : support M → Param} {r : support M → ℝ}
  {ν : ∀ j, Measure (Band (D j) (r j))} [∀ j, IsProbabilityMeasure (ν j)]
  {H T τ u σ m β θ E E' δ ψ ρ s : ℝ} {i l : A}
  {Y : ℝ → Packets D r} {η : Label → ℝ}
  {x w : Modal.Mark.Chart ↥A} {y₀ v₀ : Label → ℝ → ℝ}
  {low : support M} {y : support M → Pair} {f : Packets D r} {L ε : support M → ℝ}

local notation "P₀" => Weights.Cluster.phase D r ρ

theorem auxiliary (b : PacketFace A (ceiling H) T τ u σ m l ν β P₀ Y s)
    (g : Weights.Cluster.Profile ν β H T (excess L) P₀)
    (hH : 2 ≤ H) (hL : ∀ j, 1 ≤ L j) (hunit : ∀ j ∈ retained M A, L j = 1)
    (hE' : E' ≤ H) (hf : f ∈ Candidate.Tube D r)
    (hs : boost H T * (ceiling H * (4 * initialBudget L (fun j => tolerance (r j)) y)) ≤ 1)
    (hc : A.card ≤ 3) (hρ : |ρ| ≤ 1)
    (hp : ∀ j ∈ A, |byLabel (rate P₀) j| ≤ H)
    (hd : ∀ j ∈ A, byLabel (drag P₀) j ∈ Icc 0 H)
    (hy : ∀ j ∉ retained M A, ‖y j‖ ≤ ε j)
    (he : ∀ j, tolerance (r j) ≤ ε j) (he' : ∀ j, ε j ≤ 1)
    (href : Reference A β H T E θ δ τ u σ m η y₀ v₀ i l w)
    (hr : Radius β E δ H T u m ψ) (hE : 0 ≤ E) (hδ : 0 < δ)
    (hfq : ∀ j ∈ A, |byLabel (rate P₀) j - η j| ≤ ψ)
    (hdrag : ∀ j ∈ A, byLabel (drag P₀) j ≤ ψ)
    (hoff : offsetLimit H T r ε ≤ ψ)
    (hi : i.val = low.val) (hθ : |θ| = 1) (hEH : E+2 ≤ 4)
    (hg : ∀ j, j ≠ i → ‖x j - w j‖ ≤ 2*ψ)
    (hroot : rootBudget 4 E E' (fun j => tolerance (r j)) (retained M A) y ≤ 2*ψ)
    (h₀ : central (Y 0) = restored ν low θ β E' y f)
    (hY : Y 0 = sectionInput ν low θ β E' y f) :
    ∃ (z : support M → Pair) (Z : ℝ → Packets D r) (t : ℝ),
      PacketFace A (ceiling H) T τ u σ m l ν β P₀ Z t ∧
      ChartAt low i (labelIndex b.included) z x ∧ (∀ j ∉ retained M A, z j = y j) ∧
      central (Z 0) = restored ν low θ β E' z f ∧ Z 0 = sectionInput ν low θ β E' z f ∧
      energy ν β (restored ν low θ β E' z f) f = E' ∧
      δ/2 ≤ θ * (((restored ν low θ β E' z f) low).2 + meanV ν low f) := by
  have p := labelIndex_section b.included hi
  obtain ⟨z,uz,hz⟩ := p.swap y x
  have hβ := href.ideal.beta.le
  have hm := ideal_margin href hc hE hr hg
  have hz' (j) (hj : j ∉ retained M A) : ‖z j‖ ≤ ε j := by
    rw [hz j hj]
    exact hy j hj
  have hv := p.section_bound uz hβ ((sq_nonneg _).trans hm) hEH (by norm_num)
    (fun j hj => (hz' j hj).trans ((he' j).trans (by norm_num)))
  rw [← rootBudget_same hz] at hroot
  have hψ := hr.pos
  have hq := hr.small (2*ψ) ⟨by positivity,by linarith only [hψ]⟩
  obtain ⟨henergy,hsign⟩ := p.signed_swap (ν := ν) uz hθ hβ hE (by norm_num : (0:ℝ) ≤ 4)
    hq.one.le hq.root.le hm hv hf hroot
  have hu := p.near_start (ν := ν) uz (by simpa using hc) hθ hβ hE hδ g.time hr
    href.margin hg (by norm_num : (0:ℝ) ≤ 4) hv hf hroot
  let V := restored ν low θ β E' z f
  let Z := flow hβ g.damp g.time (assemble V f)
  have hZ : Z 0 = assemble V f := flow_zero ..
  have h0 : central (Z 0) = V := by
    rw [hZ]
    rw [hY,sectionInput] at h₀
    exact central_shift h₀ V
  have hl : low ∈ retained M A := (mem_retained low).mpr (hi ▸ i.property)
  have hbudget : initialBudget L (fun j => tolerance (r j)) V =
      initialBudget L (fun j => tolerance (r j)) y := by
    unfold V restored
    rw [initialBudget_replaceV _ (hunit low hl)]
    exact initialBudget_same hunit hz _
  have hv' (j) (hj : j ∉ retained M A) : ‖V j‖ ≤ ε j := by
    have hn : j ≠ low := by rintro rfl; exact hj hl
    simpa only [V,restored,replaceV,ite_eq_right hn,Prod.mk.eta] using hz' j hj
  rw [← hbudget] at hs
  unfold V at h0
  rw [← h0] at hu
  obtain ⟨t,ht⟩ := stop_alternate g (flow_solves hβ g.damp g.time _) hH hL hZ
    (henergy.trans_le hE') hf hs b.included hc hρ hp hd hv' he href hr hE hδ hfq hdrag
    b.positive hoff hu
  exact ⟨z,Z,t,ht,uz,hz,h0,hZ,henergy,hsign⟩

end Kirchhoff.Unified.Arc.PacketFace
