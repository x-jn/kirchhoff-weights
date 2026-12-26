module

public import Unified.PacketArcAuxiliary

@[expose] public section

/-!
# The two old flights and their two ideal comparison signals
-/

noncomputable section
namespace Kirchhoff.Unified.Arc.PacketFace

open Set MeasureTheory Cascade Weights.Cluster
open Damping.Arcs (ceiling Reference Radius boost packetEntry)
open Stage.Restore (support)
open Stage.Restore.Clock.PacketSystem (offsetLimit)
open scoped Classical

variable {M : ℕ} {A : Finset Label} {D : support M → Param} {r : support M → ℝ}
  {ν : ∀ j, Measure (Band (D j) (r j))} [∀ j, IsProbabilityMeasure (ν j)]
  {H T τ u σ m β θ E E' δ ψ ρ s : ℝ} {i l : A}
  {Y : ℝ → Packets D r} {η : Label → ℝ}
  {x w v : Modal.Mark.Chart ↥A} {y₀ v₀ : Label → ℝ → ℝ}
  {low : support M} {y : support M → Pair} {f : Packets D r} {L ε : support M → ℝ}

local notation "P₀" => Weights.Cluster.phase D r ρ

theorem bundle (b : PacketFace A (ceiling H) T τ u σ m l ν β P₀ Y s)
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
    (hY : Y 0 = sectionInput ν low θ β E' y f)
    (hβ₁ : β ≤ 1)
    (uy : ChartAt low i (labelIndex b.included) y v)
    (hgv : ∀ j, j ≠ i → ‖v j - w j‖ ≤ 2*ψ)
    {P : ℝ} (hP : 0 ≤ P) (hxx : ∀ j, j ≠ i → ‖x j - v j‖ ≤ P)
    {R : support M → ℝ} (hR : ∀ j ∉ retained M A, ∀ᵐ q ∂ν j, |(P₀ j q).1| ≤ R j)
    (hR₀ : ∀ j, 0 ≤ R j) (hprice : passiveRate H T A r R ε ≤ ψ)
    (hsize : StoppedSignal.signalSize (ceiling H) T * (packetEntry β E δ * (3*ψ)) ≤ 1/2) :
    ∃ (z : support M → Pair) (Z : ℝ → Packets D r) (t : ℝ),
      ∃ (a : PacketFace A (ceiling H) T τ u σ m l ν β P₀ Z t)
        (c : IdealStop A H T τ u σ m β E θ i l η x)
        (d : IdealStop A H T τ u σ m β E θ i l η v),
      StoppedSignal.FourSignals a.signal b.signal c.signal d.signal (packetEntry β E δ * (3*ψ))
        (packetEntry β E δ * P) ∧
      ChartAt low i (labelIndex b.included) z x ∧ (∀ j ∉ retained M A, z j = y j) ∧
      central (Z 0) = restored ν low θ β E' z f ∧ Z 0 = sectionInput ν low θ β E' z f ∧
      energy ν β (restored ν low θ β E' z f) f = E' ∧
      δ/2 ≤ θ * (((restored ν low θ β E' z f) low).2 + meanV ν low f) := by
  obtain ⟨z,Z,t,a,uz,hz,h0,hZ,henergy,hsign⟩ := b.auxiliary g hH hL hunit hE' hf hs hc
    hρ hp hd hy he he' href hr hE hδ hfq hdrag hoff hi hθ hEH hg hroot h₀ hY
  have hψ := hr.pos
  have hb : |β-β| ≤ ψ := by simpa using hψ.le
  have hv : |E-E| ≤ ψ := by simpa using hψ.le
  obtain ⟨c⟩ := ideal_nearby href hc hθ hE hδ hβ₁ hr hg hb hv href.ideal.lower href.ideal.upper
  obtain ⟨d⟩ := ideal_nearby href hc hθ hE hδ hβ₁ hr hgv hb hv href.ideal.lower href.ideal.upper
  have hβ := href.ideal.beta.le
  have hq := hr.small (3*ψ) ⟨by positivity,le_rfl⟩
  have hle : ψ ≤ 3*ψ := by linarith only [hψ]
  have p := labelIndex_section b.included hi
  have hx := ideal_margin href hc hE hr hg
  have hw := ideal_margin href hc hE hr hgv
  have hy' := p.section_bound uy hβ ((sq_nonneg _).trans hw) hEH (by norm_num)
    (fun j hj => (hy j hj).trans ((he' j).trans (by norm_num)))
  have hz' := p.section_bound uz hβ ((sq_nonneg _).trans hx) hEH (by norm_num)
    (fun j hj => by rw [hz j hj]; exact hy' j)
  have ha (j) (_ : j ∈ retained M A) (q) : ‖P₀ j q - central P₀ j‖ ≤ 2*tolerance (r j) :=
    (phase_oscillation D r ρ j q).trans
      ((mul_le_of_le_one_right (radius_pos _).le hρ).trans (radius_small _))
  rw [← rootBudget_same hz] at hroot
  refine ⟨z,Z,t,a,c,d,?_,uz,hz,h0,hZ,henergy,hsign⟩
  exact a.four c b d hi uz uy hθ hβ hE hδ hP hq.one.le hq.root.le hx hw hxx hz
    (by norm_num : (0:ℝ) ≤ 4) hz' hy' hf (hroot.trans (by linarith only [hψ])) h0 h₀ hZ hY
    g.damp hR ha hR₀ he hy (fun j hj => (hfq j hj).trans hle)
    (fun j hj => (hdrag j hj).trans hle) (hoff.trans hle) (hprice.trans hle) hsize

end Kirchhoff.Unified.Arc.PacketFace
