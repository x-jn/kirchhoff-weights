module

public import Unified.RestoreTrial

@[expose] public section

/-!
# Margins with two independent choices of neighborhood

The uniform signed cut and the moving reference table each give a
lower bound for the same omitted velocity. The sizes of the two
windows need not be ordered in advance. An actual root estimate for
the larger bound implies the estimate for the smaller one as well.
-/

noncomputable section
namespace Kirchhoff.Unified.Stage.Restore.Clock

open Cascade Cascade.EdgeTypes Cascade.EdgeSampling Cascade.Factors Cascade.MarkTemplates
open Weights.Inverse Weights.CutReference Metric
open Damping.Arcs (Slice)

variable {p M : ℕ} [NeZero p] {a f g β E δ D μ η L : ℝ}
    {V : Set Key} {B : Fin 4 → Return} {y : Key → Pair} {T₀ : Key → ℝ}
    {n : MovingMarks β E B V y T₀} {P : CutAssembly.System a f g β E y T₀}
    {X : Four n P} {b : Values p} {hf : ∀ r, (P r).b.frame = CutFrame.frame r}

theorem reference_windows (h : Room X η L) (ha : 0 < a)
    (hb : ∀ j, Profile.factors b j ∈ closedBall (1 : Profile.Quad) η)
    (hf : ∀ r, (P r).b.frame = CutFrame.frame r) (k : K p Bool) :
    (signedCut P k).Windows (base β E a f g b k) (signedPath P b hf k) L η η η η := by
  change (signedCut P k).Windows ((β,E),EdgeTypes.freq a f g b k) _ _ _ _ _ _
  rw [← branch_initial h ha hf hb k,frequency_eq ha]
  exact (h.windows (EdgeTypes.phase k) (β,E) (mem_closedBall_self h.positive.le)
    (quad b k) (hb _)).signed (edgeSign_unit k) (edgeSign_first k false)
      (edgeSign_first k true) (frame_norm P hf _)

theorem reference_margin (c : Clock Bool p M)
    (h : Room X η L) (ha : 0 < a)
    (hb : ∀ j, Profile.factors b j ∈ closedBall (1 : Profile.Quad) η)
    (hc : CutAssembly.selectedFamily P B δ D μ b hf)
    (e : Fin M) (i : c.Time e) :
    2 * η^2 ≤ Modal.Mark.margin β E 0 0 (c.inputAxis e i)
      (ActiveSlots.pad (c.retainActive e i) (signedPath P b hf (c.m.kind e) i.val)) := by
  have hh := Ideal.margin_guard (u := CutFrame.axis (EdgeTypes.phase (c.m.kind e)))
    (c.activeAxis e) (hc.frame (c.m.kind e))
    (reference_windows h ha hb hf (c.m.kind e)) h.positive i.val
  rw [c.activeAxis_low,c.activeAxis_chart] at hh
  exact hh


theorem slice_larger {ι : Type*} {b : Finset ι} {w : ι → ℝ}
    {H T r E' σ ε : ℝ} {x v : ι → ℝ → ℝ}
    (hg : Slice b w β H T r E E' σ δ ε x v) (hη : 0 < η) (hle : δ^2 ≤ η^2) :
    Slice b w β H T r E E' σ η ε x v :=
  ⟨hg.sign,hg.reference,hη,hg.ideal,hg.actual,hg.passive,hg.error,hg.one,
    hg.small.trans (div_le_div_of_nonneg_right hle zero_le_two)⟩

/-- The estimate at a single state does not require a following flight.
The band can be borrowed from any flight on the same edge. -/
theorem margin_of_windows {c : Clock Bool p M} {e : Fin M} {i : c.Time e} {z : c.Path}
    {H T d v l κ C ψ r : ℝ} {W L₁ ρ δ₁ η₁ : Label → ℝ}
    (hc : CutAssembly.selectedFamily P B δ D μ b hf)
    (hr : Room X η L) (ha : 0 < a)
    (hb : ∀ j, Profile.factors b j ∈ closedBall (1 : Profile.Quad) η)
    (hu : Arc.Uniform β E H T δ v d l κ C ψ)
    (hn : Damping.Arcs.Near (passive M e.val) (activeAt e.val) W
      (c.posAt β 1 z (c.stamp e i)) (c.velAt β 1 z (c.stamp e i))
      E (c.energyAt z (c.stamp e i)) r ψ (c.inputAxis e i)
      (c.activeChart z e i) (ActiveSlots.pad (c.retainActive e i)
        (signedPath P b hf (c.m.kind e) i.val)))
    (hp : Damping.Arcs.Band (passive M e.val) (activeAt e.val) β H T r W L₁ ρ δ₁ η₁) :
    η^2/2 ≤ c.margin β z (c.stamp e i) := by
  obtain ⟨m,hm,hδ,hη,hbase⟩ : ∃ m : ℝ, 0 < m ∧ δ^2 ≤ m^2 ∧ η^2 ≤ m^2 ∧
      2*m^2 ≤ Modal.Mark.margin β E 0 0 (c.inputAxis e i)
        (ActiveSlots.pad (c.retainActive e i) (signedPath P b hf (c.m.kind e) i.val)) := by
    rcases le_total (η^2) (δ^2) with hle | hle
    · exact ⟨δ,hu.speed,le_rfl,hle,c.selected_margin hc hu.speed e i⟩
    · exact ⟨η,hr.positive,hle,le_rfl,c.reference_margin hr ha hb hc e i⟩
  have hg := slice_larger (hn.slice hp abs_one hu.energy hu.speed hu.radius) hm hδ
  have room := hn.room hp hu.radius
  have hroot := Damping.Arcs.margin_positive (a := c.activeChart z e i)
    (by simpa using hp.card) hp.window.beta.le hu.energy room.positive.le room.one
    hbase (room.root.trans hδ)
    (fun j hj => (hn.active j hj).trans (by linarith only [hu.radius.pos]))
  exact (div_le_div_of_nonneg_right hη zero_le_two).trans
    ((hg.available hp hroot).trans_eq (c.margin_input β 1 z e i).symm)

variable {c : Clock Bool p (M+1)} {R α H T d v l κ C ψ : ℝ}
    {ω δ₁ : Label → ℝ} {U τ : ℕ → ℝ} {box : c.Box}

/-- The same trial root has the full moving-reference reserve. -/
theorem BoxInputs.calibrated
    (h : c.BoxInputs a R α β E δ H T d v l ψ ω δ₁ (localFreq a f g b) U 1 τ box
      (fun e i => signedPath P b hf (c.m.kind e) i.val))
    (hu : Arc.Uniform β E H T δ v d l κ C ψ)
    (hc : CutAssembly.selectedFamily P B δ D μ b hf)
    (hr : Room X η L) (ha : 0 < a)
    (hb : ∀ j, Profile.factors b j ∈ closedBall (1 : Profile.Quad) η)
    (hanchor : box.Anchored)
    (hcap : ∀ w t, box.rad w t = Damping.Waits.cutoff α c.short (c.slotLabel w).1)
    (hx : ∀ t : box.box, ∀ e (i : c.Time e),
      ‖t.val.1 e i - signedPath P b hf (c.m.kind e) i.val‖ ≤ ψ)
    (t : box.box) (s : ℕ) (hs : s ≤ c.N) : η^2/2 ≤ c.margin β t.val s := by
  obtain ⟨e,i,rfl⟩ := c.locate_node hs
  let i₀ : c.Time e := ⟨0,by omega,by omega⟩
  let i₁ : c.Time e := ⟨1,by omega,by omega⟩
  obtain ⟨_,_,hf₀⟩ := h.inputs e i₀ i₁ rfl
  have hp := (hf₀ t).1
  have hn := near_input h.fourth (c.matches_box hanchor t) (c.small_box t hcap)
    β 1 e i (signedPath P b hf (c.m.kind e) i.val) hp.near.rate (h.trial_energy t _) (hx t e i)
  exact margin_of_windows (c := c) (z := t.val) (e := e) (i := i)
    hc hr ha hb hu hn hp.band

end Kirchhoff.Unified.Stage.Restore.Clock

namespace Kirchhoff.Unified.Stage

open Cascade Cascade.EdgeTypes Cascade.EdgeSampling Cascade.Factors Cascade.MarkTemplates
open Weights.Inverse Weights.CutReference Bootstrap Restore Metric
open Damping.Sparse (FrequencyBox)


variable {p M K W : ℕ} [NeZero p]
    {a f g β E δ D₀ μ H T d ξ η L₀ ψ F B₁ v : ℝ}
    {R A ν D C L Λ κₜ H₀ B₀ κ κ₀ : ℝ}
    {V : Set Key} {B : Fin 4 → Return} {y : Key → Pair} {T₀ : Key → ℝ}
    {n : MovingMarks β E B V y T₀} {P : CutAssembly.System a f g β E y T₀}
    {X : Four n P} {b : Values p} {hf : ∀ r, (P r).b.frame = CutFrame.frame r}
    {U τ : ℕ → ℝ} {ω : Label → ℝ} {γ : ℝ → ℝ}
    {q : Passive.Constants}

variable {c : Clock Bool p (M+1)}
variable {X₁ : Parameters c.m (Forecast.State Label)} {Y : c.State}
    {Z : c.SideValues} {E₀ : Energy c.N}

local notation "box₁" => c.trial a R (μ/4) μ H₀ q.J E U K Y Z E₀
local notation "ref₁" => signedTable c.m b X hf


theorem TrialData.calibrated_margin
    (h : TrialData X b hf R μ A T ν D C L Λ κₜ H₀ B₀ κ q K W U c.short c.long)
    (htag : c.tag = tags (signs P)) (hp : Allowed c.short c.long W c.out)
    (hc : CutAssembly.selectedFamily P B δ D₀ μ b hf)
    (hr : Room X η L₀) (hb : ∀ j, Profile.factors b j ∈ closedBall (1 : Profile.Quad) η)
    (hu : Arc.Uniform β E H T δ v d δ κ₀ B₀ ψ)
    (hscale : LaunchScale a R μ L ψ ν D H₀ q.J U c.short c.long)
    (hmodel : c.BoxModel a R (μ/4) β B₁ D U K box₁ X₁ ref₁ (closedBall (β,E) (ν/2)))
    (hx : c.BoxInputs a R (μ/4) β E δ H T d v δ ψ ω (dragOf β ω γ) (localFreq a f g b)
      U 1 τ box₁ (fun e i => signedPath P b hf (c.m.kind e) i.val)) :
    ∀ t : (box₁).box, ∀ s ≤ c.N, η^2/2 ≤ c.margin β t.val s := by
  have hs := h.scales.trial
  obtain ⟨hD,hJ,_,hL,_⟩ := hs.const
  have hreg : Regular ref₁ I (μ/4) L (closedBall (β,E) (ν/2)) := by
    cases c with
    | mk tag S V' out =>
      change tag = _ at htag
      subst tag
      exact (h.half_reference hp hs.room.1.le M).1
  refine hx.calibrated hu hc hr hs.ready.apos hb hmodel.start.anchored (fun _ _ => rfl) ?_
  exact Clock.active_near (c := c) (B := box₁) hscale.opening hs.ready hu.radius.pos
    hJ hD hL rfl rfl (fun _ _ => rfl)
    (hmodel.earlier.model hs.ready.toSchedule hD)
    hreg (mem_closedBall_self (div_nonneg hs.room.1.le (by norm_num))) hmodel.inside
    (fun e i => (mem_closedBall.mp (hmodel.inside e i)).trans hscale.gap)
    (signed_nominal hr hs.ready.apos hf hb c.m)

theorem TrialData.open_both
    (h : TrialData X b hf R μ A T ν D C L Λ κₜ H₀ B₀ κ q K W U c.short c.long)
    (htag : c.tag = tags (signs P)) (hp : Allowed c.short c.long W c.out)
    (hc : CutAssembly.selectedFamily P B δ D₀ μ b hf)
    (hr : Room X η L₀) (hb : ∀ j, Profile.factors b j ∈ closedBall (1 : Profile.Quad) η)
    (hg : ∀ k : EdgeTypes.K p Bool, Ideal.Bounds (base β E a f g b k) H ξ)
    (hw : Ideal.Aperture D₀ H T δ d v ξ)
    (hu : Arc.Uniform β E H T δ v d δ κ₀ B₀ ψ)
    (hfreq : FrequencyBox a R β A F H ω γ U c.short c.long)
    (hω : ∀ l, |ω l - R * Ω a f g b l| ≤ 1)
    (hscale : LaunchScale a R μ L ψ ν D H₀ q.J U c.short c.long)
    (hmodel : c.BoxModel a R (μ/4) β B₁ D U K box₁ X₁ ref₁ (closedBall (β,E) (ν/2))) :
    ∃ (τ : ℕ → ℝ) (runs : (box₁).box → Run), c.Centers P b hf τ ∧
      c.Paired a R β H E ω (dragOf β ω γ) (localFreq a f g b) U 1 (fun _ => T) τ
        (fun _ => d) (fun _ => v) (fun t : (box₁).box => t.val) runs ∧
      c.BoxInputs a R (μ/4) β E δ H T d v δ ψ ω (dragOf β ω γ) (localFreq a f g b)
        U 1 τ box₁ (fun e i => signedPath P b hf (c.m.kind e) i.val) ∧
      (∀ t : (box₁).box, ∀ s ≤ c.N, 0 < c.margin β t.val s) ∧
      (∀ j, (box₁).E₀ j + (box₁).energyRad j ≤ H) ∧
      (∀ t : (box₁).box, ∀ s ≤ c.N, δ^2/2 ≤ c.margin β t.val s) ∧
      ∀ t : (box₁).box, ∀ s ≤ c.N, η^2/2 ≤ c.margin β t.val s := by
  obtain ⟨τ,runs,hτ,hy,hx,hp',he,hδ⟩ := h.open_trial (c := c) (X₁ := X₁)
    (Y := Y) (Z := Z) (E₀ := E₀) htag hp hc hr hb hg hw hu hfreq hω hscale hmodel
  exact ⟨τ,runs,hτ,hy,hx,hp',he,hδ,h.calibrated_margin (c := c) (X₁ := X₁)
    (Y := Y) (Z := Z) (E₀ := E₀) htag hp hc hr hb hu hscale hmodel hx⟩

end Kirchhoff.Unified.Stage
