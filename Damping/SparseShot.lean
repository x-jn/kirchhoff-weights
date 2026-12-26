module

public import Damping.SparseGeometry
public import Damping.SparsePhysical
public import Damping.SparseReading

@[expose] public section

/-!
# Readings needed for recovery of the physical fixed point

All endpoint, tracking and duration estimates are statements about
one stopped run. The orientation of the two marks comes from the
geometry of the selected family.
-/

noncomputable section
namespace Damping.Sparse

open Kirchhoff.Cascade Kirchhoff.Cascade.EdgeTypes Kirchhoff.Cascade.Directions
open Kirchhoff.Cascade.Factors Kirchhoff.Cascade.MarkTemplates
open Kirchhoff.Cascade.Trial.Active (Periods)
open Kirchhoff.Cascade.MarkedFrames (Block)
open Kirchhoff.Weights.Coupled Kirchhoff.Weights.Phase
open Kirchhoff.Weights.Inverse (BandsClose FixedEnds)
open Kirchhoff.Unified.Stage Kirchhoff.Unified.Stage.Passive Kirchhoff.Unified.Stage.Restore

variable {σ : Type} {p M K W : ℕ} [NeZero p]
    {a R β α μ κ : ℝ} {ω : Label → ℝ} {γ : ℝ → ℝ} {y : Run}
    {U : ℕ → ℝ} {e : ℕ → ℕ} {q : Constants}
    {r : HalfStay.Route}

theorem readings_of_run {c : Clock σ p (M+1)}
    {F G : Periods (S (p := p) (σ := σ))}
    (u : PreparedTrial q a R α μ U c.short c.long e K W (M+1) (runTrace c β ω γ y)
      (c.reduced a R β ω (fun i => Real.sqrt β * γ (ω i)) y) r)
    (he : outgoing c.short c.long e = c.out)
    (ht : 0 ≤ u.t) (hκ : u.t ≤ κ)
    (hl : ∀ k j, Block (F k j)) (hr : ∀ k j, Block (G k j))
    (hp : ∀ l : c.Slot, l.future = false →
      r.U (c.slotLabel l) (introEdge (c.slotLabel l)) = ofPairOp (F (c.m.kind l.edge) l.pair))
    (hg : ∀ l : c.Slot, l.future = true →
      r.U (c.slotLabel l) (removeEdge (c.slotLabel l)+1) = ofPairOp (G (c.m.kind l.edge) l.pair)) :
    let δ := fun i => Real.sqrt β * γ (ω i)
    let A := c.bandsAt a R β ω δ e K y
    c.TrackedPast q a R α μ U K W r F G A (c.transfer a R β ω δ y) (c.exponentAt a R δ y) ∧
    (∀ j < c.N, y.D j ∈ Set.Icc u.M⁻¹ u.T) ∧
    BandsClose c.m F G A κ ∧ FixedEnds c.m I A ∧
    ∀ l : c.Slot, c.Reading e K (c.reduced a R β ω δ y) r l (l.product A) (l.vector F G) := by
  intro δ A
  refine ⟨tracked_of_run (G := G) u he hl hp,duration_of_run u he,?_,
    c.bandProducts_fixed e K _,c.reading_of_products hl hr hp hg⟩
  intro i j
  obtain ⟨hd₁,hd₂,h₁,h₂⟩ := close_of_measured u ht hl hr hp hg i j
  exact ⟨hd₁,hd₂,h₁.trans hκ,h₂.trans hκ⟩

variable {c : Clock Bool p (M+1)} {f g E d D : ℝ} {B : Fin 4 → Return}
    {v : Key → MarkTemplates.Pair} {T : Key → ℝ} {P : CutAssembly.System a f g β E v T}
    {hf : ∀ j, (P j).b.frame = CutFrame.frame j} {b : Values p}

theorem readings_of_selection
    (h : CutAssembly.selectedFamily P B d D μ b hf) (htag : c.tag = tags (signs P))
    (u : PreparedTrial q a R α μ U c.short c.long e K W (M+1) (runTrace c β ω γ y)
      (c.reduced a R β ω (fun i => Real.sqrt β * γ (ω i)) y) (itinerary P b))
    (he : outgoing c.short c.long e = c.out)
    (ht : 0 ≤ u.t) (hκ : u.t ≤ κ) :
    let r := itinerary P b
    let F := periodTable β E a f g b v B false
    let G := periodTable β E a f g b v B true
    let δ := fun i => Real.sqrt β * γ (ω i)
    let A := c.bandsAt a R β ω δ e K y
    c.TrackedPast q a R α μ U K W r F G A (c.transfer a R β ω δ y) (c.exponentAt a R δ y) ∧
    (∀ j < c.N, y.D j ∈ Set.Icc u.M⁻¹ u.T) ∧
    BandsClose c.m F G A κ ∧ FixedEnds c.m I A ∧
    ∀ l : c.Slot, c.Reading e K (c.reduced a R β ω δ y) r l (l.product A) (l.vector F G) := by
  obtain ⟨hp,hg⟩ := c.selected_periods htag h
  exact readings_of_run u he ht hκ h.profiles.hyper_left h.profiles.hyper_right hp hg

end Damping.Sparse
