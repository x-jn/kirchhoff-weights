module

public import Unified.TrialAssembly
public import Unified.RestoreBands

@[expose] public section

/-! # Fixed points of the actual return map -/

noncomputable section
namespace Kirchhoff.Unified.Stage.Restore.Clock

open Cascade Cascade.EdgeTypes Cascade.PassiveRoute
open Cascade.Directions (ofPairOp)
open Cascade.Trial.Active (Periods)
open Cascade.MarkedFrames (Block)
open Cascade.UniformInverse (Operator)
open Weights.Inverse Weights.Phase

variable {σ : Type} {p M K : ℕ} [NeZero p] {c : Clock σ p (M+1)}
    {a R β B H C η κ U d θ μ : ℝ} {ω δ : Label → ℝ} {ε T τ w m : ℕ → ℝ}
    {b : c.Box} {Y : b.box → Run} {X : b.box → c.State}
    {A : ∀ k : EdgeTypes.K p σ, ℤ → Operator (S k)}
    {P Q : Periods (S (p := p) (σ := σ))} {route : HalfStay.Route} {e : ℕ → ℕ}


/-- A single solution uses the same stopped run for all coordinates. -/
def FixedAt (c : Clock σ p (M+1)) (a R β : ℝ) (ω δ : Label → ℝ)
    (e : ℕ → ℕ) (K : ℕ) (P Q : Periods (S (p := p) (σ := σ)))
    (b : c.Box) (Y : b.box → Run) (X : b.box → c.State) (t : b.box) : Prop :=
  b.Solves P Q (fun t => c.activeOut (Y t)) X
    (fun t => c.bandsAt a R β ω δ e K (Y t))
    (fun t => c.transfer a R β ω δ (Y t))
    (fun t => c.exponentAt a R δ (Y t)) (fun t => c.cost a R δ (Y t)) t

theorem Initial.solve
    (h0 : c.Initial a B b)
    (h : c.Passage a R β ω δ ε T τ w m (fun t : b.box => t.val) Y)
    (hwin : c.Windows a R β ω δ T Y)
    (hs : BandEstimate c.m I A P Q a b.α κ C)
    (hl : ∀ k j, Block (P k j)) (hr : ∀ k j, Block (Q k j))
    (hH : 1 ≤ H) (hB : 0 ≤ B) (hC : 0 < C)
    (hradius : b.radius = activeRadius C H B)
    (hη : 0 ≤ η) (hsmall : η ≤ threshold H b.radius)
    (hprep : Prepared route K) (hK : 2 ≤ K) (hθ : 0 ≤ θ) (hκ : θ ≤ κ)
    (ht : ∀ t, PreparedBands route c.short c.long e K (M+1) (c.reduced a R β ω δ (Y t)) U d θ μ)
    (hp : ∀ i : c.Slot, i.future = false →
      route.U (c.slotLabel i) (introEdge (c.slotLabel i)) = ofPairOp (P (c.m.kind i.edge) i.pair))
    (hf : ∀ i : c.Slot, i.future = true →
      route.U (c.slotLabel i) (removeEdge (c.slotLabel i)+1) = ofPairOp (Q (c.m.kind i.edge) i.pair))
    (hx : Continuous X)
    (hend : ∀ t, EndComparisons c.m I P Q b.α b.w
      (c.bandsAt a R β ω δ e K (Y t)) b.Y₀ (X t) (budget H B))
    (hshot : ∀ t : b.box, Shots c.m I A b.α b.w b.Y₀ t.val.1 (c.activeOut (Y t)) H B η)
    (hcap : b.Caps P Q (fun t => c.bandsAt a R β ω δ e K (Y t)) X
      (fun t => c.transfer a R β ω δ (Y t)) (fun t => c.exponentAt a R δ (Y t)))
    (heb : ∀ t, b.EnergyBounds (energyUpdate b.E (c.cost a R δ (Y t)) c.N)) :
    ∃ t : b.box, c.FixedAt a R β ω δ e K P Q b Y X t ∧
      BandsClose c.m P Q (c.bandsAt a R β ω δ e K (Y t)) κ ∧
      FixedEnds c.m I (c.bandsAt a R β ω δ e K (Y t)) := by
  obtain ⟨t, ht'⟩ := h.solve hwin h0.anchored hs hl hr h0.calendar h0.alpha hH hB hC hradius
    hη hsmall h0.jump h0.passive h0.shift h0.inner h0.first h0.energy
    hprep hK hθ hκ ht hp hf hx hend hshot hcap heb
  exact ⟨t, ht', h.bands_close hprep hK hθ hκ ht hl hr hp hf t, c.bandProducts_fixed ..⟩

end Kirchhoff.Unified.Stage.Restore.Clock
