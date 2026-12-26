module

public import Unified.RestorePassage
public import Damping.SparseProductsClose
public import Unified.InverseExtension

@[expose] public section

/-!
# Band products of the actual stopped trajectories

Only the active labels of an edge enter either external product.
A constant extension outside the finite support therefore gives the
same band table and makes continuity a finite calculation.
-/

noncomputable section
namespace Kirchhoff.Unified.Stage.Restore.Clock

open Cascade Cascade.EdgeTypes Damping.Arcs
open Cascade.Directions (Op ofPairOp)
open Cascade.Trial.Active (Periods)
open Cascade.MarkedFrames (Block)
open Cascade.PassiveRoute Weights.Inverse Weights.Phase

variable {σ : Type} {p M : ℕ} [NeZero p] {c : Clock σ p M}
    {a R β : ℝ} {ω δ : Label → ℝ} {ε T τ w m : ℕ → ℝ}
    {z : c.Path} {r : Run}

theorem Launched.reduced_det (h : c.Launched a R β ω δ ε z r)
    (ht : c.Stopped a R ω ε r) (l : Label) (s : ℕ) :
    (c.reduced a R β ω δ r l s).det = 1 := by
  rw [Clock.reduced]
  split
  next hs =>
    exact Rop.det_plane (h.coefficient_continuous ht hs) (ht.duration hs).1.le _ _
  · change LinearMap.det ((1 : Op).toLinearMap) = 1
    rw [ContinuousLinearMap.toLinearMap_one, map_one]

variable {X : Type*} {x : X → c.Path} {Y : X → Run}
    (h : c.Passage a R β ω δ ε T τ w m x Y)
    {e : ℕ → ℕ} {K : ℕ} {B d θ μ : ℝ}
    {P Q : Periods (S (p := p) (σ := σ))} {route : HalfStay.Route}

include h

theorem Passage.bands_continuous [TopologicalSpace X] (hz : Continuous x)
    (hw : c.Windows a R β ω δ T Y) (e : ℕ → ℕ) (K : ℕ) :
    Continuous (fun t => c.bandProducts e K (c.reduced a R β ω δ (Y t))) := by
  let F (t : X) (l : Label) : ℕ → Op :=
    if l ∈ support M then c.reduced a R β ω δ (Y t) l else fun _ => 1
  have hf (l : Label) (s : ℕ) : Continuous (fun t => F t l s) := by
    by_cases hl : l ∈ support M
    · simp only [F,ite_eq_left hl]
      exact h.reduced_continuous hz hw hl s
    · simp only [F,ite_eq_right hl]
      exact continuous_const
  refine (c.continuous_bandProducts e K (U := F) hf).congr ?_
  intro t
  funext n j
  have hm (v : Bool) : kept p c.tag n.val v j ∈ support M :=
    active_subset n.isLt (kept_active p c.tag n.val v j)
  simp only [bandProducts,pastProduct,futureProduct,F,ite_eq_left (hm false),ite_eq_left (hm true)]

theorem Passage.bands_close {κ : ℝ}
    (hr : Prepared route K) (hK : 2 ≤ K) (hθ : 0 ≤ θ) (hκ : θ ≤ κ)
    (ht : ∀ t, PreparedBands route c.short c.long e K M (c.reduced a R β ω δ (Y t)) B d θ μ)
    (hl : ∀ k j, Block (P k j)) (hq : ∀ k j, Block (Q k j))
    (hp : ∀ b : c.Slot, b.future = false →
      route.U (c.slotLabel b) (introEdge (c.slotLabel b)) = ofPairOp (P (c.m.kind b.edge) b.pair))
    (hf : ∀ b : c.Slot, b.future = true →
      route.U (c.slotLabel b) (removeEdge (c.slotLabel b)+1) = ofPairOp (Q (c.m.kind b.edge) b.pair))
    (t : X) :
    BandsClose c.m P Q (c.bandProducts e K (c.reduced a R β ω δ (Y t))) κ := by
  intro i j
  obtain ⟨hf',hp',hu,hv⟩ := c.bandProducts_close hr hK hθ (ht t)
    (fun l _ s => (h.launch t).reduced_det (h.stop t) l s) hl hq hp hf i j
  exact ⟨hf',hp',hu.trans hκ,hv.trans hκ⟩

end Kirchhoff.Unified.Stage.Restore.Clock

namespace Kirchhoff.Unified.Stage.Restore.Clock

open Cascade Cascade.EdgeTypes Cascade.PassiveRoute
open Cascade.Directions (ofPairOp)
open Cascade.Trial.Active (Periods)
open Cascade.MarkedFrames (Block)
open Cascade.UniformInverse (Operator)
open Weights.Inverse Weights.Phase

variable {σ : Type} {p M K : ℕ} [NeZero p] {c : Clock σ p M}
    {a R β B H C η κ U d θ μ : ℝ} {ω δ : Label → ℝ} {ε T τ w m : ℕ → ℝ}
    {b : c.Box} {Y : b.box → Run} {X : b.box → c.State}
    {A : ∀ k : EdgeTypes.K p σ, ℤ → Operator (S k)}
    {P Q : Periods (S (p := p) (σ := σ))} {route : HalfStay.Route} {e : ℕ → ℕ}

/-- Band table made from a single actual trial point. -/
abbrev bandsAt (c : Clock σ p M) (a R β : ℝ) (ω δ : Label → ℝ) (e : ℕ → ℕ)
    (K : ℕ) (r : Run) : Bands c.m S :=
  c.bandProducts e K (c.reduced a R β ω δ r)

/-- The simultaneous solve on a physical trial box. The active
output, both passive maps, band products and accumulated losses
all use the same stopped run. -/
theorem Passage.solve
    (h : c.Passage a R β ω δ ε T τ w m (fun t : b.box => t.val) Y)
    (hwin : c.Windows a R β ω δ T Y)
    (hanchor : b.Anchored)
    (hs : BandEstimate c.m I A P Q a b.α κ C)
    (hl : ∀ k j, Block (P k j)) (hr : ∀ k j, Block (Q k j))
    (hw : ItineraryWeight c.m b.w (Real.exp b.α) (a * Real.exp b.α))
    (hα : 0 ≤ b.α) (hH : 1 ≤ H) (hB : 0 ≤ B) (hC : 0 < C)
    (hradius : b.radius = activeRadius C H B)
    (hη : 0 ≤ η) (hsmall : η ≤ threshold H b.radius)
    (hjump : JumpBound c.m b.w (modelJump c.m I b.Y₀) B)
    (hz : ∀ i u, ‖b.Z₀ i u‖ ≤ b.rad i u)
    (hshift : ∀ i u, 0 ≤ b.step i u)
    (ha : ∀ i, ‖b.active i b.Y₀‖ ≤ b.rad i (b.bound i) ∧
      ‖b.active i b.Y₀ - b.Z₀ i (b.bound i)‖ ≤ b.step i (b.bound i))
    (hE : b.E₀ 0 = b.E) (henergy : ∀ n, 0 ≤ b.energyRad n)
    (hprep : Prepared route K) (hK : 2 ≤ K) (hθ : 0 ≤ θ) (hκ : θ ≤ κ)
    (ht : ∀ t, PreparedBands route c.short c.long e K M (c.reduced a R β ω δ (Y t)) U d θ μ)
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
    ∃ t : b.box, b.Solves P Q (fun t => c.activeOut (Y t)) X
      (fun t => c.bandsAt a R β ω δ e K (Y t))
      (fun t => c.transfer a R β ω δ (Y t))
      (fun t => c.exponentAt a R δ (Y t)) (fun t => c.cost a R δ (Y t)) t := by
  have hv : Continuous (fun t : b.box => t.val) := continuous_subtypeVal
  exact b.extension hanchor hs hl hr hw hα hH hB hC hradius hη hsmall hjump hz hshift ha hE
    henergy (h.bands_continuous hv hwin e K) (h.active_continuous hv hwin) hx
    (h.bands_close hprep hK hθ hκ ht hl hr hp hf) (fun _ => c.bandProducts_fixed ..)
    hend hshot (h.transfer_continuous hv hwin) (h.exponent_continuous hv hwin)
    (fun t => (h.launch t).transfer_det (h.stop t)) hcap (h.account_continuous hv hwin b.E)
    heb (fun _ _ => energyUpdate_succ ..)

end Kirchhoff.Unified.Stage.Restore.Clock
