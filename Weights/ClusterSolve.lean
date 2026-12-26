module

public import Weights.ClusterMotion
public import Unified.RestoreBands

@[expose] public section

/-!
# Finite-dimensional fixed point with spectral reconstruction

The unknown lies in the finite box of labelled coordinates and energy
levels. Every packet curve in the equations is computed as a function
of that unknown. The active inverse and the two passive boundary
tests use the same band table.
-/

noncomputable section

namespace Kirchhoff.Unified.Stage.Restore.Clock.PacketSystem

open MeasureTheory Cascade Cascade.EdgeTypes Cascade.PassiveRoute
open Cascade.Directions (Op ofPairOp)
open Cascade.Trial.Active (Periods)
open Cascade.MarkedFrames (Block)
open Cascade.UniformInverse (Operator)
open Weights.Inverse Weights.Phase
open Weights.Cluster (Param Packets Band energyFactor energyFactor_nonneg tolerance tolerance_pos)

variable {σ : Type} {p M K : ℕ} [NeZero p] {c : Clock σ p M}
  {D : support M → Param} {r : support M → ℝ}
  {ν : ∀ j, Measure (Band (D j) (r j))} [∀ j, IsProbabilityMeasure (ν j)]
  {g : c.PacketSystem D r ν} {L : ℕ → support M → ℝ}
  {b : c.Box} {stop : b.box → ℕ → Packets D r → ℝ}
  {a B H C η κ U d θ μ h₀ b₀ c₀ : ℝ}
  {P Q : Periods (S (p := p) (σ := σ))}
  {A : ∀ k : EdgeTypes.K p σ, ℤ → Operator (S k)}
  {X : b.box → c.State} {route : HalfStay.Route} {e : ℕ → ℕ}

theorem bandProducts_matrix {z : c.Path} {w : ℕ → Packets D r → ℝ}
    {table : Label → ℕ → Op} (h : ∀ l ∈ support M, table l = g.matrix z w l) :
    c.bandProducts e K table = c.bandProducts e K (g.matrix z w) := by
  funext n j
  have hm (v : Bool) : kept p c.tag n.val v j ∈ support M :=
    active_subset n.isLt (kept_active p c.tag n.val v j)
  simp only [bandProducts,pastProduct,futureProduct,h _ (hm false),h _ (hm true)]

theorem bands_close (z : c.Path) (w : ℕ → Packets D r → ℝ)
    (hr : Prepared route K) (hK : 2 ≤ K) (hθ : 0 ≤ θ) (hκ : θ ≤ κ)
    {table : Label → ℕ → Op} (h : ∀ l ∈ support M, table l = g.matrix z w l)
    (ht : PreparedBands route c.short c.long e K M table U d θ μ)
    (hl : ∀ k j, Block (P k j)) (hq : ∀ k j, Block (Q k j))
    (hp : ∀ i : c.Slot, i.future = false →
      route.U (c.slotLabel i) (introEdge (c.slotLabel i)) = ofPairOp (P (c.m.kind i.edge) i.pair))
    (hf : ∀ i : c.Slot, i.future = true →
      route.U (c.slotLabel i) (removeEdge (c.slotLabel i)+1) = ofPairOp (Q (c.m.kind i.edge) i.pair)) :
    BandsClose c.m P Q (c.bandProducts e K (g.matrix z w)) κ := by
  rw [← bandProducts_matrix h]
  intro i j
  obtain ⟨hdet,hdet',hu,hv⟩ := c.bandProducts_close hr hK hθ ht
    (fun l hl s => by rw [h l hl]; exact g.matrix_det z w l s) hl hq hp hf i j
  exact ⟨hdet,hdet',hu.trans hκ,hv.trans hκ⟩

theorem Trials.solve (q : g.Trials (fun t : b.box => t.val) stop L h₀ b₀ c₀)
    (hanchor : b.Anchored) (hs : BandEstimate c.m I A P Q a b.α κ C)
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
    {table : b.box → Label → ℕ → Op}
    (htable : ∀ t : b.box, ∀ l ∈ support M, table t l = g.matrix t.val (stop t) l)
    (ht : ∀ t : b.box, PreparedBands route c.short c.long e K M (table t) U d θ μ)
    (hp : ∀ i : c.Slot, i.future = false →
      route.U (c.slotLabel i) (introEdge (c.slotLabel i)) = ofPairOp (P (c.m.kind i.edge) i.pair))
    (hf : ∀ i : c.Slot, i.future = true →
      route.U (c.slotLabel i) (removeEdge (c.slotLabel i)+1) = ofPairOp (Q (c.m.kind i.edge) i.pair))
    (hx : Continuous X)
    (hend : ∀ t : b.box, EndComparisons c.m I P Q b.α b.w
      (c.bandProducts e K (g.matrix t.val (stop t))) b.Y₀ (X t) (budget H B))
    (hshot : ∀ t : b.box, Shots c.m I A b.α b.w b.Y₀ t.val.1 (c.report (g.response t.val (stop t))) H B η)
    (hcap : b.Caps P Q (fun t => c.bandProducts e K (g.matrix t.val (stop t))) X
      (fun t => g.transfer t.val (stop t)) (fun t => g.exponent t.val (stop t)))
    (heb : ∀ t : b.box, b.EnergyBounds (energyUpdate b.E (g.cost t.val (stop t)) c.N))
    (hzero : ∀ t : b.box, ∀ i < c.N, (g.response t.val (stop t) i (c.omitted (i+1))).1 = 0)
    (hcross : ∀ t : b.box, ∀ i < c.N, 3 * tolerance (r (c.marked g.start (i+1))) ≤
      g.θ (i+1) * (g.response t.val (stop t) i (c.omitted (i+1))).2) :
    ∃ t : b.box, b.Solves P Q (fun y => c.report (g.response y.val (stop y))) X
      (fun y => c.bandProducts e K (g.matrix y.val (stop y)))
      (fun y => g.transfer y.val (stop y)) (fun y => g.exponent y.val (stop y))
      (fun y => g.cost y.val (stop y)) t ∧ c.energyAt t.val 0 = b.E ∧
      (c.packetPath t.val (stop t)).Agreement g.elastic g.damping g.time
        (c.marked g.start) g.θ c.N := by
  have hbands := c.continuous_bandProducts e K
    (U := fun t : b.box => g.matrix t.val (stop t)) q.matrix_continuous
  obtain ⟨t,ht'⟩ := b.extension hanchor hs hl hr hw hα hH hB hC hradius hη hsmall
    hjump hz hshift ha hE henergy hbands q.report_continuous hx
    (fun t => bands_close t.val (stop t) hprep hK hθ hκ (htable t) (ht t) hl hr hp hf)
    (fun _ => c.bandProducts_fixed ..) hend hshot q.transfer_continuous q.exponent_continuous
    (fun t => g.transfer_det t.val (stop t)) hcap (q.account_continuous b.E)
    heb (fun _ _ => energyUpdate_succ ..)
  obtain ⟨heq,h₀⟩ := g.equations_of_solves q.frequency ht'
  have hmargin : 0 ≤ c.margin g.β t.val 0 :=
    (mul_nonneg (energyFactor_nonneg _ _)
      (Finset.sum_nonneg fun _ _ => (Weights.Cluster.tolerance_pos _).le)).trans (q.reserve t 0 g.start)
  refine ⟨t,ht',h₀,g.agreement heq (q.scale t) ?_ hmargin q.sign
    (fun i hi => q.duration i hi t) (hzero t) (hcross t)⟩
  exact le_trans (add_le_add (add_le_add le_rfl ((q.window t).energy 0 g.start)) le_rfl)
    q.ceiling

end Kirchhoff.Unified.Stage.Restore.Clock.PacketSystem
