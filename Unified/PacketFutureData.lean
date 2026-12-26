module

public import Unified.PacketFutureProducts
public import Damping.SpectralTransferSystem
public import Damping.SparseBox
public import Weights.PhaseData

@[expose] public section

/-!
# The future side of a packet switch

This uses the full packet stiffness in the reduced transfer, including
for an external test label. The determinant holds on the total table.
The last requested band can be truncated by the end of the clock.
-/

noncomputable section
namespace Kirchhoff.Unified.Stage.Restore.Clock.PacketSystem.Trials

open MeasureTheory Cascade Cascade.Directions Cascade.Factors Cascade.MarkTemplates
open Cascade.HalfStay (Endpoint)
open Weights.CutReference (MovingMarks Four)
open Weights.Coupled (itinerary)
open Weights.Cluster (Band Packets)
open Weights.Phase
open Weights.Old (Reference)
open Gevrey.Averaging (Admissible)
open Damping.Transfer.Modal (PacketSample)
open Damping.Sparse (Guidance FrequencyBox)
open Bootstrap (pureWeight tameSum)

variable {p M : ℕ} [NeZero p] {c : Clock Bool p M}
    {a f g β E : ℝ} {V : Set Key} {B : Fin 4 → Return}
    {v : Key → MarkTemplates.Pair} {d₀ : Key → ℝ}
    {n : MovingMarks β E B V v d₀} {P : CutAssembly.System a f g β E v d₀}
    {X : Four n P} {b : Values p} {Q : Set (ℝ × ℝ)}
    {R A D Y δ μ N α C T m J G L θ κ τ b₀ d₁ : ℝ} {K W : ℕ}
    {U : ℕ → ℝ} {γ : ℝ → ℝ} {ω : Label → ℝ} {e : ℕ → ℕ}
    {P₀ : Reference Q} {s : PacketSample c X b Q}
    {Ds : support M → Weights.Cluster.Param} {rs : support M → ℝ}
    {ν : ∀ j, Measure (Band (Ds j) (rs j))} [∀ j, IsProbabilityMeasure (ν j)]
    {sys : c.PacketSystem Ds rs ν} {Xs : Type*} [TopologicalSpace Xs]
    {fs : Xs → c.Path} {ks : Xs → ℕ → Packets Ds rs → ℝ}
    {Ls : ℕ → support M → ℝ} {Hs Bs Cs : ℝ}

local notation "route₀" => itinerary P b

theorem future_data (q : sys.Trials fs ks Ls Hs Bs Cs) (x : Xs)
    (hc : Damping.Transfer.Constants C T m J Y N) (hg : Guidance X b P₀ δ D Y μ K)
    (hf : FrequencyBox a R β G L C ω γ U c.short c.long)
    (hp : Allowed c.short c.long W c.out)
    (he : Weights.Phase.outgoing c.short c.long e = c.out)
    (hb : Damping.Transfer.Budget a R α (max G L) C T m J Y N (Real.exp (-δ)) κ U c.short c.long W)
    (hk : Damping.Transfer.Width a L⁻¹ (max G L) N (Real.exp (-δ)) θ α K)
    (hθ : θ < 1) (hS : ∀ j, c.short (j+1) ≤ a^θ * c.short j) (hα : 0 < α)
    (hh : Damping.Arcs.ceiling Hs ≤ N)
    (hd : ∀ j < c.N, Admissible N (sys.phaseTime (fs x) (ks x) j))
    (hclose : s.PacketClose R A U (sys.phasePeriod (fs x) (ks x)))
    (ht : 2*Y^2 * (max 1 A * (2 * tameSum (pureWeight c.m a R U c.short c.long c.out)
      s.params s.Y s.refState)) ≤ 1)
    (hband : PreparedBands route₀ c.short c.long e K M
      (sys.external a R β γ ω (fs x) (ks x)) b₀ d₁ τ μ)
    (i : Label) (hl : removeEdge i+1 ≤ M)
    (w : Plane) (hw : ‖w‖ = 1) (hw' : Endpoint ((route₀).U i (removeEdge i+1)) .future w) :
    let A₀ := sys.external a R β γ ω (fs x) (ks x)
    Passive.FutureData (A₀ i) (sys.phaseTime (fs x) (ks x))
      (futureDivisors route₀ c.short c.long e K M A₀ i) w
      (futureStart c.short c.long e i) (futureStop c.short c.long e K M i)
      (middle c.short c.long e M) b₀ d₁ α (c.short i.1) := by
  refine hband.future_data hg.route hl hw hw' (sys.external_det _ _ _ _ _ _ _ i)
    (fun j _ => (sys.phaseTime_mem _ _ j).1) ?_
  have hz := (hf.at_node (cl := c) 0).schedule
  have hv := fun j hj => q.phaseValid x hj hh (hd j hj)
  rw [futureStop,common_middle,he]
  apply hclose.future_products hc hg hz hp hb hk (hf.labels i) hθ hS hα hv ht
  unfold endMark
  rcases le_total M (4*(i.1+K+1)) with h₁|h₂
  · exact .inl (by rw [min_eq_right h₁])
  · exact .inr (by rw [min_eq_left h₂])

end Kirchhoff.Unified.Stage.Restore.Clock.PacketSystem.Trials
