module

public import Unified.PacketFutureLong
public import Unified.PacketFutureTame

@[expose] public section

/-!
# Slow products along a measured packet path

For each external test frequency, the same coefficient gives the
forward map with loss and the two directions of the reduced map. The
entire scale dependence of the long halves is in the tame sum.
-/

noncomputable section
namespace Damping.Transfer.Modal.PacketSample

open Kirchhoff.Cascade Kirchhoff.Cascade.Factors Kirchhoff.Cascade.MarkTemplates
open Kirchhoff.Weights.CutReference (MovingMarks Four rates)
open Kirchhoff.Weights.Old (Period Readings visitPeriod)
open Kirchhoff.Unified.Stage Kirchhoff.Unified.Stage.Restore
open Kirchhoff.Cascade.Products
open Kirchhoff.Weights.Old (Reference Controlled)
open Kirchhoff.Weights.Phase (ProductBound)
open Kirchhoff.Unified.Stage.Bootstrap (pureWeight tameSum)
open Damping.Waits Damping.Sparse

variable {p M : ℕ} [NeZero p] {c : Clock Bool p M}
    {a f g β E : ℝ} {V : Set Key} {B : Fin 4 → Return}
    {v₀ : Key → MarkTemplates.Pair} {d₀ : Key → ℝ}
    {n : MovingMarks β E B V v₀ d₀} {P : CutAssembly.System a f g β E v₀ d₀}
    {X : Four n P} {b : Values p} {Q : Set (ℝ × ℝ)}
    {R A D Y δ μ N α C T m J G L θ κ ω : ℝ} {K W j l u v : ℕ}
    {U : ℕ → ℝ} {γ : ℝ → ℝ} {Z : ℕ → Period}
    {P₀ : Reference Q} {s : PacketSample c X b Q}

variable (h : s.PacketClose R A U Z)
    (hc : Constants C T m J Y N) (hg : Guidance X b P₀ δ D Y μ K)
    (hw : Schedule a R U c.short c.long) (hp : Allowed c.short c.long W c.out)
    (hb : Budget a R α G C T m J Y N (Real.exp (-δ)) κ U c.short c.long W)
    (hk : Width a L G N (Real.exp (-δ)) θ α K)
    (hi : Modal.Label a R β G L ω γ U l)
    (hθ : θ < 1) (hS : ∀ j, c.short (j+1) ≤ a^θ * c.short j) (hα : 0 < α)
    (hv : ∀ j < c.N, Period.Valid N (Z j))
    (ht : 2*Y^2 * (max 1 A * (2 * tameSum (pureWeight c.m a R U c.short c.long c.out)
      s.params s.Y s.refState)) ≤ 1)
include h hc hg hw hp hb hk hi hθ hS hα hv ht

theorem PacketClose.future
    (hs : c.center (4*(l+K+1)) ≤ u) (huv : u ≤ v) (hvn : v ≤ c.N) :
    let T₀ := reducedStep Z a R ω (Real.sqrt β * γ ω / ω) c.short c.long c.out
    let d := physicalLoss Z a R (Real.sqrt β * γ ω) c.short c.long c.out
    let B₀ := cutoff α c.short l ^ (-(1/4) : ℝ)
    Controlled B₀ (segment T₀ u (v-u)) ∧
      ‖segment (withLoss T₀ d) u (v-u)‖ ≤ B₀ ∧
      ∀ x, Kirchhoff.Weights.Old.length (segment (withLoss T₀ d) u (v-u) x) ≤
        B₀ * Kirchhoff.Weights.Old.length x := by
  have hread := PacketClose.local_read hg h hw hc.valid hv
  exact tame_future (X := s.packetRead R A U Z) (γ := γ) (β := β)
    hw hθ hS hp hb.wait hread hg.regular hc.valid hc.period hc.high
    (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hg.room.positive))
    (s.packet_weight hw A Z) ht hi.beta (zero_le_one.trans hi.box)
    (hi.pos hw) hi.inverse hi.upper hi.sign hi.ceiling hb.shear hα hk.slow_only hk.future
    hb.start hs huv hvn

theorem PacketClose.future_products (hs : j = c.N ∨ c.center (4*(l+K+1)) ≤ j) :
    ProductBound (plane (reducedStep Z a R ω (Real.sqrt β * γ ω / ω)
      c.short c.long c.out) c.N) j c.N (Real.exp (α/16 * c.short l)) := by
  rcases hs with rfl|hs
  · have h₀ := zero_le_one.trans (hw.Sle l)
    exact (ProductBound.empty _ _).mono (Real.one_le_exp (by positivity))
  rw [show α/16*c.short l = α*c.short l/16 by ring, inv_cutoff_future]
  refine plane_bound le_rfl ?_
  exact fun _ _ h₁ h₂ h₃ =>
    (h.future hc hg hw hp hb hk hi hθ hS hα hv ht (hs.trans h₁) h₂ h₃).1

end Damping.Transfer.Modal.PacketSample
