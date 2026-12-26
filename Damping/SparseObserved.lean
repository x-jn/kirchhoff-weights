module

public import Damping.SparseRates
public import Unified.RestoreClock

@[expose] public section

/-!
# Expanding past data for a slot of the signed clock

The comparison estimates concern a family of actual reduced transfers.
Their uniform constants are fixed before the frequency scale, the clock
and the length of the prefix are chosen.
-/

noncomputable section
namespace Damping.Sparse

open Kirchhoff.Cascade Kirchhoff.Cascade.Directions Kirchhoff.Cascade.EdgeTypes
open Kirchhoff.Cascade.PassiveRoute
open Kirchhoff.Cascade.MarkedFrames (Block)
open Kirchhoff.Cascade.Trial.Active (Periods)
open Kirchhoff.Weights.Phase Kirchhoff.Weights.Inverse
open Kirchhoff.Unified.Stage Kirchhoff.Unified.Stage.Passive
open Kirchhoff.Unified.Stage.Restore
open Real

variable {r : HalfStay.Route} {K M W : ℕ} {A₀ A B c d η ε μ θ : ℝ}

/-- A single choice of constants produces the full line estimates on
all observed paths passing the transversality test. -/
def LineTest (r : HalfStay.Route) (K : ℕ) (A₀ η B c θ ε : ℝ) : Prop :=
  ∀ (μ : ℝ) (S H : ℕ → ℝ) (e : ℕ → ℕ) (M : ℕ) (T : Label → ℕ → Op),
    Observations r S H e K M T A₀ ε μ → RoutePass r S H e T K M η →
    ∀ i, BothEnds r S H e K M i (T i) (divisors r S H e T i) B c θ

theorem line_test (hr : Prepared r K) (hK : 2 ≤ K) (hA : 1 ≤ A₀)
    (hη : 0 < η) (ha : Adjacent r K η) :
    ∃ B c : ℝ, 1 ≤ B ∧ 0 < c ∧ ∀ θ : ℝ, 0 < θ →
      ∃ ε : ℝ, 0 < ε ∧ LineTest r K A₀ η B c θ ε :=
  observed_lines hr (by omega) hA hη ha

variable {σ : Type} {p : ℕ} [NeZero p] (cl : Clock σ p M)
    {left right : Periods (S (p := p) (σ := σ))}
    {U : Label → ℕ → Op} {D : ℕ → ℝ}

/-- The inner vector in the signed chart is the unstable endpoint of
the very period used in the model. -/
theorem past_slot_inner (z : cl.Slot) (hz : z.future = false)
    (hK : 2 ≤ K) (hr : Prepared r K) (hl : ∀ k j, Block (left k j))
    (heq : r.U (cl.slotLabel z) (introEdge (cl.slotLabel z)) =
      ofPairOp (left (cl.m.kind z.edge) z.pair))
    (hne : introEdge (cl.slotLabel z) ≠ 0) :
    r.model.Inner (cl.slotLabel z) .past (z.vector left right) := by
  have hn (i : Label) (h : introEdge i ≠ 0) :
      Kirchhoff.Cascade.BandLimit.Model.size K M i .past ≠ 0 := by
    rw [Kirchhoff.Cascade.BandLimit.Model.size,past_card]
    obtain ⟨l,d⟩ := i
    cases d <;> simp only [introEdge] at * <;> omega
  apply HalfStay.Route.inner hr.returns (hn _ hne)
  change HalfStay.Endpoint (r.U (cl.slotLabel z) (introEdge (cl.slotLabel z))) .past _
  rw [heq,Slot.vector,ite_eq_right (by simp [hz])]
  exact ((hl _ _).endpoint .past).2.2

/-- The band endpoint is the physical introductory node. -/
theorem observed_past_slot (z : cl.Slot) (hz : z.future = false)
    (hne : cl.slotLabel z ≠ (1,.F))
    (hp : Allowed cl.short cl.long W cl.out)
    (hK : 2 ≤ K) (hr : PreparationRate r μ) (hμ : 0 ≤ μ)
    (ht : LineTest r K A₀ η B c θ ε)
    (ho : Observations r cl.short cl.long (excess cl.short cl.long cl.out) K M U A₀ ε μ)
    (hpass : RoutePass r cl.short cl.long (excess cl.short cl.long cl.out) U K M η)
    (hv : ‖z.vector left right‖ = 1)
    (hin : introEdge (cl.slotLabel z) ≠ 0 → r.model.Inner (cl.slotLabel z) .past
      (z.vector left right))
    (hd : ∀ j < cl.N, D j ≤ d)
    (hf : ProductBound (U (cl.slotLabel z)) 0
      (pastStart cl.short cl.long (excess cl.short cl.long cl.out) K (cl.slotLabel z))
      (A * exp (μ/4/64 * cl.long ((cl.slotLabel z).1-1)))) :
    let s := pastStart cl.short cl.long (excess cl.short cl.long cl.out) K (cl.slotLabel z)
    ∃ G : ℕ → ℝ, s ≤ z.inner ∧
      PastData (U (cl.slotLabel z)) D G (z.vector left right) s z.inner A B c d μ (μ/4)
        (cl.long ((cl.slotLabel z).1-1)) ∧
      exp (2*μ*cl.long ((cl.slotLabel z).1-1)) ≤ divisor G 0 (z.inner-s) := by
  have hm := mem_support.mp (cl.slotLabel_mem z)
  have hi : 1 ≤ (cl.slotLabel z).1 := by rw [(cl.slotLabel_intro z hz).1]; omega
  have hb := ht _ _ _ _ _ _ ho hpass (cl.slotLabel z)
  rw [cl.past_inner z hz,Clock.center,← pastStop_eq hp]
  refine ⟨_,past_of_observations hK hr hμ ho hb hi hne hm.le hv hin ?_ hf⟩
  rw [pastStop_eq hp]
  exact fun j hj => hd j (hj.trans (cl.strict hm))

end Damping.Sparse
