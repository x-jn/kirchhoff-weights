module

public import Unified.PacketPastTrial
public import Weights.PhaseData

@[expose] public section

/-!
# Prepared data on the past side of a packet switch

The exterior stops at an old mark. The long divisor is retained
unless the test label is the first F label.
-/

noncomputable section

namespace Kirchhoff.Unified.Stage.Restore.Clock.PacketSystem

open MeasureTheory Set Cascade Weights.Cluster
open Damping.Transfer

variable {σ : Type} {p N : ℕ} [NeZero p] {c : Clock σ p (N+1)}
    {D : support (N+1) → Param} {r : support (N+1) → ℝ}
    {ν : ∀ j, Measure (Band (D j) (r j))} [∀ j, IsProbabilityMeasure (ν j)]
    {g : c.PacketSystem D r ν} {X : Type*} [TopologicalSpace X] {f : X → c.Path}
    {k : X → ℕ → Packets D r → ℝ} {L : ℕ → support (N+1) → ℝ}
    {H B C M : ℝ} {K W s t : ℕ}
    {a R β G c₀ α T m J Y r₀ I ε θ : ℝ} {U : ℕ → ℝ}
    {P : ℕ → Weights.Old.Period} {γ : ℝ → ℝ} {ω : Label → ℝ}

open Cascade.Directions Cascade.PassiveRoute
open Cascade.HalfStay (Endpoint)
open Weights.Phase

namespace Trials

variable {A₀ B₀ c₁ d₁ τ μ : ℝ} {e : ℕ → ℕ} {z : HalfStay.Route}

theorem past_data (q : g.Trials f k L H B C) (x : X)
    (hc : Constants H T m J Y M) (hw : Ready a R α U c.short c.long K)
    (hp : Allowed c.short c.long W c.out)
    (hb : Budget a R α G H T m J Y M r₀ ε U c.short c.long W)
    (hk : Width a c₀ G M r₀ θ α K) (ht : g.T ≤ T) (hm : g.Moments H L)
    (hs : 2 * |(1+M)*I| * amplitude a α W * total a R U c.long ≤ 1)
    (hold : ∀ u < c.center N, g.TracksPeriod (f x) (k x) u M
      (I*c.trialWeight a R α U K u) (P u))
    (hj : ∀ u, u+1 < c.center N → (P u).curve 1 = (P (u+1)).curve 0)
    (he : Weights.Phase.outgoing c.short c.long e = c.out)
    (hz : Prepared z K) (hr : PreparationRate z μ) (hμ : 0 ≤ μ)
    (hA : pastConst (2*M) a c₀ ≤ A₀) (hd : T ≤ d₁)
    (hband : PreparedBands z c.short c.long e K (N+1)
      (g.external a R β γ ω (f x) (k x)) B₀ c₁ τ μ)
    (i : Label) (hi : Modal.Label a R β G c₀ (ω i) γ U i.1)
    (hm' : introEdge i < N+1) (hl : 1 ≤ i.1)
    (v : Plane) (hv : ‖v‖ = 1) (hv' : Endpoint (z.U i (introEdge i)) .past v) :
    let A := g.external a R β γ ω (f x) (k x)
    let l := pastStart c.short c.long e K i
    let r' := pastStop c.short c.long e i
    let d := pastDivisors z c.short c.long e K A i
    Passive.PastData (A i) (g.phaseTime (f x) (k x)) d v l r' A₀ B₀ c₁ d₁ μ α
      (c.long (i.1-1)) ∧
    (i ≠ (1,Letter.F) → Real.exp (2*μ*c.long (i.1-1)) ≤ divisor d 0 (r'-l)) := by
  have hstop : pastStop c.short c.long e i ≤ middle c.short c.long e N :=
    (middle_strict _ _ _).monotone (Nat.le_of_lt_succ hm')
  have hstart := (past_order _ _ _ (by have := hk.large; omega : 1 ≤ K) i).trans hstop
  refine hband.past_data hz hk.large hl hm'.le hr hμ hv hv'
    (g.external_det _ _ _ _ _ _ _ i)
    (fun j _ => (g.phaseTime_mem _ _ j).2.trans (ht.trans hd)) ?_
  rw [pastStart,common_middle,he] at hstart ⊢
  exact (q.past_products x hc hw hp hb hk ht hm hs hold hj i hi le_rfl hstart).mono
    (mul_le_mul_of_nonneg_right hA (Real.exp_pos _).le)

end Trials
end Kirchhoff.Unified.Stage.Restore.Clock.PacketSystem
