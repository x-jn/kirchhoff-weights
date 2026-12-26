module

public import Unified.PacketPastArc
public import Unified.PacketPastFast
public import Unified.PacketPastWeight
public import Unified.StagePassiveBox
public import Damping.SpectralTrialCompare
public import Damping.SpectralTransferSystem
public import Damping.TransferProducts

@[expose] public section

/-!
# Fast transfers of true packet trials

Every fast comparison ends before or at the start of the new edge.
Only old periods and the trial itself enter the jump bound.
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

open Cascade.Products Damping.Waits
open Weights.Old (Controlled)
open Weights.Phase (ProductBound)
open Finset (mem_Ico)

namespace Trials

theorem past (q : g.Trials f k L H B C) (x : X)
    (hc : Constants H T m J Y M) (hw : Ready a R α U c.short c.long K)
    (hp : Allowed c.short c.long W c.out)
    (hb : Budget a R α G H T m J Y M r₀ ε U c.short c.long W)
    (hk : Width a c₀ G M r₀ θ α K) (ht : g.T ≤ T) (hm : g.Moments H L)
    (hs : 2 * |(1+M)*I| * amplitude a α W * total a R U c.long ≤ 1)
    (hold : ∀ u < c.center N, g.TracksPeriod (f x) (k x) u M
      (I*c.trialWeight a R α U K u) (P u))
    (hj : ∀ u, u+1 < c.center N → (P u).curve 1 = (P (u+1)).curve 0)
    (i : Label) (hi : Modal.Label a R β G c₀ (ω i) γ U i.1)
    (hl : K < i.1) (hend : t ≤ c.center (4*(i.1-K))) (hst : s ≤ t) (htn : t ≤ c.center N) :
    Controlled (pastConst (2*M) a c₀ * Real.exp (pastConst (2*M) a c₀ * a⁻¹^K * c.long (i.1-1)))
      (segment (reducedStep (g.phasePeriod (f x) (k x)) a R (ω i)
        (Real.sqrt β * γ (ω i) / ω i) c.short c.long c.out) s (t-s)) := by
  have hu (u : ℕ) (h : u ∈ Finset.Ico s t) : u < c.center N := (mem_Ico.mp h).2.trans_le htn
  have hn := c.strict (Nat.lt_succ_self N)
  have hv := hi.shear hw.toSchedule hb
  exact near_past (A := g.fastArc (f x) (k x)) (P := P)
    (E := fun u => (1+M)*(I*c.trialWeight a R α U K u))
    hw.toSchedule hp hb.wait hl ((by decide : 1 ≤ 2).trans hk.large)
    hi.low hc.large (small_shear hc.large hv) hk.fast hi.lower hend hst
    (fun u h => q.fast_valid x ((hu u h).trans hn) hm hc.bound (ht.trans hc.stop) hc.curvature hv)
    (fun u h => q.phaseClose x ((hu u h).trans hn) hc.bound (hold _ (hu u h)))
    (fun u _ h => hj _ (h.trans_le htn)) (hw.packet_jump hp htn hs)

theorem past_products (q : g.Trials f k L H B C) (x : X)
    (hc : Constants H T m J Y M) (hw : Ready a R α U c.short c.long K)
    (hp : Allowed c.short c.long W c.out)
    (hb : Budget a R α G H T m J Y M r₀ ε U c.short c.long W)
    (hk : Width a c₀ G M r₀ θ α K) (ht : g.T ≤ T) (hm : g.Moments H L)
    (hs : 2 * |(1+M)*I| * amplitude a α W * total a R U c.long ≤ 1)
    (hold : ∀ u < c.center N, g.TracksPeriod (f x) (k x) u M
      (I*c.trialWeight a R α U K u) (P u))
    (hj : ∀ u, u+1 < c.center N → (P u).curve 1 = (P (u+1)).curve 0)
    (i : Label) (hi : Modal.Label a R β G c₀ (ω i) γ U i.1)
    (hend : t ≤ c.center (4*(i.1-K))) (htn : t ≤ c.center N) :
    ProductBound (g.external a R β γ ω (f x) (k x) i) 0 t
      (pastConst (2*M) a c₀ * Real.exp (α/64 * c.long (i.1-1))) := by
  have ha := Modal.pastConst_one hc.large a c₀
  have hH := hw.Hnonneg (i.1-1)
  have hα := hw.alpha
  by_cases hl : K < i.1
  · refine plane_bound (T := reducedStep (g.phasePeriod (f x) (k x)) a R (ω i)
      (Real.sqrt β * γ (ω i) / ω i) c.short c.long c.out)
      (htn.trans (c.strict (Nat.lt_succ_self N)).le) ?_
    intro v w _ hv hwt
    have h := q.past x hc hw hp hb hk ht hm hs hold hj i hi hl
      (hwt.trans hend) hv (hwt.trans htn)
    exact h.mono (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hk.past hH)) (zero_le_one.trans ha))
  · have ht₀ : t = 0 := by
      rw [Nat.sub_eq_zero_of_le (not_lt.mp hl),Nat.mul_zero,c.center_zero] at hend
      exact Nat.eq_zero_of_le_zero hend
    rw [ht₀]
    exact (ProductBound.empty _ _).mono
      (one_le_mul_of_one_le_of_one_le ha (Real.one_le_exp (by positivity)))

end Trials
end Kirchhoff.Unified.Stage.Restore.Clock.PacketSystem
