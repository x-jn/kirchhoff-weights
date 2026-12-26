module

public import Damping.TransferSteps
public import Unified.SelectQuad

@[expose] public section

/-!
# Comparing the exact sampled frequency with the rounded active one

At the marked section both are evaluated on the same integer branch.
The distance is measured in the time unit of that edge, so the error
is summable along an arbitrarily long stay.
-/

noncomputable section
namespace Damping.Transfer.Modal

open Kirchhoff.Cascade Kirchhoff.Cascade.Factors Kirchhoff.Cascade.MarkTemplates
open Kirchhoff.Weights.CutReference Kirchhoff.Weights.Old
open Kirchhoff.Unified Kirchhoff.Unified.Stage Kirchhoff.Unified.Stage.Restore
open Damping.Sparse Metric

variable {p M : ℕ} [NeZero p] {a f g β E R C J D δ T : ℝ}
    {V : Set Key} {B : Fin 4 → MarkTemplates.Return}
    {y : Key → MarkTemplates.Pair} {L : Key → ℝ} {m : MovingMarks β E B V y L}
    {P : CutAssembly.System a f g β E y L} {Z : Four m P} {b : Values p}
    {Q : Set (ℝ × ℝ)} {cl : Clock Bool p M}
    {ω : Kirchhoff.Cascade.Label → ℝ} {γ : ℝ → ℝ} {U S H : ℕ → ℝ} {Y : Run}

theorem physical_dist (h : Schedule a R U S H) (hJ : 0 ≤ J)
    (hw : ∀ l, |ω l - R * Ω a f g b l| ≤ J) (n : ℕ) :
    dist (show CutAssembly.Rates (Fin.ofNat 4 n) from active (Profile.data (Select.scaled ω R a) n))
      (rates a f g (Fin.ofNat 4 n) (Profile.factors b (n/4))) ≤ J * Waits.err U R a (n/4) := by
  have he := congrArg Prod.snd (Profile.edge_eq h.apos f g b n)
  have he' : active (edgeData a f g b n) =
      rates a f g (Fin.ofNat 4 n) (Profile.factors b (n/4)) :=
    congrArg (fun u => (show CutAssembly.Rates (Fin.ofNat 4 n) from active (Fin.ofNat 4 n,u))) he
  rw [dist_eq_norm, ← he', Waits.err,← mul_div_assoc]
  exact (Select.active_error h.rpos h.apos hw n).trans
    (div_le_div_of_nonneg_right (le_mul_of_one_le_right hJ (h.one _))
      (Waits.freq_pos h.rpos h.apos _).le)


theorem stamp_at (e : Fin M) (i : cl.Time e) :
    stamp cl.short cl.long cl.out e.val (cl.stamp e i) = i.val := by
  rw [stamp,flight,cl.stamp_eq]
  change (↑(cl.center e.val + (i.val + ↑(cl.m.left e)).toNat) : ℤ) -
    ↑(cl.center e.val + cl.m.left e) = i.val
  have := i.property.1
  omega

variable (s : Sample cl Z b Q)

theorem Sample.nominal_period (hc : Calibrated Z δ D C T J)
    (hz : ∀ j, Profile.factors b j ∈ closedBall 1 δ)
    (hq : Q ⊆ closedBall (β,E) δ)
    (e : Fin M) {i k : cl.Time e} (hi : k.val = i.val+1)
    (hs : (s.model δ).AtStep (runTrace cl β ω γ Y) a R C J T
      (C⁻¹*δ/2) U cl.short cl.long cl.out cl.N (cl.stamp e i)) :
    let d := Fin.ofNat 4 e.val
    let τ := cl.stamp e i
    let q := cl.parameters β 1 s.z e i
    Period.Close ((s.model δ).period (runTrace cl β ω γ Y) τ (s.q τ))
      (visitPeriod Z d (q,rates a f g d (Profile.factors b (e.val/4))) i.val) 0 := by
  have hh := calendar_signed cl s.frame (q := s.q) (t := s.t) (x := s.x) (v := s.v)
    (F := runTrace cl β ω γ Y) hc.room hq hz (cl.stamp e i) rfl
  rw [cl.owner_eq (cl.stamp_mem e i).1 (cl.stamp_lt hi),EdgeTypes.phase_index,
    stamp_at e i,s.q_at e hi] at hh
  exact hh.period hs

end Damping.Transfer.Modal
