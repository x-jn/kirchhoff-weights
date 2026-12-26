module

public import Unified.BootstrapOrbit
public import Unified.SelectIndices
public import Damping.SparseTrace

@[expose] public section

/-!
# The physical periods in the chronological parameter coordinates

The modal comparison takes place on a common extension. Agreement
through the stop transfers the period to the specified physical run.
The reference parameter is read again at every return.
-/

noncomputable section
namespace Kirchhoff.Unified.Stage.Bootstrap

open Cascade Cascade.EdgeTypes Cascade.Factors Cascade.MarkTemplates
open Restore Metric Weights.CutReference Damping.Sparse
open Weights.Old (Period)
open Damping.Arcs (stiffness ceiling)
open Damping.Waits (err nodeGen_of_edge)

variable {p M W : ℕ} [NeZero p] {c : Clock Bool p M}
    {a f g β E R α μ A T d ν D δ D₀ ξ C N ψ η L : ℝ}
    {V : Set Key} {B : Fin 4 → Return} {y : Key → Pair} {T₀ : Key → ℝ}
    {n : MovingMarks β E B V y T₀} {P : CutAssembly.System a f g β E y T₀}
    {X : Four n P} {b : Values p} {hf : ∀ v, (P v).b.frame = CutFrame.frame v}
    {ω : Label → ℝ} {γ : ℝ → ℝ} {U τ : ℕ → ℝ} {z : c.Path}
    {r : Restore.Run} {Y : Unit → Restore.Run} {e₀ : ℕ → ℕ}

theorem Dynamics.same_period
    (h : Dynamics c a R α β E A T U ω (dragOf β ω γ) 1 z r)
    (ha : 0 < a) (hR : 0 < R) (hβ : 0 < β)
    (hg : OnGate c P b hf d r) (hτ : c.Centers P b hf τ)
    (hpass : c.Passage a R β ω (dragOf β ω γ) 1 (fun _ => T) τ (fun _ => d) (fun _ => ν)
      (fun _ : Unit => z) Y)
    {s : ℕ} (hs : s < c.N) :
    Damping.Transfer.physical (stiffness (support M) β (r.x s)) (r.D s) =
      Damping.Transfer.physical ((runTrace c β ω γ (Y ())).coefficient s) ((Y ()).D s) := by
  obtain ⟨heq,hag⟩ := h.same_step ha hR hβ (hg.at_centers hτ) hpass hs
  rw [← heq]
  exact congrArg (fun Q => Period.ofPhysical Q (r.D s))
    (hag.curve (h.stopped.duration hs).1.le β)

theorem Dynamics.periods
    (h : Dynamics c a R α β E A T U ω (dragOf β ω γ) 1 z r)
    (hs : OrbitScale a R α β E A T η ψ L D W U c.short c.long)
    (hp : Allowed c.short c.long W c.out)
    (hc : CutAssembly.selectedFamily P B δ D₀ μ b hf)
    (hδ : 0 < δ) (hd : d ≤ δ)
    (hg : OnGate c P b hf d r) (hτ : c.Centers P b hf τ)
    (hpass : c.Passage a R β ω (dragOf β ω γ) 1 (fun _ => T) τ (fun _ => d) (fun _ => ν)
      (fun _ : Unit => z) Y)
    (ho : c.out = Weights.Phase.outgoing c.short c.long e₀)
    (hη : η ≤ ξ/2) (hN : N⁻¹ ≤ δ) (hT : T ≤ N)
    (hstep : ∀ j (i i' : c.Time j), i'.val = i.val + 1 →
      let s := c.stamp j i
      let Z := Select.connectionPeriod X ω R j.val (c.parameters β 1 z j i) i.val
      Period.Valid N Z ∧ Period.Close Z
        (Damping.Transfer.physical ((runTrace c β ω γ (Y ())).coefficient s) ((Y ()).D s))
        (C * radius a R U c.short c.long c.out s)) :
    Select.StoppedPeriods X c ω R U e₀ r (ceiling (control a β E A)) N
      (max (variation a β E A T) C) ξ := by
  have hr := hs.physical
  obtain ⟨_,hQ,_,hΔ⟩ := h.estimates hr hp
  refine Select.StoppedPeriods.of_signed ho (c.parameters β 1 z) ?_ ?_ ?_
  · intro j i
    rw [← dist_eq_norm]
    exact (mem_closedBall.mp (hQ j i)).trans ((min_le_left ..).trans hη)
  · intro j i i' hi
    rw [← dist_eq_norm,dist_comm]
    have hh := hΔ j i i' hi
    change _ ≤ radius a R U c.short c.long c.out (c.stamp j i) * _ at hh
    rw [radius,nodeGen_of_edge _ _ _ (c.stamp_mem j i).1 (c.stamp_lt hi),mul_comm] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right (le_max_left ..) (hr.errpos _).le)
  · intro j i i' hi s Z Q
    have ht := c.source_lt j hi
    obtain ⟨_,hw,_⟩ := h.controls hr s ht
    obtain ⟨hv,hc'⟩ := hstep j i i' hi
    have hl := (hτ.lower hc hδ hd s ht).trans (hg.at_centers hτ s ht).1
    refine ⟨hw.control,⟨hN.trans hl,(h.time s ht).trans hT⟩,hv,?_⟩
    unfold Q
    rw [h.same_period hr.apos hr.rpos hr.beta hg hτ hpass ht]
    apply hc'.mono
    rw [radius,nodeGen_of_edge _ _ _ (c.stamp_mem j i).1 (c.stamp_lt hi)]
    exact mul_le_mul_of_nonneg_right (le_max_right ..) (hr.errpos _).le

end Kirchhoff.Unified.Stage.Bootstrap
