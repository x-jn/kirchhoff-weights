module

public import Unified.StageMatrix
public import Unified.StageSample

@[expose] public section

/-!
# The physical matrices of one sampled period

The restoring scalar is kept on both sides. The model uses the
target on the flight, which has elapsed index exactly the number
of outgoing returns.
-/

noncomputable section
namespace Kirchhoff.Unified.Stage.Restore.Clock.Sample

open Cascade Cascade.Directions Finset Damping.Waits Damping.Arcs
open Damping.Transfer.Modal (Trace)

variable {σ : Type} {p M K W j : ℕ} {c : Clock σ p (M+1)}
    {g : Forecast.Start} {a R α μ : ℝ} {V : ℕ → ℝ} {e : ℕ → ℕ}
    {F : Trace Label} {A : Label → ℕ → Op} {z : HalfStay.Route} {q : Passive.Constants}
    {x : Loss.New M} (h : c.Sample g a R K F j x)

include h

theorem model_matrix (i : Label) : x.modelMatrix i =
    Forecast.onEdgeMap g.b g.P g.Q g.z (c.out M) i (c.center M) j := by
  rw [Loss.New.modelMatrix,h.orbit,h.data,Forecast.leg,Forecast.mark,Forecast.onEdgeMap,
    Forecast.orbitAt]
  split <;> rw [Oop,Forecast.advance,Rop,neg_mul] <;> rfl

variable (u : Passive.PreparedTrial q a R α μ V c.short c.long e K W (M+1) F A z)
  (he : c.out = Weights.Phase.outgoing c.short c.long e)
include u he

theorem actual_matrix {i : Label} (hi : introEdge i < M+1) :
    Passive.physical (A i) (exponent a R F.base (F.friction (F.frequency i))
      c.short c.long c.out F.duration) j = x.actualMatrix i := by
  have hd : damping a R F.base (F.friction (F.frequency i)) c.short c.long c.out j =
      x.b.ρ i * x.b.tilt i :=
    (h.drag ((u.bounds i hi).pos u.uniform.damping.toReady.toSchedule)).symm
  have hj : j < Damping.Waits.middle c.short c.long c.out (M+1) := (mem_Ico.mp h.edge).2
  rw [Passive.physical,exponent,hd,u.reduced i hi,Weights.Phase.common_middle,← he,
    Trace.plane,Damping.Transfer.plane_eq _ hj,Loss.New.actualMatrix,Oop,map_smul,
    neg_mul,h.time,h.coeff,Trace.reduced,Damping.Transfer.reducedStep,h.node,h.data,h.scale,
    Trace.period,Damping.Transfer.physical,Rop,Forecast.edge,Forecast.physical]

theorem discrepancy {i : Label} (hi : introEdge i < M+1) {U T δ : ℝ}
    (hs : x.Sampling U T α c.short) (hd : x.Difference δ)
    (hC : 2 * Passive.price U T * u.B ≤ q.L) :
    ‖Passive.physical (A i) (exponent a R F.base (F.friction (F.frequency i))
      c.short c.long c.out F.duration) j -
      Forecast.onEdgeMap g.b g.P g.Q g.z (c.out M) i (c.center M) j‖ ≤
      q.L * Damping.Waits.freq R a i.1 * err V R a (M/4) * δ := by
  rw [h.actual_matrix u he hi,← h.model_matrix]
  have hw := u.uniform.damping.toReady.toSchedule
  have hb := u.bounds i hi
  have hω := hb.pos hw
  have h₀ : 0 ≤ x.b.d i := by
    rw [h.drag hω]
    exact hw.damping_nonneg hb.sign _ _ _
  have hk : |x.b.tilt i| ≤ 1 := by
    rw [h.data,h.scale]
    exact Damping.Transfer.small_shear u.constants.large (hb.shear hw u.budget)
  refine x.matrix_bound hs hd h₀ hk hw hω hb.upper ?_ hC
  rw [h.data,h.scale]
  rfl

end Kirchhoff.Unified.Stage.Restore.Clock.Sample
