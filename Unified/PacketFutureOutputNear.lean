module

public import Unified.PacketBandsSolved
public import Unified.PacketBandsPast
public import Unified.RestoreOpening
public import Unified.InverseReference

@[expose] public section

/-!
# The active entrance of a solved packet shot

The three terms in the coarse bound consume three quarters of the
opening allowance. The last quarter controls the shift from the
moving table to the fixed signed reference.
-/

noncomputable section
namespace Kirchhoff.Unified.Stage.Bootstrap

open Cascade Cascade.EdgeTypes Cascade.UniformInverse Weights.Inverse Restore Metric

variable {a R μ β E ν C J H L V κ ψ : ℝ} {U S₀ H₁ : ℕ → ℝ} {K W : ℕ}

theorem TrialScale.packet_coarse_cost
    (h : TrialScale a R (μ/4) μ β ν C J H L V κ K W U S₀ H₁)
    (hl : LaunchScale a R μ L ψ ν C H J U S₀ H₁) (hψ : 0 < ψ) :
    total a R U H₁ * coarse a μ H C J L ≤ 3*ψ/4 := by
  have hL := h.const.2.2.2.1
  have hv := (mul_le_mul_of_nonneg_left (h.fit.trans hl.gap) hL).trans
    (openingGap_bound hψ hL).2
  unfold coarse enlarged
  linarith only [hv,hl.opening.model,hl.opening.trial]

variable {p M : ℕ} [NeZero p] {cl : Clock Bool p M} {δ : ℝ}
    {P : Reference cl.m S (ℝ × ℝ)} {q : Parameters cl.m (ℝ × ℝ)} {Y : cl.State}

theorem TrialScale.packet_active
    (h : TrialScale a R (μ/4) μ β ν C J H L V κ K W U cl.short cl.long)
    (hl : LaunchScale a R μ L ψ ν C H J U cl.short cl.long) (hψ : 0 < ψ)
    (hν : ν ≤ δ) (hreg : Regular P I (μ/4) L (closedBall (β,E) δ))
    (hq : ∀ e i, q e i ∈ closedBall (β,E) (ν/2))
    (hy : NodeBound cl.m I (μ/4) (pureWeight cl.m a R U cl.short cl.long cl.out)
      (Y-evaluate P q) (coarse a μ H C J L))
    (e : Fin M) (i : cl.Time e) :
    ‖Y e i - P e i (β,E)‖ ≤ ψ := by
  obtain ⟨hC,hJ,hH,hL,_⟩ := h.const
  have hμ := h.ready.alpha.trans h.calm.1.gap
  have hD := hC.trans (coarse_ge h.ready.apos hμ hH hJ hL C)
  have hd := (mem_closedBall.mp (hq e i)).trans hl.gap
  have hq' := closedBall_subset_closedBall ((half_le_self h.room.1.le).trans hν) (hq e i)
  apply (pi_norm_le_iff_of_nonneg hψ.le).mpr
  intro j
  let v := Profile.weight (μ/4) (Wiring.external I (cl.m.kind e)) i.val j
  have hv : v ≤ 1 := Profile.weight_le h.ready.alpha.le ..
  have hm : ‖Y e i j - P e i (q e i) j‖ ≤ 3*ψ/4 :=
    (hy e i j).trans ((mul_le_mul_of_nonneg_right
      ((mul_le_of_le_one_right (h.ready.radius_pos ..).le hv).trans (h.ready.err_le _)) hD).trans
      (h.packet_coarse_cost hl hψ))
  have hp : ‖P e i (q e i) j - P e i (β,E) j‖ ≤ ψ/4 :=
    (hreg e i j _ hq' _ (mem_closedBall_self (h.room.1.le.trans hν))).trans
      ((mul_le_mul (mul_le_of_le_one_left hL hv) hd dist_nonneg hL).trans
        (openingGap_bound hψ hL).2)
  rw [Pi.sub_apply]
  exact (norm_sub_le_norm_sub_add_norm_sub _ (P e i (q e i) j) _).trans
    ((add_le_add hm hp).trans_eq (by ring))

end Kirchhoff.Unified.Stage.Bootstrap

namespace Damping.Clusters.Certified.PacketShot

open Kirchhoff Kirchhoff.Cascade Kirchhoff.Cascade.Factors Kirchhoff.Cascade.EdgeTypes
open Kirchhoff.Weights.Coupled (Param factors)
open Kirchhoff.Unified Kirchhoff.Unified.Stage Kirchhoff.Unified.Stage.Restore
open Kirchhoff.Weights.Inverse (NodeBound)
open Metric MeasureTheory

variable {γ φ : ℝ → ℝ} {s : Certified γ φ} {c : ClockBounds s}
    {b : BandBounds c} {μ B C : ℝ} {p K M : ℕ} [NeZero p] {z : Param p}
    {u : Plan b μ K z} {e : ℕ → ℕ}
    {Y E : Type*} [MeasurableSpace Y] {ν : Measure Y}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {U : E ≃ₗᵢ[ℝ] Lp ℝ 2 ν} {w : Y → ℝ}
    {d : PacketScale s U w} {x : PacketShot d c p M}

theorem Solved.output_near (h : x.Solved u B C e) (hw : d.AtPlan u B C)
    (hq : ∀ l i, x.g.sourceParams x.path x.κ l i ∈ closedBall (1/2000,1001/2000) (u.ν/2))
    (hy : NodeBound x.cl.m I (μ/4)
      (Bootstrap.pureWeight x.cl.m s.a d.R (s.trialU d.R) x.cl.short x.cl.long x.cl.out)
      (x.path.1 - x.target) (Bootstrap.coarse s.a μ u.κ.leading u.D u.q.J s.J))
    (l : Fin M) (i : x.cl.Time l) :
    ‖x.path.1 l i - signedPath s.P (factors z) s.frame (x.cl.m.kind l) i.val‖ ≤ u.ψ := by
  have hh := hw.hw.data.data.scales.trial
  have hl := hw.hw.data.launch
  rw [← x.short, ← x.long] at hh hl
  have ha := zero_lt_one.trans s.grows
  have hr := c.calibrated.room
  have hα : μ/4 ≤ s.δ := by linarith only [u.band.small, u.band.positive]
  have htag : x.cl.tag = tags (signs s.P) := congrArg Clock.tag x.fixed
  have hk (l : Fin M) : x.cl.m.kind l = atIndex p (tags (signs s.P)) l.val := by
    change atIndex p x.cl.tag l.val = _
    rw [htag]
  have hreg := (signed_estimates (L := x.cl.m) hr ha s.frame u.band.chosen.factor_inside
    s.low_sign hk hα).1
  rw [h.target_eq] at hy
  rw [← signed_nominal hr ha s.frame u.band.chosen.factor_inside x.cl.m l i]
  exact hh.packet_active hl u.fits.uniform.radius.pos (u.inner.trans u.outer) hreg hq hy l i

end Damping.Clusters.Certified.PacketShot
