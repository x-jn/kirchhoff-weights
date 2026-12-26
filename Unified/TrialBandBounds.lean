module

public import Unified.TrialClockBounds
public import Damping.SpectralCertifiedReady
public import Damping.SparseReference
public import Damping.SparseVisits

@[expose] public section

/-!
# Uniform transfer bounds prior to fixing the width

The common large bound Z controls the old transfers and the
amplitudes in the forecast. The marker bound N is chosen first.
-/

noncomputable section
namespace Damping.Clusters.Certified

open Kirchhoff Kirchhoff.Cascade Kirchhoff.Cascade.Factors
open Kirchhoff.Weights.Coupled Kirchhoff.Weights.CutReference
open Kirchhoff.Unified Kirchhoff.Unified.Stage
open Filter Metric
open Transfer.Modal (Calibrated)

variable {γ φ : ℝ → ℝ} {s : Certified γ φ}

variable {c : ClockBounds s}

structure BandBounds (c : ClockBounds s) where
  Y : ℝ
  N : ℝ
  Z : ℝ
  mark : s.a ≤ N
  measured : Select.Measured s.m s.a 1 (18/5) s.δ N
  large : Real.exp 1 ≤ Z
  square : N^2 ≤ Z
  ceiling : Arcs.ceiling c.H ≤ Z
  time : c.T ≤ Z
  constants : Transfer.Constants c.H c.T (c.H⁻¹*s.δ/2) c.J Y Z
  small : Z⁻¹ ≤ s.δ
  visits : Sparse.VisitCap s.X s.δ Z
  guide : ∀ {μ : ℝ} {K p : ℕ} [NeZero p] {z : Param p}, s.Selected μ K z →
    ∀ r ≤ s.r, Sparse.Guidance s.X (factors z)
      (reference s.F (closedBall anchor r) s.a z) s.δ s.J Y μ K

theorem band_bounds (c : ClockBounds s) : Nonempty (BandBounds c) := by
  obtain ⟨N,hN,hm⟩ := s.measured.exists
  have hr := c.calibrated.room
  have hs := s.small.le.trans (half_le_self hr.positive.le)
  obtain ⟨Y,hY,hg⟩ :=
    (Sparse.selected_guides c.calibrated hs s.interval s.long s.matching).exists
  obtain ⟨Z,⟨hc,hz⟩,hvis,hZ,hsq,hceil,ht⟩ :=
    (hY.and ((Sparse.visit_caps hr).and ((eventually_ge_atTop (Real.exp 1)).and
      ((eventually_ge_atTop (N^2)).and ((eventually_ge_atTop (Arcs.ceiling c.H)).and
        (eventually_ge_atTop c.T)))))).exists
  refine ⟨⟨Y,N,Z,hN,hm,hZ,hsq,hceil,ht,hc,hz,hvis,?_⟩⟩
  intro μ K p hp z h
  exact hg K μ p z h.chosen h.1.ready.1

structure BandChoice (b : BandBounds c) (μ : ℝ) (K : ℕ)
    {p : ℕ} [NeZero p] (z : Param p) : Prop where
  positive : 0 < μ
  small : μ < s.δ
  large : 2 ≤ K
  width : s.Width b.Z (Real.exp (-s.δ)) μ K
  chosen : s.Selected μ K z

open scoped Topology

theorem BandBounds.choices (b : BandBounds c) (h : s.Available) :
    ∀ᶠ μ in 𝓝[>] (0:ℝ), ∀ᶠ K : ℕ in atTop,
      ∀ (p : ℕ) [NeZero p], 2*K+6 < p → ∃ z : Param p, BandChoice b μ K z := by
  filter_upwards [h] with μ hμ
  have hZ : 0 < b.Z := (Real.exp_pos _).trans_le b.large
  filter_upwards [hμ.2.2 b.Z (Real.exp (-s.δ)) hZ,eventually_ge_atTop 2]
    with K hK hl
  intro p hp hsize
  obtain ⟨z,hz⟩ := hK.2 p hsize
  exact ⟨z,hμ.1,hμ.2.1,hl,hK.1,hz⟩

end Damping.Clusters.Certified
