module

public import Kirchhoff.Gevrey.MovingSpectrumOrbit
public import Kirchhoff.Gevrey.PhysicalBandFamily
public import Kirchhoff.Gevrey.AlignedPhase

@[expose] public section

/-!
# Clipped comparison at old endpoints

The phase tests and the divisor comparison share a single family of
spectral constants. The bound on all subproducts comes from the moving
normal form on each orbit before making the comparison.
-/

noncomputable section

namespace Kirchhoff.Gevrey.MovingSpectrum

open Cascade Cascade.Trial Filter
open Cascade.BandLimit (Model)

variable {B : Box} {K : ℕ} {p : Pattern B K} {o o' : Orbit p} {δ D : ℝ}

theorem eventually_ready (h : PhysicalBand.Regular p) (hδ : 0 < δ) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ᶠ o in Orbit.large p, Ready o δ D := by
  obtain ⟨D,hD,hb⟩ := h.bounded
  refine ⟨D ^ Model.width K,one_le_pow₀ hD,?_⟩
  filter_upwards [eventually_near h.cells hδ,hb] with o hn hu
  exact Ready.of_bounded hn hD hu

theorem constants_of_spectrum (c : Aligned.Spectrum p.route K) :
    Constants p c.δ c.C c.ν c.D :=
  ⟨c.radius,c.one,c.positive,c.bound,c.samples,c.tails⟩

theorem paired_of_matched {m W L : ℕ} {w : ℕ → ℕ}
    {P : Aligned.Plan m W L o.N w o.w} {Q : Aligned.Plan m W L o'.N w o'.w}
    {s : Node L w} {i : Mode L} {ε : ℝ} (c : Aligned.Spectrum p.route K)
    (h : Ready o c.δ D) (h' : Ready o' c.δ D) (hp : 0 ≤ ε)
    (hstep : Aligned.Matched K P Q o.transfer o'.transfer ε)
    (hs : Endpoint s) (ha : i.val ∈ activeAt (edge s)) (he : i.val ∉ supportAt (chart s))
    (hi : Aligned.Old m K i.val) :
    Paired o o' P Q s i D (2*ε) (c.C*(2*ε)) :=
  Ready.paired P Q h h' (constants_of_spectrum c) hs ha he hi hp (fun y z hst hb =>
    hstep y z hst i.val hb (mem_allLabels.mp (P.embedMode i).property)
      (mem_allLabels.mp (Q.embedMode i).property))

end Kirchhoff.Gevrey.MovingSpectrum
