module

public import Kirchhoff.Gevrey.MovingSpectrumOld
public import Kirchhoff.Gevrey.MovingSpectrumTails
public import Kirchhoff.Gevrey.PhysicalBandLocal
public import Kirchhoff.Gevrey.PhysicalBandProduct

@[expose] public section

/-!
# Uniform spectral data on active orbits

All constants are fixed before the two truncations, schedules and actual
solutions are chosen. The same spectral neighbourhood is used for the
matched phase estimates and for the old-band comparison.
-/

noncomputable section

namespace Kirchhoff.Gevrey.MovingSpectrum

open Cascade Cascade.Trial Cascade.BandTransport Cascade.HalfStay Filter
open Cascade.BandLimit (Model)

variable {B : Box} {K : ℕ} {p : Pattern B K} {o : Orbit p} {δ C D ν F : ℝ}

/-- Observations in the prescribed spectral neighbourhood. -/
def Near (o : Orbit p) (δ : ℝ) : Prop :=
  ∀ i : Mode o.N, ∀ r, r/2 < 4*o.N → r/2 ∈ bands K i.val →
    ∀ j < o.w (halfMark r), ‖(PhysicalBand.observed o i r).A j - p.route.A i.val r j‖ ≤ δ

theorem eventually_near (h : PhysicalBand.Cells p) (hδ : 0 < δ) :
    ∀ᶠ o in Orbit.large p, Near o δ := h.near hδ

theorem Near.old (h : Near o δ) (i : Mode o.N) (hi : i.val.1 + K + 1 ≤ o.N) :
    BandNear p.route K o.w (fun j => o.transfer j i) i.val δ := by
  intro r hr
  have he := ((mem_bands_iff ..).mp hr).1.2
  exact h i r (by omega) hr

structure Constants (p : Pattern B K) (δ C ν F : ℝ) : Prop where
  radius : 0 < δ
  one : 1 ≤ C
  rate : 0 < ν
  factor : 1 ≤ F
  samples : ∀ d ∈ p.route.recorded K, Samples d δ C
  tails : ∀ d ∈ p.route.recorded K, Tails d ν F

theorem constants_exist (p : Pattern B K) : ∃ δ C ν F, Constants p δ C ν F := by
  obtain ⟨δ,C,hδ,hC,hs⟩ := samples_uniform p.prepared.returns p.prepared.finite
  obtain ⟨ν,F,hν,hF,ht⟩ := tails_uniform p.prepared.returns p.prepared.finite
  exact ⟨δ,C,ν,F,hδ,hC,hν,hF,hs,ht⟩

theorem Constants.sample (h : Constants p δ C ν F) {i : Label} {r : ℕ}
    (hr : r/2 ∈ bands K i) : Samples (p.route.data i r) δ C :=
  h.samples _ ⟨i,r,hr,rfl⟩

theorem Constants.tail (h : Constants p δ C ν F) {i : Label} {r : ℕ}
    (hr : r/2 ∈ bands K i) : Tails (p.route.data i r) ν F :=
  h.tails _ ⟨i,r,hr,rfl⟩

/-- Uniform hypotheses on one orbit, independent of the other orbit. -/
structure Ready (o : Orbit p) (δ D : ℝ) : Prop where
  near : Near o δ
  bound : ∀ (i : Mode o.N) (d : BandSide),
    (PhysicalBand.band p.route o.w (fun j => o.transfer j i) K o.N i.val d).Bounded D

theorem Ready.of_bounded (hn : Near o δ) (hd : 1 ≤ D)
    (h : PhysicalBand.Bounded p.route K o.w o.transfer D) :
    Ready o δ (D ^ Model.width K) :=
  ⟨hn,h.band hd⟩

variable {o' : Orbit p} {m W L : ℕ} {w : ℕ → ℕ}
  (P : Aligned.Plan m W L o.N w o.w) (Q : Aligned.Plan m W L o'.N w o'.w)
  {s : Node L w} {i : Mode L}

abbrev factorsAt (o : Orbit p) (s : Node o.N o.w) (i : Mode o.N) :=
  PhysicalBand.divisors p.route K o.transfer s i

abbrev Paired (o o' : Orbit p) (P : Aligned.Plan m W L o.N w o.w)
    (Q : Aligned.Plan m W L o'.N w o'.w) (s : Node L w) (i : Mode L) (D ε η : ℝ) : Prop :=
  let r := outerStamp K s i
  let t := stamp s
  Clipping.Close (inward (fun j => o.transfer j (P.embedMode i)) r t)
    (inward (fun j => o'.transfer j (Q.embedMode i)) r t)
    (factorsAt o (P.embed s) (P.embedMode i)) (factorsAt o' (Q.embed s) (Q.embedMode i))
    (spanLength r t) D ε η

theorem Ready.paired {ε : ℝ} (h : Ready o δ D) (h' : Ready o' δ D)
    (hc : Constants p δ C ν F)
    (hs : Endpoint s) (ha : i.val ∈ activeAt (edge s)) (he : i.val ∉ supportAt (chart s))
    (hi : Aligned.Old m K i.val) (hp : 0 ≤ ε)
    (hstep : ∀ y z : Node L w, Step y z → edge y ∈ bands K i.val →
      ‖(o.transfer (stamp (P.embed y)) (P.embedMode i)).toContinuousLinearMap -
        (o'.transfer (stamp (Q.embed y)) (Q.embedMode i)).toContinuousLinearMap‖ ≤ ε) :
    Paired o o' P Q s i D (2*ε) (C*(2*ε)) :=
  endpoint_close (a := o.transfer) (b := o'.transfer) P Q hs ha he
    (h.near.old (P.embedMode i) (P.old_right hi))
    (h'.near.old (Q.embedMode i) (Q.old_right hi))
    (zero_le_one.trans hc.one) hc.samples p.pos hi
    (h.bound _ _) (h'.bound _ _) hp hstep

end Kirchhoff.Gevrey.MovingSpectrum
