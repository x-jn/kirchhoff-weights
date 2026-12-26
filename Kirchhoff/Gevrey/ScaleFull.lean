module

public import Kirchhoff.Gevrey.ScaleTraceData
public import Kirchhoff.Gevrey.TraceExtract
public import Kirchhoff.Gevrey.TraceReversePacket
public import Kirchhoff.Gevrey.TraceSelect

@[expose] public section

/-!
# A Gevrey breakdown with a finite positive logarithmic radius up to the trace

The common choice of counts keeps the transfer estimate on the right
of every band. For each fixed packet it gives a lower bound all the
way to the terminal times of the finite systems. Taking the limit on
the same subsequence preserves the lower bound. The weak trace has
a finite logarithmic radius even though some energy has escaped.

The fixed-system conversion uses Jianuo Xu's integer rounding and
modal extension from Cascade/Slots and Analysis/TrialApproximation,
4b330a2d82b80b1d2d35148af923ff28271aed96 (CC BY 4.0).
-/

noncomputable section
namespace Kirchhoff.Gevrey.Scale

open Real Set Filter
open Cascade (Label)
open Cascade.Trial.ArcTable
open Cascade.Frequencies (Admissible)
open Terminal (packet)

variable {a : ℝ} {L : Shift} {U V η l u β E ξ : ℝ} {K : ℕ}

theorem eventually_fixed_trace (hβ : β ∈ Ioc 0 (1/2)) (hE : E ∈ Ioc 0 1)
    (ha : 1 < a) (hL : 0 < L.x) (hg : 1 < a * FarSum.profile L 1)
    (hV : 0 < V) (hU : 0 < U) (hη : 0 < η) (hl : 0 < l) (hlu : l ≤ u)
    (hξ : 0 < ξ) :
    ∀ᶠ J : ℕ in atTop, ∀ (W R : ℕ) (Ω : Label → ℝ) (he : Admissible R Ω),
      (∀ i : Label, V * a^i.1 ≤ Ω i ∧ Ω i ≤ U * a^i.1) →
      TraceFamily he.embedding R a η (H a L J) W l u β E K ξ → WithTrace L.p β E := by
  let G := 3 * U / 2
  let D := amplification β G a u
  have hG : 0 < G := by unfold G; positivity
  have hD : 0 ≤ D := zero_le_one.trans (amplification_ge ..)
  filter_upwards [eventually_ge_atTop 1,
    tendsto_natCast_atTop_atTop.eventually (eventually_fixed_small ha hL hη hβ.1 G u),
    tendsto_natCast_atTop_atTop.eventually (FixedTerminal.small_envelope ha hL hη hE.1 D)]
    with J hJ hs hm W R Ω he hΩ hfit
  have hR : 0 < (R:ℝ) := Nat.cast_pos.mpr he.pos
  have hupper (i : Label) : freq (he.embedding i) ≤ G * (R * a^i.1) := by
    rw [he.freq_embedding]
    exact (he.shape i (hΩ i).1 (hΩ i).2).2
  have hupper' (i : Label) : freq (he.embedding i) ≤ G * R * a^i.1 := by
    rw [mul_assoc]
    exact hupper i
  have hH (j : ℕ) : 0 < H a L J j := zero_lt_one.trans_le (H_one_le ha hL hg hJ j)
  have h0 := NearWeights.lower_of_clock ha hL (clock ha hL hg hJ)
  have hrapid := FixedTerminal.rapid_envelope h0 hη (mul_pos hG hR) hupper' hD
  obtain ⟨P, hslot, hlo, hhi, hA, hfar⟩ := fixed_approximation_trace hβ hE ha hR hG hupper hl hlu
    hH (duration ha hL hg hJ).1 (hs _ h0) hrapid (hm _ h0 he.embedding) hfit
  have hf : ∀ j n, n ∈ packet P.slot j →
      V/2 * (R * a^j) ≤ freq n ∧ freq n ≤ (G*a) * (R * a^j) := by
    rw [hslot]
    exact he.packet_shape ha.le hV hU (fun i => (hΩ i).1) (fun i => (hΩ i).2)
  have hu := hl.trans_le hlu
  have hGa := mul_pos hG (zero_lt_one.trans ha)
  have hfin := finite_lower P ha hL hg hJ hR hu hGa hξ hhi (fun j n hn => (hf j n hn).2) hfar
  obtain ⟨w, d, ht, hlow⟩ := extract_timed_trace P hfin
  apply ht.with_trace hlow ha hL hg hJ hR hl hu (half_pos hV) hGa hlo hhi hf
  · intro s hs r
    rw [hA]
    exact h0.weighted_envelope hη hs (mul_pos hG hR) hupper' D r
  · have hfreq (i : Label) :
        V/2 * R * a^i.1 ≤ freq (he.embedding i) ∧ freq (he.embedding i) ≤ G * R * a^i.1 := by
      rw [he.freq_embedding, mul_assoc, mul_assoc G]
      exact he.shape i (hΩ i).1 (hΩ i).2
    rw [hA]
    exact phi_envelope ha hL hg hJ hη (mul_pos (half_pos hV) hR) (mul_pos hG hR) hfreq D

/-- One physical solution carries every order, every positive Gevrey
radius, the two-sided blowup rate and the two common logarithmic
radius bounds, including both terminal coordinates. -/
theorem full {z : ℝ} (hz : 1 < z) : WithTrace z (1/2000) (1001/2000) := by
  obtain ⟨B, hβ, hE, hshape, hp⟩ := supply hz
  obtain ⟨K, hK, hsolve⟩ := ((eventually_gt_atTop 0).and (Pattern.eventually_trace B)).exists
  obtain ⟨p⟩ := hp K hK
  rw [← hβ, ← hE, ← hshape]
  have hr := eventually_fixed_trace (K := K) B.hβ B.hE B.ha B.hshift B.hratio B.hL B.hU
    B.hr (half_pos B.hd) p.window B.hξ
  obtain ⟨J, hJ, hR, hf⟩ := ((hsolve p).and (p.admissible.and hr)).exists
  have he := hR (scale J) (scale_ge J)
  exact hf (Causal.budget K) (scale J) p.freq he p.bounds (hJ (scale J) (scale_ge J) he)

#print axioms eventually_fixed_trace
#print axioms full

end Kirchhoff.Gevrey.Scale
