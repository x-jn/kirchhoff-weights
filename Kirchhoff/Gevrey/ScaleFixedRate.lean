module

public import Kirchhoff.Gevrey.ScaleRadius
public import Kirchhoff.Gevrey.ScaleRounding
public import Kirchhoff.Gevrey.ScaleWindow
public import Kirchhoff.Gevrey.Assembly

@[expose] public section

/-!
# A single breakdown carrying the logarithmic rate

The logarithmic rate is attached before making the existential choice
of the wave. All regularity orders, radii and terminal conclusions refer
to this same extraction. The last statements accept the same finite
realization interface as Gevrey/Assembly.

Adapted from Jianuo Xu, Analysis/RateClock and Analysis/TrialBlowup,
4b330a2d82b80b1d2d35148af923ff28271aed96 (CC BY 4.0).
-/

noncomputable section
namespace Kirchhoff.Gevrey.Scale

open Real Set Filter
open Cascade (Label)
open Cascade.Trial.ArcTable
open Cascade.Frequencies (Admissible)
open FixedTerminal (Approximation)
open scoped Topology

variable {a : ℝ} {L : Shift} {U V η l u β E : ℝ} {B : Box} {K : ℕ}

def WithRate (p β E : ℝ) : Prop :=
  ∃ (T : ℝ) (u₀ u₁ : ℝ → ℝ) (v : ℝ → ℝ → ℝ)
    (h : SmoothBreakdown T u₀ u₁ v) (f g : ℝ → ℝ),
    FixedTerminal.Profile β E T v f g h.smooth.energy_domains ∧
    (∀ s : ℝ, 1 < s → ∀ r : ℝ, 0 < r → GevreyData s r u₀ u₁ ∧
      (∀ t ∈ Ico 0 T, GevreyData s r (v t) (velocity v t)) ∧ GevreyData s r f g) ∧
    (∀ s : ℝ, 0 < s →
      (∀ t ∈ Ico 0 T, Sobolev.ordinarySq (1 + s) (v t) +
        Sobolev.ordinarySq s (velocity v t) ≠ ⊤) ∧
      Tendsto (fun t => Sobolev.pairNorm s (v t) (velocity v t)) (𝓝[<] T) atTop) ∧
    LogRate p T v ∧
    (∃ r > 0, PhiData p r u₀ u₁ ∧
      (∀ t ∈ Ico 0 T, PhiData p r (v t) (velocity v t)) ∧ PhiData p r f g) ∧
    (∃ r₀ > 0, ∀ r ≥ r₀, ¬ PhiData p r u₀ u₁ ∧
      ∀ t ∈ Ico 0 T, ¬ PhiData p r (v t) (velocity v t))

theorem WithRate.strengthened {p : ℝ} (h : WithRate p β E) : FixedTerminal.Strengthened β E := by
  obtain ⟨T, v₀, v₁, v, hs, f, g, hp, hG, hN, _⟩ := h
  exact ⟨T, v₀, v₁, v, hs, f, g, hp, hG, hN⟩

theorem WithRate.g2 {p : ℝ} (h : WithRate p β E) : G2 := h.strengthened.g2

/-- Integer comparison includes both sides of the spectrum because the
rate uses a uniform lower bound on the frequencies of the moving packet. -/
theorem eventually_fixed_rate (hβ : β ∈ Ioc 0 (1/2)) (hE : E ∈ Ioc 0 1)
    (ha : 1 < a) (hL : 0 < L.x) (hg : 1 < a * FarSum.profile L 1)
    (hV : 0 < V) (hU : 0 < U) (hη : 0 < η) (hl : 0 < l) (hlu : l ≤ u) :
    ∀ᶠ J : ℕ in atTop, ∀ (W R : ℕ) (Ω : Label → ℝ) (he : Admissible R Ω),
      (∀ i : Label, V * a^i.1 ≤ Ω i ∧ Ω i ≤ U * a^i.1) →
      FixedFamily he.embedding R a η (H a L J) W l u β E → WithRate L.p β E := by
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
  obtain ⟨P, hslot, hlo, hhi, hA⟩ := fixed_approximation hβ hE ha hR hG hupper hl hlu
    hH (duration ha hL hg hJ).1 (hs _ h0) hrapid (hm _ h0 he.embedding) hfit
  obtain ⟨w, d, ht⟩ := extract_timed P
  refine ⟨w.endTime, w.wave 0, w.initVelocity, w.wave, w.breakdown, w.profile, w.speed,
    w.terminal_profile, ?_, fun _ h => w.ordinary h, ?_, ?_, ?_⟩
  · intro s hs r _
    have hsum : Summable (fun n => exp (2 * r * freq n^(1/s:ℝ)) * P.A n ^ 2) := by
      rw [hA]
      exact h0.weighted_envelope hη hs (mul_pos hG hR) hupper' D r
    exact ⟨w.gevrey hsum, fun _ h => w.gevrey_at hsum h, w.gevrey_profile hsum⟩
  · apply ht.log_rate ha hL hg hJ hR hl (hl.trans_le hlu) (half_pos hV)
      (mul_pos hG (zero_lt_one.trans ha)) hlo hhi
    rw [hslot]
    exact he.packet_shape ha.le hV hU (fun i => (hΩ i).1) (fun i => (hΩ i).2)
  · have hfreq (i : Label) :
        V/2 * R * a^i.1 ≤ freq (he.embedding i) ∧ freq (he.embedding i) ≤ G * R * a^i.1 := by
      rw [he.freq_embedding, mul_assoc, mul_assoc G]
      exact he.shape i (hΩ i).1 (hΩ i).2
    obtain ⟨t, ht', hs⟩ := phi_envelope ha hL hg hJ hη (mul_pos (half_pos hV) hR)
      (mul_pos hG hR) hfreq D
    refine ⟨t, ht', phi_data w ?_⟩
    rw [hA]
    exact hs
  · apply ht.phi_ceiling ha hL hg hJ hR (hl.trans_le hlu)
      (mul_pos (half_pos hV) hR) (mul_pos (mul_pos hG (zero_lt_one.trans ha)) hR) hhi
    rw [hslot]
    intro j n hn
    have hb := he.packet_shape ha.le hV hU (fun i => (hΩ i).1) (fun i => (hΩ i).2) j n hn
    rw [mul_assoc (V/2), mul_assoc (G*a)]
    exact hb

/-- Chronological selection feeds the same matched systems into the
physical construction with rate. -/
theorem rate_of_realizes {p : Pattern B K} (h : p.Realizes) : WithRate B.shift.p B.β B.E := by
  obtain ⟨ε, τ, b, hε, hτ, hb, hb', hselect⟩ := Systems.select p.prepared.realize.1
  have hr := eventually_fixed_rate B.hβ B.hE B.ha B.hshift B.hratio B.hL B.hU B.hr
    (half_pos B.hd) p.window
  obtain ⟨J, hJ, hR, hf⟩ := ((h ε τ b hε hτ hb hb').and (p.admissible.and hr)).exists
  have he := hR (scale J) (scale_ge J)
  obtain ⟨P, hP⟩ := hJ (scale J) (scale_ge J) he
  obtain ⟨w, hw, hfits⟩ := hselect _ _ _ _ _ _ _ _ _ _ P hP
  exact hf (Causal.budget K) (scale J) p.freq he p.bounds
    (FixedFamily.of_common (window_cast hw) hfits)

theorem rate_of_patterns {z : ℝ} (hz : 1 < z)
    (h : ∀ B : Box, ∀ᶠ K : ℕ in atTop, ∀ p : Pattern B K, p.Realizes) :
    WithRate z (1/2000) (1001/2000) := by
  obtain ⟨B, hβ, hE, hshape, hp⟩ := supply hz
  obtain ⟨K, hK, hsolve⟩ := ((eventually_gt_atTop 0).and (h B)).exists
  obtain ⟨p⟩ := hp K hK
  rw [← hβ, ← hE, ← hshape]
  exact rate_of_realizes (hsolve p)

#print axioms eventually_fixed_rate
#print axioms rate_of_realizes
#print axioms rate_of_patterns
#print axioms WithRate.g2

end Kirchhoff.Gevrey.Scale
