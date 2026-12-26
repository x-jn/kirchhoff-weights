module

public import Kirchhoff.Gevrey.ScaleTraceRadius
public import Kirchhoff.Gevrey.ScaleFixedRate

@[expose] public section

/-!
# Two-sided control of the logarithmic radius including the weak trace

The same lower and upper bounds on the admissible radius apply at
every interior time, at time zero and at the weak terminal trace.
The packet bounds and both logarithmic estimates are attached to the
timed trajectory before the existential quantifiers are introduced.
-/

noncomputable section
namespace Kirchhoff.Gevrey.Scale

open Real Set Filter
open Cascade.Trial.ArcTable (fixedLower fixedUpper)
open Terminal (packet)
open FixedTerminal (Approximation)
open scoped Topology

variable {a : ℝ} {L : Shift} {U V R l u β E : ℝ} {J W : ℕ} {d : ℕ → ℝ}
  {P : Approximation β E} {w : P.Trajectory}

def WithTrace (p β E : ℝ) : Prop :=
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
      (∀ t ∈ Ico 0 T, ¬ PhiData p r (v t) (velocity v t)) ∧ ¬ PhiData p r f g)

theorem WithTrace.rate {p : ℝ} (h : WithTrace p β E) : WithRate p β E := by
  obtain ⟨T, u₀, u₁, v, hs, f, g, hp, hG, hN, ht, hr, r₀, hr₀, hb⟩ := h
  refine ⟨T, u₀, u₁, v, hs, f, g, hp, hG, hN, ht, hr, r₀, hr₀, ?_⟩
  intro r h
  exact ⟨(hb r h).1, (hb r h).2.1⟩

theorem WithTrace.g2 {p : ℝ} (h : WithTrace p β E) : G2 := h.rate.g2

theorem Timed.with_trace (ht : Timed w d) (h : TraceLower w (H a L J))
    (ha : 1 < a) (hL : 0 < L.x) (hg : 1 < a * FarSum.profile L 1)
    (hJ : 1 ≤ J) (hR : 0 < R) (hl : 0 < l) (hu : 0 < u) (hV : 0 < V) (hU : 0 < U)
    (hlo : P.lo = fixedLower (H a L J) a R l)
    (hhi : P.hi = fixedUpper (H a L J) W a R u)
    (hf : ∀ j n, n ∈ packet P.slot j → V * (R * a^j) ≤ freq n ∧ freq n ≤ U * (R * a^j))
    (hG : ∀ s : ℝ, 1 < s → ∀ r : ℝ, Summable (fun n =>
      exp (2*r*freq n^(1/s:ℝ)) * P.A n ^ 2))
    (hφ : ∃ r > 0, Summable (fun n => exp (2*r*phi L.p (freq n)) * P.A n ^ 2)) :
    WithTrace L.p β E := by
  obtain ⟨r, hr, hφ'⟩ := hφ
  refine ⟨w.endTime, w.wave 0, w.initVelocity, w.wave, w.breakdown, w.profile, w.speed,
    w.terminal_profile, ?_, fun _ h => w.ordinary h,
    ht.log_rate ha hL hg hJ hR hl hu hV hU hlo hhi hf,
    ⟨r, hr, phi_data w hφ'⟩, ?_⟩
  · intro s hs t _
    have hs' := hG s hs t
    exact ⟨w.gevrey hs', fun _ h => w.gevrey_at hs' h, w.gevrey_profile hs'⟩
  · apply ht.common_ceiling h ha hL hg hJ hR hu (mul_pos hV hR) (mul_pos hU hR) hhi
    intro j n hn
    rw [mul_assoc V, mul_assoc U]
    exact hf j n hn

#print axioms WithTrace.rate
#print axioms WithTrace.g2
#print axioms Timed.with_trace

end Kirchhoff.Gevrey.Scale
