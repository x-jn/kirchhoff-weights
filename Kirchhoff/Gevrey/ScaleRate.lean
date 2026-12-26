module

public import Kirchhoff.Gevrey.ScaleExtract
public import Kirchhoff.Gevrey.ScaleLog
public import Kirchhoff.Cascade.Slots

@[expose] public section

/-!
# Physical logarithmic growth at the real power clock

The packet from the timed extraction carries the energy used below.
Both powers of the Dirichlet operator are taken in the original physical
units. The proof uses Jianuo Xu's packet estimates in Analysis/Rate,
4b330a2d82b80b1d2d35148af923ff28271aed96 (CC BY 4.0).
-/

noncomputable section
namespace Kirchhoff.Gevrey.Scale

open Real Set Filter
open Duration (generation)
open Terminal (packet)
open FixedTerminal (Approximation)
open Cascade.Trial.ArcTable (fixedLower fixedUpper)
open scoped Topology

variable {L : Shift} {a R l u β E f g : ℝ} {J W : ℕ} {d : ℕ → ℝ}
  {P : Approximation β E} {w : P.Trajectory}

theorem Timed.mass (h : Timed w d) {t : ℝ} (ht : t ∈ Ico 0 w.T) :
    E / 2 ≤ ∑ n ∈ packet P.slot (generation d t), (w.x t n ^ 2 + w.v t n ^ 2) ∧
      (∑ n ∈ packet P.slot (generation d t), (w.x t n ^ 2 + w.v t n ^ 2)) ≤ 4 := by
  have hx := w.solution.rapidX.square.summable ht
  have hv := w.solution.rapidV.square.summable ht
  have he := w.energy t ht
  constructor
  · have hm := Escape.active_of_passive P.hβ P.hE
      (show (0:ℝ) ∈ Icc 0 (β/2) from ⟨le_rfl, (half_pos P.hβ.1).le⟩)
      (show (0:ℝ) ≤ 0 from le_rfl) hx hv
      (by simpa [modalEnergy, modalStrain] using he) P.square P.small (h.passive _ ht)
    linarith only [hm]
  · rw [Finset.sum_add_distrib]
    apply (add_le_add (hx.sum_le_tsum _ (fun _ _ => sq_nonneg _))
      (hv.sum_le_tsum _ (fun _ _ => sq_nonneg _))).trans
    change modalStrain w.x t + modalStrain w.v t ≤ 4
    have h₁ := Approximation.strain_nonneg w.x t
    have h₂ := Approximation.strain_nonneg w.v t
    unfold modalEnergy at he
    nlinarith only [he, P.hE.2, mul_nonneg P.hβ.1.le h₁, h₂,
      sq_nonneg (modalStrain w.x t - 1)]

private theorem envelope (P : Approximation β E) (p : ℝ) :
    Summable (fun n => freq n ^ p * P.A n ^ 2) := by
  apply Rate.envelope
  intro k
  have hA : Summable P.A := by simpa using P.rapid 0
  apply Summable.of_nonneg_of_le _ _ ((P.rapid k).mul_right (∑' n, P.A n))
  · intro n
    unfold freq
    positivity
  · intro n
    have hn := hA.le_tsum n (fun j _ => P.nonneg j)
    have hw : 0 ≤ freq n ^ k := by unfold freq; positivity
    rw [sq, ← mul_assoc]
    exact mul_le_mul_of_nonneg_left hn (mul_nonneg hw (P.nonneg n))

def LogRate (p T : ℝ) (v : ℝ → ℝ → ℝ) : Prop :=
  ∀ σ : ℝ, 0 < σ → LogBounds p T (fun t =>
    normSq (1/2 + σ) (v t) + normSq σ (velocity v t))

/-- Two-sided logarithmic growth of the actual squared spectral norms,
along the full left filter, using one clock for every real exponent. -/
theorem Timed.log_rate (h : Timed w d) (ha : 1 < a) (hL : 0 < L.x)
    (hg : 1 < a * FarSum.profile L 1) (hJ : 1 ≤ J) (hR : 0 < R)
    (hl : 0 < l) (hu : 0 < u) (hf : 0 < f) (hg' : 0 < g)
    (hlo : P.lo = fixedLower (H a L J) a R l)
    (hhi : P.hi = fixedUpper (H a L J) W a R u)
    (hfreq : ∀ j n, n ∈ packet P.slot j → f * (R * a^j) ≤ freq n ∧ freq n ≤ g * (R * a^j)) :
    LogRate L.p w.endTime w.wave := by
  have hd := h.bounds
  rw [hlo, hhi] at hd
  intro σ hσ
  let p := 4 * σ
  have hp : 0 < p := by unfold p; positivity
  have ha' := zero_lt_one.trans ha
  have hm := mul_pos (Rate.lower_pos P.hβ.1) (half_pos P.hE.1)
  have hM := mul_pos (Rate.upper_pos P.hβ.1) (show (0:ℝ) < 4 by norm_num)
  let S := 2 * Rate.upper β * ∑' n, freq n ^ p * P.A n ^ 2
  have hS : 0 ≤ S := mul_nonneg (by have := Rate.upper_pos P.hβ.1; positivity)
    (tsum_nonneg fun n => by unfold freq; positivity)
  refine log_bounds ha hL hg hJ hR hl hu P.hβ.1 hd h.terminal
    (show 0 < Rate.lower β * (E/2) * (f/1)^p by positivity)
    (show 0 < (g/1)^p * (Rate.upper β * 4) + S / (1 * R)^p by positivity) hp ?_
  filter_upwards [Ico_mem_nhdsLT w.positive] with t ht
  have ht' : t / √β ∈ Ico 0 w.T := Rescale.time_mem P.hβ.1 ht
  let j := generation d (t / √β)
  have hr : R ≤ R * a^j := le_mul_of_one_le_right hR.le (one_le_pow₀ ha.le)
  have hh := Rate.packet_moment (t := t) P.hβ.1 hp.le (hR.trans_le hr) hf hg' (hfreq j)
    (h.mass ht') (h.passive _ ht') (envelope P p)
  rw [FixedTerminal.Approximation.Trajectory.wave, Rate.spectral_eq w.modes ht σ]
  exact Rate.compare_moment zero_lt_one zero_lt_one hR hr hf hg' hp.le hm hM hS
    (q := R * a^j) (by simp) hh.2

theorem LogRate.isTheta {p T : ℝ} {v : ℝ → ℝ → ℝ} (h : LogRate p T v)
    {σ : ℝ} (hσ : 0 < σ) :
    Asymptotics.IsTheta (𝓝[<] T)
      (fun t => log (normSq (1/2 + σ) (v t) + normSq σ (velocity v t)))
      (fun t => (1/(T-t))^(1 / (p-1) : ℝ)) := (h σ hσ).isTheta

#print axioms Timed.mass
#print axioms Timed.log_rate
#print axioms LogRate.isTheta

end Kirchhoff.Gevrey.Scale
