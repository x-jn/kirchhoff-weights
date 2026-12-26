module

public import Unified.StageCalendar
public import Damping.GrowthPast

@[expose] public section

/-!
# Uniform damping estimates on the actual time schedule

Each label has one damping value g, with 1+g ≤ U l. A duration D i
always refers to the rescaled clock of the step i. The product exponent
uses the physical time scale in that step. Past and future
estimates both use finite step intervals, so no regularity in g enters.
-/

noncomputable section
namespace Kirchhoff.Unified.Stage

open Damping.Waits Real Filter Finset
open scoped Topology

/-- Rescaled damping of a fixed label, i.e. the number ς in §4. -/
def damping (a R β g : ℝ) (S H : ℕ → ℝ) (p : ℕ → ℕ) (i : ℕ) : ℝ :=
  √β * g / freq R a (nodeGen S H p i)

/-- Exponent of the physical multiplier on a single step. -/
def exponent (a R β g : ℝ) (S H : ℕ → ℝ) (p : ℕ → ℕ) (D : ℕ → ℝ) (i : ℕ) : ℝ :=
  damping a R β g S H p i * D i

variable {a R α β g d C : ℝ} {U S H D D' Δ : ℕ → ℝ} {p : ℕ → ℕ}
    {K W l : ℕ} {F : Finset ℕ}

namespace Schedule

theorem damping_nonneg (h : Schedule a R U S H) (hg : 0 ≤ g) (β : ℝ) (p : ℕ → ℕ) (i : ℕ) :
    0 ≤ damping a R β g S H p i :=
  div_nonneg (mul_nonneg (sqrt_nonneg _) hg) (freq_pos h.rpos h.apos _).le

theorem damping_le (h : Schedule a R U S H) (hβ : β ≤ 1) (hg0 : 0 ≤ g) (hg : 1+g ≤ U l)
    (p : ℕ → ℕ) (i : ℕ) :
    damping a R β g S H p i ≤ U l * radius a R U S H p i := by
  have hu := scaled_damping_le (γ := fun _ => g) (ω := 0) hβ hg0 hg
  rw [damping,radius,err,← mul_div_assoc]
  exact div_le_div_of_nonneg_right
    (hu.trans (le_mul_of_one_le_right (zero_le_one.trans (h.one l)) (h.one _)))
    (freq_pos h.rpos h.apos _).le

theorem exponent_nonneg (h : Schedule a R U S H) (hg : 0 ≤ g) (β : ℝ)
    (p : ℕ → ℕ) {i : ℕ} (hD : 0 ≤ D i) :
    0 ≤ exponent a R β g S H p D i :=
  mul_nonneg (h.damping_nonneg hg β p i) hD

theorem exponent_sum (h : Schedule a R U S H) (hp : Allowed S H W p) (hβ : β ≤ 1)
    (hg0 : 0 ≤ g) (hg : 1+g ≤ U l) (hd : 0 ≤ d) (hD : ∀ i ∈ F, D i ≤ d) :
    ∑ i ∈ F, exponent a R β g S H p D i ≤ count W * d * total a R U H * U l :=
  node_exposure_le (C := count W) (J := nodeGen S H p) (H := H) (w := err U R a)
    (b := damping a R β g S H p) (nodeGen_count h.Sle h.Smono h.Hmono h.upper hp F)
    (zero_le_one.trans (h.one l)) hd hD (fun _ => (h.errpos _).le) h.finite_shift
    (fun i _ => ⟨h.damping_nonneg hg0 _ _ i,h.damping_le hβ hg0 hg _ i⟩)

theorem band_exponent_sum (h : Schedule a R U S H) (hp : Allowed S H W p) (hβ : β ≤ 1)
    (hg0 : 0 ≤ g) (hg : 1+g ≤ U l) (hd : 0 ≤ d) (hD : ∀ i ∈ F, D i ≤ d)
    (hband : ∀ i ∈ F, l ≤ nodeGen S H p i + K + 1) :
    ∑ i ∈ F, exponent a R β g S H p D i ≤ count W * d * total a R U H * a^(K+1) :=
  band_damping_sum_le (C := count W) (J := nodeGen S H p) (H := H)
    h.rpos h.growth hβ hg0 hg h.one (fun j => ⟨h.Umono (Nat.le_succ j),h.step j⟩)
    hband (nodeGen_count h.Sle h.Smono h.Hmono h.upper hp F) hd hD h.finite_shift

end Schedule

namespace Ready

theorem U_le_freq (h : Ready a R α U S H K) (l : ℕ) : U l ≤ freq R a l :=
  (le_add_of_nonneg_right (sq_nonneg _)).trans
    ((h.lower _).trans ((h.upper _).trans (h.long_le h.small l)))

/-- The label frequency is independent of the clock of the observed step. -/
theorem exponent_change (h : Ready a R α U S H K) (hβ : β ≤ 1) (hg0 : 0 ≤ g)
    (hg : 1+g ≤ U l) {i : ℕ} (hD : |D i - D' i| ≤ C * Δ i) (p : ℕ → ℕ) :
    |exponent a R β g S H p D i - exponent a R β g S H p D' i| ≤
      C * freq R a l * (radius a R U S H p i * Δ i) := by
  rw [exponent,exponent,← mul_sub,abs_mul,abs_of_nonneg (h.damping_nonneg hg0 β p i)]
  have hu := (h.damping_le hβ hg0 hg p i).trans
    (mul_le_mul_of_nonneg_right (h.U_le_freq l) (h.radius_pos p i).le)
  exact (mul_le_mul hu hD (abs_nonneg _) (mul_nonneg (freq_pos h.rpos h.apos _).le
    (h.radius_pos p _).le)).trans_eq (by ring)

theorem exponent_change_sum (h : Ready a R α U S H K) (hβ : β ≤ 1)
    (hg0 : 0 ≤ g) (hg : 1+g ≤ U l) (hD : ∀ i ∈ F, |D i - D' i| ≤ C * Δ i) (p : ℕ → ℕ) :
    ∑ i ∈ F, |exponent a R β g S H p D i - exponent a R β g S H p D' i| ≤
      C * freq R a l * ∑ i ∈ F, radius a R U S H p i * Δ i := by
  rw [Finset.mul_sum]
  exact sum_le_sum fun i hi => h.exponent_change hβ hg0 hg (hD i hi) p

end Ready

structure DampingReady (a R α : ℝ) (U S H : ℕ → ℝ) (K W : ℕ) (d : ℝ) : Prop
    extends Ready a R α U S H K where
  duration : 0 ≤ d
  small_exponent : count W * d * total a R U H ≤ α/64
  band_exponent : count W * d * total a R U H * a^(K+1) ≤ log 2

theorem Family.damping_ready {𝒰 𝒮 ℋ : ℝ → ℕ → ℝ} (h : Family a 𝒰 𝒮 ℋ)
    (hα : 0 < α) (K W : ℕ) (hd : 0 ≤ d) :
    ∀ᶠ R : ℝ in atTop, DampingReady a R α (𝒰 R) (𝒮 R) (ℋ R) K W d := by
  have he := h.total_tendsto.const_mul (count W * d)
  rw [mul_zero] at he
  have hb := he.mul_const (a^(K+1))
  rw [zero_mul] at hb
  filter_upwards [h.ready hα K, he.eventually_le_const (show 0 < α/64 by positivity),
    hb.eventually_le_const (log_pos (by norm_num : (1:ℝ)<2))] with R t hu hv
  exact ⟨t,hd,hu,hv⟩

namespace DampingReady

theorem full (h : DampingReady a R α U S H K W d) (hp : Allowed S H W p)
    (hβ : β ≤ 1) (hg0 : 0 ≤ g) (hg : 1+g ≤ U l) (hD : ∀ i ∈ F, D i ≤ d) :
    ∑ i ∈ F, exponent a R β g S H p D i ≤ α / 64 * S l := by
  have hu : U l ≤ S l := (le_add_of_nonneg_right (sq_nonneg _)).trans (h.lower l)
  exact (h.exponent_sum hp hβ hg0 hg h.duration hD).trans
    (mul_le_mul h.small_exponent hu (zero_le_one.trans (h.one l))
      (div_nonneg h.alpha.le (by norm_num)))

theorem band (h : DampingReady a R α U S H K W d) (hp : Allowed S H W p)
    (hβ : β ≤ 1) (hg0 : 0 ≤ g) (hg : 1+g ≤ U l) (hD : ∀ i ∈ F, D i ≤ d)
    (hband : ∀ i ∈ F, l ≤ nodeGen S H p i + K + 1) :
    exp (∑ i ∈ F, exponent a R β g S H p D i) ≤ 2 := by
  rw [← exp_log (by norm_num : (0:ℝ)<2),exp_le_exp]
  exact (h.band_exponent_sum hp hβ hg0 hg h.duration hD hband).trans h.band_exponent

end DampingReady
end Kirchhoff.Unified.Stage
