module

public import Unified.ForecastScale
public import Weights.FactorsSpectrum

@[expose] public section

/-!
# A common modal box on all physical edges

The cap and the reciprocal bound only use the prescribed box of
frequency factors. The schedule is fixed before the scale tends to
infinity. An arbitrary bounded displacement is allowed simultaneously
for every label and every edge.
-/

noncomputable section
namespace Kirchhoff.Unified.Forecast

open Cascade (Label activeAt mem_active_generation)
open Cascade.Factors Stage Filter Damping.Waits
open Weights.Coupled

variable {σ : Type*} {p K : ℕ} [NeZero p]
    {F : Cascade.PassiveRoute.Family σ} {z : Param p}
    {a f g lo hi B L C β D R : ℝ} {γ : ℝ → ℝ} {ω : Label → ℝ}
    {𝒰 𝒮 ℋ : ℝ → ℕ → ℝ}

def cap (a g hi : ℝ) := 1 + a * (g * hi)
def reciprocal (f lo : ℝ) := max 1 (f * lo / 2)⁻¹

theorem cap_one (ha : 1 < a) (hg : 0 < g) (hh : 0 < hi) : 1 ≤ cap a g hi :=
  le_add_of_nonneg_right (mul_nonneg (zero_le_one.trans ha.le) (mul_pos hg hh).le)

theorem cap_upper (h : Chosen F a f g lo hi K z) (hR : 1 ≤ R) (hD : D ≤ R)
    (hw : ∀ i, |ω i - R * Ω a f g (factors z) i| ≤ D)
    (hb : cap a g hi ≤ B) {i : Label} {j : ℕ} (hj : i.1 ≤ j+1) :
    ω i ≤ B * Damping.Waits.freq R a j := by
  have hr := zero_le_one.trans hR
  have hh := mul_pos (h.lower.trans h.ordered) (h.low.trans (h.ratio.1.trans h.ratio.2))
  have ht := ((le_abs_self _).trans (hw i)).trans hD
  have hl : R ≤ Damping.Waits.freq R a j := le_mul_of_one_le_right hr (one_le_pow₀ h.grows.le)
  have hu := mul_le_mul_of_nonneg_left ((h.bounds i).2.trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h.grows.le hj) hh.le)) hr
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hb (hr.trans hl))
  unfold cap Damping.Waits.freq
  unfold Damping.Waits.freq at hl
  rw [pow_succ] at hu
  linarith only [hl,hu,ht]

theorem cap_lower (h : Chosen F a f g lo hi K z) (hD : 0 ≤ D)
    (hl : reciprocal f lo ≤ L) :
    ∀ᶠ R : ℝ in atTop, ∀ ω : Label → ℝ,
      (∀ i, |ω i - R * Ω a f g (factors z) i| ≤ D) →
      ∀ i, 1 ≤ ω i ∧ Damping.Waits.freq R a i.1 ≤ L*ω i := by
  filter_upwards [h.windows hD] with R hR
  intro ω hw i
  obtain ⟨hi,hlow,_⟩ := hR.2 i (ω i) (hw i)
  have hp := half_pos (mul_pos h.lower h.low)
  exact ⟨hi, ((le_inv_mul_iff₀ hp).mpr hlow).trans (mul_le_mul_of_nonneg_right
    ((le_max_right _ _).trans hl) (zero_le_one.trans hi))⟩

theorem edge_boxes (h : Chosen F a f g lo hi K z) (hf : Family a 𝒰 𝒮 ℋ)
    (hγ : ∀ x ≥ 0, 0 ≤ γ x)
    (hU : ∀ᶠ R : ℝ in atTop, ∀ j x, 0 ≤ x → x ≤ B * Damping.Waits.freq R a j → 1 + γ x ≤ 𝒰 R j)
    (hB : cap a g hi ≤ B) (hL : reciprocal f lo ≤ L) (hD : 0 ≤ D) :
    ∀ᶠ R : ℝ in atTop, ∀ ω : Label → ℝ,
      (∀ i, |ω i - R * Ω a f g (factors z) i| ≤ D) →
      ∀ β C : ℝ, 0 < β → β ≤ 1 → 1 ≤ C*β → B^2 ≤ C →
      ∀ M : ℕ, EdgeBox a R β B L C (𝒰 R) (𝒮 R) (ℋ R) ω γ M := by
  have ht := hf.total_tendsto.const_mul L
  rw [mul_zero] at ht
  have hb := (cap_one h.grows (h.lower.trans h.ordered)
    (h.low.trans (h.ratio.1.trans h.ratio.2))).trans hB
  filter_upwards [cap_lower h hD hL,hf.schedules,ht.eventually_le_const zero_lt_one,
    eventually_ge_atTop B,eventually_ge_atTop D,hU] with R hlow hw hs hR hr hu
  intro ω hω β C hβ hβ' hC hsize M
  have hp (i : Label) := zero_lt_one.trans_le (hlow ω hω i).1
  refine ⟨hw,hβ,hβ',hC,hb,(le_max_left _ _).trans hL,hsize,hR,hs,fun i _ => hp i,
    fun i _ => cap_upper h hw.scale hr hω hB (Nat.le_succ i.1),fun i _ => (hlow ω hω i).2,
    ?_,fun i _ => hγ _ (hp i).le,fun i _ j => hu j _ (hp i).le⟩
  intro i hi
  apply cap_upper h hw.scale hr hω hB
  rcases mem_active_generation hi with he | he <;> omega

end Kirchhoff.Unified.Forecast
