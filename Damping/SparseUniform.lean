module

public import Damping.SparseBox

@[expose] public section

/-!
# Common modal constants on the string and on whole spectral windows

The choice of cap, reciprocal constant, exponent and offset is fixed
before the radius of the spectral covering. The scale threshold can
then depend on that radius. Every selection of a point in each window
obeys the same inequalities.
-/

noncomputable section
namespace Damping.Sparse

open Kirchhoff.Cascade Kirchhoff.Cascade.Factors
open Kirchhoff.Weights.Coupled Kirchhoff.Unified.Stage
open Damping.Waits Filter Set

variable {γ φ : ℝ → ℝ} {a R A L θ : ℝ} {k : ℕ}

theorem eventual_short_growth (ha : 1 < a) (h₂ : a ≤ 2) (hθ : θ < 1)
    (had : Admissible γ φ a A θ k) :
    ∀ᶠ R in atTop, ∀ i, short γ R a A (i+1) ≤ 2*short γ R a A i := by
  have hstep : a ^ θ ≤ 2 :=
    ((Real.rpow_le_rpow_of_exponent_le ha.le hθ.le).trans_eq (Real.rpow_one a)).trans h₂
  filter_upwards [(Family.of_admissible ha had).schedules,had.1] with R hR hs i
  exact (hs.1 i).2.2.2.2.1.trans
    (mul_le_mul_of_nonneg_right hstep (zero_le_one.trans (hR.Sle i)))

variable {σ : Type*} {p K : ℕ} [NeZero p] {F : Kirchhoff.Cascade.PassiveRoute.Family σ}
    {z : Param p} {f g lo hi : ℝ}

theorem eventual_window_lower (H : Chosen F a f g lo hi K z) (D : ℝ) :
    ∀ᶠ R : ℝ in atTop, ∀ (i : Label) (w : ℝ), |w - R * Ω a f g (factors z) i| ≤ D →
      freq R a i.1 ≤ max 1 (f * lo / 2)⁻¹ * w := by
  have hu := mul_pos H.lower H.low
  filter_upwards [eventually_ge_atTop (1:ℝ),eventually_ge_atTop (2*D/(f*lo))]
    with R hR hb i w hw
  have hR₀ := zero_le_one.trans hR
  have h₁ : 2*D ≤ f*lo * freq R a i.1 :=
    ((div_le_iff₀' hu).mp hb).trans
      (mul_le_mul_of_nonneg_left (le_freq hR₀ H.grows.le _) hu.le)
  have h₂ : f*lo * freq R a i.1 ≤ R * Ω a f g (factors z) i := by
    unfold freq
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (H.bounds i).1 hR₀
  have h₃ : f*lo/2 * freq R a i.1 ≤ w := by linarith only [h₁,h₂,(abs_le.mp hw).1]
  have hp := half_pos hu
  have hw₀ := (mul_pos hp (freq_pos (zero_lt_one.trans_le hR) (zero_lt_one.trans H.grows) _)).trans_le h₃
  exact ((le_inv_mul_iff₀ hp).mpr h₃).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hw₀.le)

theorem schedule_with_boxes (H : Chosen F a f g lo hi K z)
    (hγ : RegularDamping γ) (hφ : Weight φ) (hfin : Converges γ φ) :
    let Ω₀ := Ω a f g (factors z)
    let L := max 1 (f * lo / 2)⁻¹
    ∃ A : ℝ, 1 ≤ A ∧ ∃ θ : ℝ, 0 < θ ∧ θ < 1 ∧
      MonotoneOn (fun x : ℝ => x ^ θ / (1 + γ x)) (Ici 1) ∧
      ∃ k : ℕ, 1 ≤ k ∧ A ≤ a ^ (k-1) ∧ Admissible γ φ a A θ k ∧
        (∀ᶠ N : ℕ in atTop, ∃ e : Label ↪ ℕ,
          (∀ i, e i = Frequencies.index N Ω₀ i) ∧
          (∀ i, Kirchhoff.freq (e i) = (Frequencies.ω N Ω₀ i : ℝ)) ∧
          ∀ β C : ℝ, 0 < β → β ≤ 1 → 1 ≤ C*β → A^2 ≤ C →
            FrequencyBox a N β A L C (fun i => Kirchhoff.freq (e i)) γ
              (ups γ N a A) (short γ N a A) (long γ φ (tail γ φ) N a A k)) ∧
        ∀ D : ℝ, ∀ᶠ R : ℝ in atTop, ∀ (w ω : Label → ℝ),
          (∀ i, |w i - R * Ω₀ i| ≤ D) → (∀ i, |ω i - w i| ≤ 1) →
          ∀ β C : ℝ, 0 < β → β ≤ 1 → 1 ≤ C*β → A^2 ≤ C →
            FrequencyBox a R β A L C ω γ
              (ups γ R a A) (short γ R a A) (long γ φ (tail γ φ) R a A k) := by
  intro Ω₀ L
  obtain ⟨A,hA,θ,hθ,ht,hreg,k,hk,hshift,had,hs,hcap⟩ :=
    schedule_for_chosen H hγ hφ hfin
  refine ⟨A,hA,θ,hθ,ht,hreg,k,hk,hshift,had,?_,?_⟩
  · filter_upwards [hs,rounded_boxes H hγ hA had] with N hN hb
    obtain ⟨_,e,he,hω,hup,hact⟩ := hN
    exact ⟨e,he,hω,hb e hω hup hact⟩
  intro D
  have hL : 1 ≤ L := le_max_left _ _
  filter_upwards [hcap D,eventual_window_lower H (D+1),eventual_boxes hγ H.grows hA hL had]
    with R hc hl hb
  intro w ω hw hω β C hβ hβ' hC hsize
  have h (i : Label) := hc.2 w hw i (ω i) (hω i)
  refine hb _ _ hβ hβ' hC hsize ω (fun i => (h i).2.1) ?_ (fun m i hi => (h i).2.2 m hi)
  intro i
  exact hl i (ω i) ((abs_sub_le _ (w i) _).trans
    ((add_le_add (hω i) (hw i)).trans_eq (add_comm _ _)))

end Damping.Sparse
