module

public import Damping.SparseUniform
public import Damping.TransferWidth

@[expose] public section

/-!
# The physical frequency bounds before the band width

Only the two ends of the factor box enter the cap, reciprocal
bound, short-growth exponent and offset. A single scale threshold
then suffices for all arrays, even when their periods vary. The
separation threshold for two distinct labels is chosen later.
-/

noncomputable section
namespace Kirchhoff.Unified.Select

open Cascade Cascade.Factors Filter Set
open Weights.Coupled
open Damping (RegularDamping Weight Converges)
open Damping.Waits Damping.Sparse

variable {γ φ : ℝ → ℝ} {a f g lo hi A L R θ : ℝ} {k : ℕ}

/-- Every spectral point, in both the label clock and each of its
active clocks. This condition is imposed on the realized frequencies. -/
def ReadingBounds (γ φ : ℝ → ℝ) (a R A L : ℝ) (k : ℕ) (ω : Label → ℝ) : Prop :=
  (∀ i, 1 ≤ ω i ∧ ω i ≤ A * Damping.Waits.freq R a i.1 ∧
      Damping.Waits.freq R a i.1 ≤ L * ω i) ∧
  (∀ m i, i ∈ activeAt m → ω i ≤ A * Damping.Waits.freq R a (m/4)) ∧
  ∀ β C : ℝ, 0 < β → β ≤ 1 → 1 ≤ C*β → A^2 ≤ C →
    FrequencyBox a R β A L C ω γ
      (ups γ R a A) (short γ R a A) (long γ φ (tail γ φ) R a A k)

def WindowBounds (γ φ : ℝ → ℝ) (a f g lo hi A L : ℝ) (k : ℕ) : Prop :=
  ∀ D : ℝ, ∀ᶠ R : ℝ in atTop, 1 ≤ R ∧
    ∀ (p : ℕ) [NeZero p] (b : Values p), b ∈ box lo hi →
      ∀ w ω : Label → ℝ, (∀ i, |w i - R * Ω a f g b i| ≤ D) →
      (∀ i, |ω i - w i| ≤ 1) → ReadingBounds γ φ a R A L k ω

theorem schedule_before_width (hγ : RegularDamping γ) (hφ : Weight φ)
    (hfin : Converges γ φ) (ha : 1 < a) (hf : 0 < f) (hfg : f < g)
    (hlo : 0 < lo) (hhi : 1 < hi) :
    let L := max 1 (f * lo / 2)⁻¹
    ∃ A : ℝ, 1 ≤ A ∧ ∃ θ : ℝ, 0 < θ ∧ θ < 1 ∧
      MonotoneOn (fun x : ℝ => x ^ θ / (1 + γ x)) (Ici 1) ∧
      ∃ k : ℕ, 1 ≤ k ∧ A ≤ a ^ (k-1) ∧ Admissible γ φ a A θ k ∧
        WindowBounds γ φ a f g lo hi A L k ∧
        ∀ M r α : ℝ, 0 < M → 0 < α → ∀ᶠ K : ℕ in atTop,
          Damping.Transfer.Width a L⁻¹ (max A L) M r θ α K := by
  intro L
  have hL : 1 ≤ L := le_max_left _ _
  have h₀ := zero_lt_one.trans ha
  have hl := mul_pos hf hlo
  have hh := mul_pos (hf.trans hfg) (zero_lt_one.trans hhi)
  obtain ⟨A,hA,θ,ht,hθ,hreg,k,hk,hshift,had,hcap⟩ :=
    common_schedule hγ hφ hfin ha hl hh.le
  refine ⟨A,hA,θ,ht,hθ,hreg,k,hk,hshift,had,?_,?_⟩
  · intro D
    filter_upwards [hcap D,eventually_ge_atTop (2*(D+1)/(f*lo)),
      eventual_boxes hγ ha hA hL had] with R hc hR hb
    refine ⟨hc.1,?_⟩
    intro p hp b hbox w ω hw hω
    have hR₀ := zero_le_one.trans hc.1
    have bounds (i : Label) := Ω_bounds h₀ hf hfg hlo hbox i
    have hmin (i : Label) : f*lo ≤ Ω a f g b i :=
      (le_mul_of_one_le_right hl.le (one_le_pow₀ ha.le)).trans (bounds i).1
    have hmax (i : Label) : Ω a f g b i ≤ a ^ i.1 * (g*hi) :=
      (bounds i).2.trans_eq (mul_comm _ _)
    have here (i : Label) := hc.2 i.1 i.1 (Nat.le_succ _) _ _ _ (hmin i) (hmax i) (hw i) (hω i)
    have hlow (i : Label) : Damping.Waits.freq R a i.1 ≤ L * ω i := by
      have h₁ : 2*(D+1) ≤ f*lo * Damping.Waits.freq R a i.1 :=
        ((div_le_iff₀' hl).mp hR).trans
          (mul_le_mul_of_nonneg_left (le_freq hR₀ ha.le _) hl.le)
      have h₂ : f*lo * Damping.Waits.freq R a i.1 ≤ R * Ω a f g b i := by
        unfold Damping.Waits.freq
        rw [mul_left_comm]
        exact mul_le_mul_of_nonneg_left (bounds i).1 hR₀
      have he := (abs_sub_le (ω i) (w i) _).trans (add_le_add (hω i) (hw i))
      have h₃ : f*lo/2 * Damping.Waits.freq R a i.1 ≤ ω i := by
        linarith only [h₁,h₂,(abs_le.mp he).1]
      exact ((le_inv_mul_iff₀ (half_pos hl)).mpr h₃).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (zero_le_one.trans (here i).1))
    have hactive (m) (i) (hi : i ∈ activeAt m) :
        ω i ≤ A * Damping.Waits.freq R a (m/4) := by
      have hgen : i.1 ≤ m/4+1 := by
        rcases mem_active_generation hi with h|h <;> omega
      exact (hc.2 _ _ hgen _ _ _ (hmin i) (hmax i) (hw i) (hω i)).2
    exact ⟨fun i => ⟨(here i).1,(here i).2,hlow i⟩,hactive,
      fun β C hβ hβ' hC hs => hb β C hβ hβ' hC hs ω (fun i => (here i).2) hlow hactive⟩
  · intro M r α hM hα
    exact Damping.Transfer.eventually_width ha hθ (inv_pos.mpr (zero_lt_one.trans_le hL))
      (hA.trans (le_max_left _ _)) hM hα r

end Kirchhoff.Unified.Select
