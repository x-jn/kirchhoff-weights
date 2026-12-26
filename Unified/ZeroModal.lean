module

public import Unified.ZeroNodes

@[expose] public section

/-!
# The node criterion in weighted modal variables

Here x is frequency times displacement. Positive modes are indexed by
n = 0, 1, ... with physical frequency n + 1. Only the initial and final
spectral statements require inserting the dummy slot.
-/

noncomputable section
namespace Kirchhoff.Threshold.StringEndpoint

open Weights Set Filter
open Damping.String (positiveModes unweight slots wave solves_of_weighted_modes
  freq_mul_unweight PhysicalSingularity SmoothRealization Blowup AllWeights
  singularity_of_weighted_modes Solves)
open scoped Topology

variable {φ γ : ℝ → ℝ} {T G c : ℝ} {x v : ℝ → ℕ → ℝ}

theorem modal_escape_of_nodes (hT : 0 < T) (hx : RapidOn T x) (hv : RapidOn T v)
    (dx : ∀ t ∈ Ico 0 T, ∀ n, HasDerivWithinAt (fun s => x s n) (freq n * v t n) (Ici 0) t)
    (dv : ∀ t ∈ Ico 0 T, ∀ n, HasDerivWithinAt (fun s => v s n)
      (-(freq n * (1 + modalStrain x t)) * x t n - 2 * γ (freq n) * v t n) (Ici 0) t)
    (hG : 0 ≤ G) (hg : ∀ n, |γ (freq n)| ≤ G * freq n) (hγ : ∀ n, 0 ≤ γ (freq n))
    {ι : Type*} {l : Filter ι} [l.NeBot] {τ R : ι → ℝ} (hτ : Tendsto τ l (𝓝[<] T))
    (hR : Tendsto R l atTop) (hc : 0 < c)
    (hp : ∀ᶠ j in l, ∃ F : Finset ℕ, (∀ n ∈ F, R j ≤ freq n) ∧
      c ≤ ∑ n ∈ F, (x (τ j) n ^ 2 + v (τ j) n ^ 2)) :
    ∃ d > 0, Escape.Escapes (𝓝[<] T) x v d := by
  have hs := solves_of_weighted_modes hT hx hv dx dv
  have ha : RapidOn T (positiveModes (unweight x)) := hx.div_freq
  have hb : RapidOn T (positiveModes (slots v)) := hv
  have he := (noTrace_iff_escape hs ha hb hG hg hγ).symm.trans
    (noTrace_iff_frequent hs ha hb hG hg hγ)
  have h₁ : position (unweight x) = x := funext fun t => funext (freq_mul_unweight x t)
  have h₂ : positiveModes (slots v) = v := rfl
  rw [h₁,h₂] at he
  refine he.mpr ⟨c,hc,Defect.Frequent.of_subsequence hτ ?_⟩
  exact Escape.Escapes.of_moving hR hp

theorem modal_singularity_of_nodes (hT : 0 < T) (hx : RapidOn T x) (hv : RapidOn T v)
    (dx : ∀ t ∈ Ico 0 T, ∀ n, HasDerivWithinAt (fun s => x s n) (freq n * v t n) (Ici 0) t)
    (dv : ∀ t ∈ Ico 0 T, ∀ n, HasDerivWithinAt (fun s => v s n)
      (-(freq n * (1 + modalStrain x t)) * x t n - 2 * γ (freq n) * v t n) (Ici 0) t)
    (hG : 0 ≤ G) (hg : ∀ n, |γ (freq n)| ≤ G * freq n) (hγ : ∀ n, 0 ≤ γ (freq n))
    (hw : AllWeights φ (unweight x 0) (slots v 0))
    {ι : Type*} {l : Filter ι} [l.NeBot] {τ R : ι → ℝ} (hτ : Tendsto τ l (𝓝[<] T))
    (hR : Tendsto R l atTop) (hc : 0 < c)
    (hp : ∀ᶠ j in l, ∃ F : Finset ℕ, (∀ n ∈ F, R j ≤ freq n) ∧
      c ≤ ∑ n ∈ F, (x (τ j) n ^ 2 + v (τ j) n ^ 2)) :
    ∃ d > 0, Escape.Escapes (𝓝[<] T) x v d ∧
      Solves γ (Ico 0 T) (unweight x 0) (slots v 0) (unweight x) (slots v) ∧
      SmoothRealization T (unweight x) (slots v) ∧ Blowup T (unweight x) (slots v) ∧
      (∀ t ∈ Ico 0 T, ∀ n, freq n * coeff (wave (unweight x) t) n = x t n ∧
        coeff (velocity (wave (unweight x)) t) n = v t n) ∧
      PhysicalSingularity γ φ T d (wave (unweight x)) := by
  obtain ⟨d,hd,he⟩ := modal_escape_of_nodes hT hx hv dx dv hG hg hγ hτ hR hc hp
  exact ⟨d,hd,he,singularity_of_weighted_modes hT hx hv dx dv hG hg hγ hw hd he⟩

end Kirchhoff.Threshold.StringEndpoint

