module

public import Unified.JoinTail

@[expose] public section

/-! # Simultaneous smallness of the two passive families -/

noncomputable section
namespace Kirchhoff.Unified.Join
open Cascade Stage Filter Real Damping.Waits
open Terminal.GaussianMajorant (tsum_labels)
open scoped Topology

variable {a R α C E : ℝ} {U S H : ℕ → ℝ} {𝒰 𝒮 ℋ : ℝ → ℕ → ℝ}

theorem square_sum (C α : ℝ)
    (hs : Summable (moment a R α S 0 2)) :
    2 * (∑' i : Label, envelope C α S i ^ 2) =
      (4 * C ^ 2) * ∑' j, moment a R α S 0 2 j := by
  have he (j) : moment a R α S 0 2 j = cutoff α S j ^ 2 := by
    simp [moment]
  have he' : (fun i : Label => envelope C α S i ^ 2) =
      fun i : Label => C^2 * moment a R α S 0 2 i.1 := by
    funext i
    rw [he, envelope, mul_pow]
  simp only [he',tsum_mul_left,tsum_labels hs (fun j => by rw [he]; exact sq_nonneg _)]
  ring

theorem envelope_small (h : Stage.Family a 𝒰 𝒮 ℋ) (hα : 0 < α) (C : ℝ) (hE : 0 < E) :
    ∀ᶠ R : ℝ in atTop, 2 * (∑' i : Label, envelope C α (𝒮 R) i ^ 2) ≤ E/4 := by
  obtain ⟨hs,ht⟩ := h.moments hα 0 (show (0:ℝ) < 2 by norm_num)
  have he := ht.const_mul (4 * C^2)
  rw [mul_zero] at he
  filter_upwards [hs, he.eventually_le_const (by positivity : 0 < E/4)] with R hR hle
  rw [square_sum C α hR]
  exact hle

end Kirchhoff.Unified.Join
