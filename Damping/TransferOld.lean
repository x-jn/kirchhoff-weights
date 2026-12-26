module

public import Damping.TransferClock
public import Damping.TransferShift
public import Damping.GrowthOld

@[expose] public section

/-!
# The old-mode product on the full family of admissible clocks

The actual and ideal coefficients are both translated by −k².
Only the two endpoint shears need a norm comparison.
-/

noncomputable section
namespace Damping.Transfer

open Damping.Waits
open Kirchhoff Kirchhoff.Cascade.Products Kirchhoff.Unified.Stage
open Kirchhoff.Weights.Old Kirchhoff.Weights.Old.Period
open Finset Real

variable {a R θ M r ω k : ℝ} {U S H : ℕ → ℝ} {p : ℕ → ℕ}
variable {W j i s t n : ℕ} {D : Data}

def shortTail (a R : ℝ) (S : ℕ → ℝ) (j : ℕ) :=
  ∑' i : ℕ, S (j+i) / freq R a (j+i)

theorem short_summable (hw : Schedule a R U S H) (hθ : θ < 1)
    (hS : ∀ j, S (j+1) ≤ a^θ * S j) (j : ℕ) :
    Summable (fun i : ℕ => S (j+i) / freq R a (j+i)) := by
  have hr := slowRatio_pos hw.growth θ
  have hg := (hasSum_geometric_of_lt_one hr.le
    (slowRatio_lt_one hw.growth hθ)).mul_right (S j / freq R a j)
  exact Summable.of_nonneg_of_le
    (fun u => div_nonneg (zero_le_one.trans (hw.Sle _)) (freq_pos hw.rpos hw.apos _).le)
    (geom_step_iterate (U := fun j => S j / freq R a j)
      hr.le (short_clock_step hw.rpos hw.growth hS) j)
    hg.summable

theorem short_cost (hw : Schedule a R U S H) (hθ : θ < 1)
    (hS : ∀ j, S (j+1) ≤ a^θ * S j) (hω : 0 ≤ ω) (hji : j ≤ i) (n : ℕ) :
    ∑ u ∈ range n, relative a R ω i u * S (i+u) ≤ ω * shortTail a R S j := by
  have hp (l : ℕ) : 0 ≤ S l / freq R a l :=
    div_nonneg (zero_le_one.trans (hw.Sle _)) (freq_pos hw.rpos hw.apos _).le
  have hanti : Antitone (fun l => S l / freq R a l) := by
    refine antitone_nat_of_succ_le fun l => ?_
    exact (short_clock_step hw.rpos hw.growth hS l).trans
      (mul_le_of_le_one_left (hp l) (slowRatio_lt_one hw.growth hθ).le)
  have ht : ∑ u ∈ range n, S (j+u)/freq R a (j+u) ≤ shortTail a R S j :=
    (short_summable hw hθ hS j).sum_le_tsum _ (fun _ _ => hp _)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left ht hω)
  rw [mul_sum]
  refine sum_le_sum fun u _ => ?_
  change ω / freq R a (i+u) * S (i+u) ≤ _
  rw [div_mul_eq_mul_div, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (hanti (Nat.add_le_add_right hji u)) hω

def oldStep (D : Data) (a R ω : ℝ) (S H : ℕ → ℝ) (p : ℕ → ℕ) (u : ℕ) :=
  (D.arc u).U (ω / freq R a (nodeGen S H p u))

theorem regroup (D : Data) (a R ω : ℝ) (S H : ℕ → ℝ) (p : ℕ → ℕ) (hst : s ≤ t) :
    generations (D.parts (layout S H p) s t (nodeGen S H p s))
      (relative a R ω (nodeGen S H p s)) (nodeGen S H p t-nodeGen S H p s) =
        segment (oldStep D a R ω S H p) s (t-s) := by
  let L := layout S H p
  let i := nodeGen S H p s
  let n := nodeGen S H p t - i
  have ho := layout_ordered S H p
  have hf : ∀ j ≤ n, ∀ k < (D.parts L s t i j).length,
      oldStep D a R ω S H p (first L s t i j+k) =
        ((D.parts L s t i j).arc k).U (relative a R ω i j) := by
    intro j _ k hk
    have he := D.slice_length ho s t (i+j)
    change first L s t i j + (D.parts L s t i j).length = clip s t (L.start (i+j+1)) at he
    have hb := clip_interval (show clip s t (L.start (i+j)) ≤ first L s t i j+k from
      Nat.le_add_right _ _) (show first L s t i j+k < clip s t (L.start (i+j+1)) by omega)
    rw [oldStep, nodeGen_interval (j := i+j) hb.1 hb.2]
    rfl
  have h := flatten (oldStep D a R ω S H p) (D.parts L s t i) (relative a R ω i)
    (first L s t i) (n := n) (fun j _ => D.parts_next ho s t i j) hf
  rw [show first L s t i 0 = s from first_index S H p hst,
    show first L s t i (n+1) = t from last_index S H p hst] at h
  exact h

theorem all_slow (hw : Schedule a R U S H) (hM : 0 ≤ M)
    (hω : 0 < ω) (hρ : Slow M (ω/freq R a j)) (hji : j ≤ i) (u : ℕ) :
    Slow M (relative a R ω i u) := by
  refine ⟨div_pos hω (freq_pos hw.rpos hw.apos _), ?_⟩
  have hle : relative a R ω i u ≤ ω / freq R a j :=
    div_le_div_of_nonneg_left hω.le (freq_pos hw.rpos hw.apos _)
      (freq_mono hw.rpos.le hw.growth.le (by omega))
  exact (mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ 4*M^5)).trans hρ.2

theorem old_segment (h : D.Fits (layout S H p) M r s t)
    (hw : Schedule a R U S H) (hθ : θ < 1) (hS : ∀ j, S (j+1) ≤ a^θ * S j)
    (hp : ∀ m, incoming S H m ≤ p m ∧ p m ≤ incoming S H m + W)
    (hW : (W:ℝ)+1 ≤ S 0) (hM : Real.exp 1 ≤ M) (hr : 0 ≤ r) (hr' : r < 1)
    (hω : 0 < ω) (hρ : Slow M (ω/freq R a j))
    (hmark : middle S H p (4*j) ≤ s) (hst : s ≤ t)
    (he : ∑ u ∈ range (t-s), D.e (s+u) ≤ 1) :
    Controlled (prefactor M * Real.exp (Generation.rate M r / 2 * ω * shortTail a R S j))
      (segment (oldStep D a R ω S H p) s (t-s)) := by
  let i := nodeGen S H p s
  let n := nodeGen S H p t - i
  let g := D.parts (layout S H p) s t i
  have hm := (Real.exp_pos _).le.trans hM
  have hi : j ≤ i := nodeGen_lower hmark
  have ho := layout_ordered S H p
  have hg : ∀ u ≤ n, (g u).Valid M r (S (i+u)) := fun u _ =>
    h.slice_valid hst ho hm hr hr'.le (middle_cost hw hp hW (i+u))
  have hd : totalError g n ≤ 1 :=
    (D.parts_error ho (first_index S H p hst) (last_index S H p hst)).trans_le he
  have ht := controlled_generations hM hr hr' hg (fun u _ => all_slow hw hm hω hρ hi u)
    (fun u _ => hw.Sle (i+u)) hd
  rw [← regroup D a R ω S H p hst]
  refine ht.mono (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_)
    (by unfold prefactor; positivity))
  have hu := mul_le_mul_of_nonneg_left (short_cost hw hθ hS hω.le hi (n+1))
    (Generation.rate_nonneg hm hr')
  linarith only [hu]

def reducedStep (A : ℕ → Period) (a R ω k : ℝ) (S H : ℕ → ℝ) (p : ℕ → ℕ) (u : ℕ) :=
  reduced k (A u) (ω / freq R a (nodeGen S H p u))

/-- The full reduced transfer in both directions. The rate involves
the physical frequency itself, so it applies uniformly to spectral
points of a narrow cluster, including its two endpoints. -/
theorem old_reduced (h : D.Fits (layout S H p) M r s t)
    (hw : Schedule a R U S H) (hθ : θ < 1) (hS : ∀ j, S (j+1) ≤ a^θ * S j)
    (hp : ∀ m, incoming S H m ≤ p m ∧ p m ≤ incoming S H m + W)
    (hW : (W:ℝ)+1 ≤ S 0) (hM : Real.exp 1 ≤ M) (hr : 0 ≤ r) (hr' : r < 1)
    (hω : 0 < ω) (hρ : Slow (2*M) (ω/freq R a j))
    (hk : k^2 ≤ (2*M)⁻¹) (hmark : middle S H p (4*j) ≤ s) (hst : s ≤ t)
    (he : ∑ u ∈ range (t-s), D.e (s+u) ≤ 1) :
    Controlled (4 * prefactor (2*M) *
      Real.exp (Generation.rate (2*M) r / 2 * ω * shortTail a R S j))
      (segment (reducedStep D.arc a R ω k S H p) s (t-s)) := by
  have hm := (Real.one_le_exp zero_le_one).trans hM
  have h₁ := shiftedFits h hm hk hr
  have h₂ := old_segment h₁ hw hθ hS hp hW (by linarith) hr hr' hω hρ hmark hst he
  have hk' : |k| ≤ 1 := by
    have hb := hk.trans (inv_le_one_of_one_le₀ (by linarith))
    exact (sq_le_sq₀ (abs_nonneg _) zero_le_one).mp (by simpa using hb)
  rw [mul_assoc 4]
  exact reduced_control (a := D.arc) (ρ := fun u => ω / freq R a (nodeGen S H p u)) hk' h₂

end Damping.Transfer
