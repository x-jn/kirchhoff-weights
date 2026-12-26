module

public import Kirchhoff.Gevrey.MovingProduct

@[expose] public section

/-!
# The actual period angle on an outgoing half

The period matrix associated with the current parameter need not equal
the moving generator obtained by dividing out a fixed connecting tail.
The two are close uniformly at every fixed depth, and their difference
is summably small beyond a deep cut. Together these give an error tending
to zero in the *sum* of angles, without a rate involving the return count.
-/

noncomputable section
namespace Kirchhoff.Unified.Select

open Cascade Cascade.HalfStay Cascade.Directions
open Gevrey.MovingProduct Gevrey.MovingSpectrum Filter Finset
open scoped Topology Classical

variable {ι : Type*} {l : Filter ι} {n : ι → ℕ}
    {A P : ι → ℕ → Op} {U : ι → Op} {d : Data} {H : ι → Half}

/-- Uniform closeness to the nominal period in the direction of indexing. -/
def Near (l : Filter ι) (n : ι → ℕ) (P : ι → ℕ → Op) (U : ι → Op) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ x in l, ∀ j < n x, ‖P x j - U x‖ ≤ ε

/-- Beyond a cut of fixed, large depth, the returns and the corresponding
period matrices have small total discrepancy. -/
def Tail (l : Filter ι) (n : ι → ℕ) (A P : ι → ℕ → Op) : Prop :=
  Tendsto (fun z : ℕ × ι => ∑ j ∈ range (n z.2 - z.1),
    ‖A z.2 (z.1+j) - P z.2 (z.1+j)‖) (deep l) (𝓝 0)

theorem Near.mono {l' : Filter ι} (h : Near l n P U) (hl : l' ≤ l) :
    Near l' n P U :=
  fun ε he => (h ε he).filter_mono hl

theorem Tail.mono {l' : Filter ι} (h : Tail l n A P) (hl : l' ≤ l) :
    Tail l' n A P := by
  refine Tendsto.mono_left h ?_
  intro t ht
  exact eventually_curry_iff.mpr ((eventually_curry_iff.mp ht).mono
    fun _ h' => h'.filter_mono hl)

/-- Recombination of the fixed-depth and deep-tail estimates. -/
theorem Tail.sum_limit (h : Tail l n A P) (hn : Tendsto n l atTop)
    (ha : Near l n A U) (hp : Near l n P U) :
    Tendsto (fun x => ∑ j ∈ range (n x), ‖A x j - P x j‖) l (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨D,hD⟩ := (eventually_curry_iff.mp
    (Tendsto.eventually h (gt_mem_nhds (half_pos hε)))).exists
  let δ := ε / 2 / (2*((D : ℝ)+1))
  have hd : 0 < δ := by unfold δ; positivity
  filter_upwards [hn.eventually (eventually_ge_atTop D),ha _ hd,hp _ hd,hD] with x hx hu hv ht
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (sum_nonneg fun _ _ => norm_nonneg _)]
  have h₁ : ∑ j ∈ range D, ‖A x j - P x j‖ ≤ (D : ℝ) * (δ+δ) := by
    simpa [mul_add] using (sum_le_sum (s := range D) (f := fun j => ‖A x j - P x j‖)
      (g := fun _ => δ+δ) fun j hj => by
        have hj' := (mem_range.mp hj).trans_le hx
        refine (norm_sub_le_norm_sub_add_norm_sub _ (U x) _).trans ?_
        rw [norm_sub_rev (U x)]
        exact add_le_add (hu _ hj') (hv _ hj'))
  have h₂ : (D : ℝ) * (δ+δ) < ε/2 := by
    calc
      _ < 2*((D : ℝ)+1)*δ := by linarith
      _ = ε/2 := mul_div_cancel₀ _ (by positivity)
  have hs := sum_range_add (fun j => ‖A x j - P x j‖) D (n x-D)
  rw [Nat.add_sub_of_le hx] at hs
  rw [hs]
  exact (add_lt_add (h₁.trans_lt h₂) ht).trans_eq (add_halves ε)

/-- The artificial generator differs from the observed return by the
nominal tail. Both tails are summable in the same depth coordinate. -/
theorem tail_generator (h : Family l d H)
    (ht : Tail l (fun x => (H x).count) (fun x => (H x).A) P) :
    Tail l (fun x => (H x).count) (fun x => (H x).W d) P := by
  obtain ⟨B,_,_,ha,hb⟩ := h.bounds
  have hsum := (h.nominal_sum.const_mul (B^2)).add ht
  rw [mul_zero,zero_add] at hsum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
    (Eventually.of_forall fun _ => sum_nonneg fun _ _ => norm_nonneg _) ?_
  filter_upwards [(deep_snd l).eventually hb] with z hz
  rw [mul_sum,← sum_add_distrib]
  refine sum_le_sum fun j hj => ?_
  have hj' := mem_range.mp hj
  have hi : z.1 + j < (H z.2).count := by omega
  refine (norm_sub_le_norm_sub_add_norm_sub _ ((H z.2).A (z.1+j)) _).trans ?_
  rw [norm_sub_rev ((H z.2).W d _)]
  exact add_le_add (Half.W_diff h.valid hi (ha _) (hz _ hi)) le_rfl

/-- Replace every generator angle by the corresponding period angle,
with a single error for the entire outgoing product. -/
theorem phase_period (h : Family l d H) (hell : ¬d.hyper)
    (hp : Near l (fun x => (H x).count) P (fun _ => d.target))
    (ht : Tail l (fun x => (H x).count) (fun x => (H x).A) P) :
    Tendsto (fun x => (H x).phase d -
      ∑ j ∈ range (H x).count, Elliptic.angle (P x j)) l (𝓝 0) := by
  obtain ⟨δ,C,hc⟩ := elliptic_box
    (show |Elliptic.tr d.target| < 2 by
      rw [h.valid.target_trace]; exact (h.valid.elliptic hell).elliptic)
  have hw : Near l (fun x => (H x).count) (fun x => (H x).W d) (fun _ => d.target) := by
    intro ε he
    filter_upwards [h.closeW he] with x hx j _
    exact hx j
  have hs := ((tail_generator h ht).sum_limit h.count hw hp).const_mul C
  rw [mul_zero] at hs
  apply Metric.tendsto_nhds.mpr
  intro ε he
  filter_upwards [h.closeW hc.radius, hp _ hc.radius,
    hs.eventually (gt_mem_nhds he)] with x hw' hp' hs'
  rw [Real.dist_eq,sub_zero,Half.phase,← sum_sub_distrib]
  refine lt_of_le_of_lt ?_ hs'
  rw [mul_sum]
  exact (abs_sum_le_sum_abs ..).trans (sum_le_sum fun j hj =>
    hc.angle (hw' j) (hp' _ (mem_range.mp hj)))

end Kirchhoff.Unified.Select
