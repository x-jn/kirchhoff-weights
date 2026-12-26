module

public import Kirchhoff.Gevrey.MovingProductEstimate
public import Kirchhoff.Gevrey.MovingSpectrumAlgebra

@[expose] public section

/-!
# The moving generator of a half-stay

After removing the fixed connecting tail, each step is near its nominal
period. The price for replacing the true step by this generator on a deep
interval is summably small. Convergence at each fixed depth alone would
not give the estimate on the moving interval.
-/

noncomputable section

namespace Kirchhoff.Gevrey.MovingProduct

open Cascade Cascade.Products Cascade.HalfStay Cascade.Directions
open MovingSpectrum Finset Filter
open scoped Topology Classical

variable {ι : Type*} {l : Filter ι} {H : ι → Half} {d : Data} {B ε : ℝ}

theorem deep_fst (l : Filter ι) : Tendsto Prod.fst (deep l) atTop :=
  tendsto_fst.mono_left curry_le_prod

theorem deep_snd (l : Filter ι) : Tendsto Prod.snd (deep l) l :=
  tendsto_snd.mono_left curry_le_prod

/-- A statement in the physical index only can be recovered from a
statement holding on all sufficiently deep cuts. -/
theorem deep_iff {p : ι → Prop} : (∀ᶠ z in deep l, p z.2) ↔ ∀ᶠ i in l, p i := by
  change (∀ᶠ _ : ℕ in atTop, ∀ᶠ i in l, p i) ↔ _
  exact ⟨fun h => h.exists.choose_spec, fun h => Eventually.of_forall (fun _ => h)⟩

theorem deep_tendsto_iff {α : Type*} {f : ι → α} {m : Filter α} :
    Tendsto (fun z => f z.2) (deep l) m ↔ Tendsto f l m :=
  ⟨fun h _ hs => deep_iff.mp (h.eventually hs), fun h => h.comp (deep_snd l)⟩

theorem Half.W_sub_W {h k : Half} {j m : ℕ} (hj : j < h.count) (hm : m < k.count)
    (hc : ‖d.target‖ ≤ B) (ha : ‖d.A j‖ ≤ B) (hb : ‖k.A m‖ ≤ B) :
    ‖h.W d j - k.W d m‖ ≤ B^2 * (‖h.A j - k.A m‖ + ‖d.A j - d.A m‖) := by
  have hp : 0 ≤ B := (norm_nonneg _).trans hc
  rw [W, W, ite_eq_left hj, ite_eq_left hm, ← sub_mul]
  have hx : h.A j * adjugate (d.A j) - k.A m * adjugate (d.A m) =
      (h.A j - k.A m) * adjugate (d.A j) + k.A m * (adjugate (d.A j) - adjugate (d.A m)) := by
    rw [sub_mul, mul_sub]
    abel
  rw [hx]
  refine (norm_mul_le ..).trans ((mul_le_mul (norm_add_le ..) hc (norm_nonneg _)
    (by positivity)).trans ?_)
  have hu := (norm_mul_le (h.A j - k.A m) (adjugate (d.A j))).trans
    (mul_le_mul_of_nonneg_left ((norm_adjugate _).le.trans ha) (norm_nonneg _))
  have hv := (norm_mul_le (k.A m) (adjugate (d.A j) - adjugate (d.A m))).trans
    (mul_le_mul hb (norm_adjugate_sub ..).le (norm_nonneg _) hp)
  exact (mul_le_mul_of_nonneg_right (add_le_add hu hv) hp).trans_eq (by ring)

theorem Half.W_close {h : Half} (v : Valid d) {j : ℕ} (hj : j < h.count)
    (hc : ‖d.target‖ ≤ B) (ha : ‖d.A j‖ ≤ B) :
    ‖h.W d j - d.target‖ ≤ B^2 * ‖h.A j - d.A j‖ := by
  have hp : 0 ≤ B := (norm_nonneg _).trans hc
  have he : h.W d j - d.target = (h.A j - d.A j) * adjugate (d.A j) * d.target := by
    rw [W, ite_eq_left hj, sub_mul, sub_mul, mul_adjugate (v.det _), one_mul]
  rw [he]
  exact (norm_mul_le ..).trans ((mul_le_mul ((norm_mul_le ..).trans
    (mul_le_mul_of_nonneg_left ((norm_adjugate _).le.trans ha) (norm_nonneg _))) hc
    (norm_nonneg _) (by positivity)).trans_eq (by ring))

theorem Half.W_diff {h : Half} (v : Valid d) {j : ℕ} (hj : j < h.count)
    (ha : ‖d.A j‖ ≤ B) (hb : ‖h.A j‖ ≤ B) :
    ‖h.A j - h.W d j‖ ≤ B^2 * ‖d.A j - d.target‖ := by
  have hp : 0 ≤ B := (norm_nonneg _).trans ha
  have he : h.A j - h.W d j = h.A j * adjugate (d.A j) * (d.A j - d.target) := by
    rw [W, ite_eq_left hj, mul_sub, mul_assoc _ _ (d.A j), adjugate_mul (v.det _), mul_one]
  rw [he]
  exact (norm_mul_le ..).trans (mul_le_mul_of_nonneg_right
    ((norm_mul_le ..).trans ((mul_le_mul hb ((norm_adjugate _).le.trans ha)
      (norm_nonneg _) hp).trans_eq (sq B).symm)) (norm_nonneg _))

private theorem det_mul (S T : Op) : (S*T).det = S.det * T.det := by
  rw [ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_mul, map_mul]

theorem Half.W_det {h : Half} (v : Valid d)
    (hd : ∀ j < h.count, (h.A j).det = 1) (j : ℕ) : (h.W d j).det = 1 := by
  unfold W
  split
  · rename_i hj
    rw [det_mul, det_mul, hd j hj, det_adjugate, v.det, v.target_unit]
    simp
  · exact v.target_unit


theorem Half.g_one (h : Half) (d : Data) (j : ℕ) : 1 ≤ h.g d j :=
  root_ge _

theorem Half.g_sub_factors (h : Half) (d : Data) (j : ℕ) :
    ‖h.factors d j - (root (h.W d j))⁻¹ • h.W d j‖ ≤ ‖h.A j - h.W d j‖ := by
  rw [factors, scaled, b, ← smul_sub (root (h.W d j))⁻¹ (h.A j) (h.W d j), norm_smul, Real.norm_eq_abs, abs_inv]
  exact mul_le_of_le_one_left (norm_nonneg _)
    (inv_le_one_of_one_le₀ (root_ge _))

/-- A local estimate of the total movement of artificial period matrices.
Only the final jump to the nominal period uses the uniform bound ε. -/
theorem Half.variation_bound (h : Half) (d : Data) {r : ℕ}
    (hc : ‖d.target‖ ≤ B) (ha : ∀ j, ‖d.A j‖ ≤ B) (hb : ∀ j < h.count, ‖h.A j‖ ≤ B)
    (hr : r ≤ h.count) (he : ∀ j, ‖h.W d j - d.target‖ ≤ ε) :
    ∑ j ∈ range (h.count-r), ‖h.W d (r+j) - h.W d (r+j+1)‖ ≤
      B^2 * (variation h.A r (h.count-r) + variation d.A r (h.count-r)) + ε := by
  have hε : 0 ≤ ε := (norm_nonneg _).trans (he 0)
  by_cases hi : r = h.count
  · simp [hi, variation, hε]
  have h' : h.count-r = h.count-r-1+1 := by omega
  nth_rw 1 [h',sum_range_succ]
  apply add_le_add
  · rw [variation, variation, ← sum_add_distrib, mul_sum]
    apply sum_le_sum
    intro j hj
    have h₀ := mem_range.mp hj
    exact W_sub_W (by omega) (by omega) hc (ha _) (hb _ (by omega))
  · have hfin : h.W d (r+(h.count-r-1)+1) = d.target := by
      rw [W, ite_eq_right (by omega)]
    rw [hfin]
    apply he

theorem variation_le (A : ℕ → Op) (U : Op) (r n : ℕ) :
    variation A r n ≤ 2 * ∑ j ∈ range n, ‖A (r+j) - U‖ := by
  let f := fun j => ‖A j - U‖
  have h : ∀ j, 0 ≤ f j := fun _ => norm_nonneg _
  have hl := subsum (r := r) (s := r) (k := n-1) (n := n) h le_rfl (by omega)
  by_cases hn : n = 0
  · simp [variation, hn]
  have hr := subsum (r := r) (s := r+1) (k := n-1) (n := n) h (by omega) (by omega)
  rw [two_mul]
  apply le_trans _ (add_le_add hl hr)
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro j _
  dsimp [f]
  rw [show r+1+j = r+j+1 by omega, norm_sub_rev (A (r+j+1))]
  exact norm_sub_le_norm_sub_add_norm_sub _ _ _


/-- One finite estimate for the accumulated defect. The geometric part is
measured only against the nominal tail, not multiplied by the length. -/
theorem Half.cost_bound (h : Half) (v : Valid d) {r : ℕ} {C : ℝ} (hC : 0 ≤ C)
    (hc : ‖d.target‖ ≤ B) (ha : ∀ j, ‖d.A j‖ ≤ B) (hb : ∀ j < h.count, ‖h.A j‖ ≤ B)
    (hr : r ≤ h.count) (he : ∀ j, ‖h.W d j - d.target‖ ≤ ε) :
    ∑ j ∈ range (h.count-r), cost (h.factors d) (h.W d) C (r+j) ≤
    C * (B^2 * (variation h.A r (h.count-r) +
      3 * ∑ j ∈ range (h.count-r), ‖d.A (r+j) - d.target‖) + ε) := by
  simp only [cost, ← mul_sum, sum_add_distrib]
  apply mul_le_mul_of_nonneg_left _ hC
  have hgap :
      (∑ j ∈ range (h.count-r), ‖h.factors d (r+j) -
        (root (h.W d (r+j)))⁻¹ • h.W d (r+j)‖) ≤
      B^2 * ∑ j ∈ range (h.count-r), ‖d.A (r+j) - d.target‖ := by
    rw [mul_sum]
    refine sum_le_sum fun j hj => ?_
    have hj' := mem_range.mp hj
    exact (g_sub_factors h d _).trans (W_diff v (by omega) (ha _) (hb _ (by omega)))
  apply (add_le_add hgap (variation_bound h d hc ha hb hr he)).trans
  have hv := mul_le_mul_of_nonneg_left (variation_le d.A d.target r (h.count-r)) (sq_nonneg B)
  linarith only [hv]

namespace Family

variable (h : Family l d H)

include h

theorem bounds : ∃ B : ℝ, 1 ≤ B ∧ ‖d.target‖ ≤ B ∧ (∀ j, ‖d.A j‖ ≤ B) ∧
    ∀ᶠ i in l, ∀ j < (H i).count, ‖(H i).A j‖ ≤ B := by
  obtain ⟨M,q,hM,hq,hq',hv⟩ := h.valid.tail
  have hh (j : ℕ) : ‖d.A j‖ ≤ M + ‖d.target‖ :=
    (norm_le_norm_sub_add _ d.target).trans (add_le_add
      ((hv j).trans (mul_le_of_le_one_right hM (pow_le_one₀ hq hq'.le))) le_rfl)
  refine ⟨1 + (M + ‖d.target‖), by linarith [norm_nonneg d.target],
    by linarith, fun j => by linarith [hh j], ?_⟩
  filter_upwards [h.close 1 zero_lt_one] with i hi j hj
  exact (norm_le_norm_sub_add _ (d.A j)).trans (add_le_add (hi _ hj) (hh j))

theorem closeW {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in l, ∀ j, ‖(H i).W d j - d.target‖ ≤ ε := by
  obtain ⟨B,hB,hc,ha,_⟩ := h.bounds
  have hp := zero_lt_one.trans_le hB
  filter_upwards [h.close (ε/B^2) (by positivity)] with i hi j
  by_cases hj : j < (H i).count
  · exact (Half.W_close h.valid hj hc (ha _)).trans
      ((le_div_iff₀' (by positivity : 0 < B^2)).mp (hi j hj))
  · simp [Half.W, hj, hε.le]

theorem detW : ∀ᶠ i in l, ∀ j, ((H i).W d j).det = 1 := by
  filter_upwards [h.det] with i hi
  exact Half.W_det h.valid hi

theorem depth_le : ∀ᶠ z in deep l, z.1 ≤ (H z.2).count :=
  eventually_curry_iff.mpr (Eventually.of_forall fun D => h.count.eventually (eventually_ge_atTop D))

theorem tail_count : Tendsto (fun z => (H z.2).count - z.1) (deep l) atTop := by
  refine tendsto_atTop.2 (fun n => eventually_curry_iff.mpr (Eventually.of_forall fun D => ?_))
  filter_upwards [h.count.eventually (eventually_ge_atTop (n + D))] with i hi
  omega

theorem nominal_sum :
    Tendsto (fun z => ∑ j ∈ range ((H z.2).count - z.1),
      ‖d.A (z.1+j) - d.target‖) (deep l) (𝓝 0) := by
  obtain ⟨M,q,hM,hq,hq',hv⟩ := h.valid.tail
  have ht := ((tendsto_pow_atTop_nhds_zero_of_lt_one hq hq').comp
    (deep_fst l)).const_mul (M/(1-q))
  rw [mul_zero] at ht
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun _ => sum_nonneg fun _ _ => norm_nonneg _)
    (fun _ => geometric_total hM hq hq' hv _ _)

theorem cost_limit {C : ℝ} (hC : 0 < C) :
    Tendsto (fun z => ∑ j ∈ range ((H z.2).count - z.1),
      cost ((H z.2).factors d) ((H z.2).W d) C (z.1+j)) (deep l) (𝓝 0) := by
  obtain ⟨B,_,hc,ha,hb⟩ := h.bounds
  have ht := ((h.tv.add (h.nominal_sum.const_mul 3)).const_mul (B^2)).const_mul C
  simp only [mul_zero, add_zero] at ht
  rw [Metric.tendsto_nhds]
  intro t ht'
  have he : 0 < t / 2 / C := by positivity
  filter_upwards [ht.eventually (gt_mem_nhds (half_pos ht')), h.depth_le,
    (deep_snd l).eventually hb, (deep_snd l).eventually (h.closeW he)] with z hz hd hb' hw
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (sum_nonneg fun _ _ => by unfold cost; positivity)]
  apply lt_of_le_of_lt ((H z.2).cost_bound h.valid hC.le hc ha hb' hd hw)
  rw [mul_add, mul_div_cancel₀ _ hC.ne']
  linarith only [hz,ht']

end Family
end Kirchhoff.Gevrey.MovingProduct
