module

public import Weights.ConeGeometry
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Abel

/-!
# Joining two spacetime points by two inward segments
-/

@[expose] public section
noncomputable section
namespace Kirchhoff.Weights.Domains.LocalCone

open Set Metric Filter
open scoped Topology

variable {d : ℕ} {x₀ : Space d} {Ω U : Set (Space d)} {J : Set ℝ}

theorem interior (ho : IsOpen Ω) (hx : x₀ ∈ Ω) : LocalCone x₀ Ω Ω := by
  obtain ⟨r,hr,hs⟩ := Metric.isOpen_iff.mp ho _ hx
  refine ⟨0,r/2,by positivity,?_⟩
  intro x hx y hy t ht
  apply hs
  have ht' : ‖t • y‖ < r / 2 := by
    rw [norm_smul,Real.norm_of_nonneg ht.1.le]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans_lt
      (by simpa only [mem_ball,dist_zero_right] using hy)
  apply (dist_triangle _ x _).trans_lt
  rw [dist_eq_norm (x + t • y),add_sub_cancel_left]
  exact (add_lt_add ht' (mem_ball.mp hx.2)).trans_eq (add_halves r)

private theorem segment_in {p w : ℝ × Space d} {u : Space d} {s : ℝ}
    (hc : Convex ℝ J) (hp : p ∈ J ×ˢ Ω) (hw : w.1 ∈ J)
    (he : w.2 = p.2 + s • u) (hs : s ∈ Ioc (0:ℝ) 1)
    (h : ∀ t ∈ Ioc (0:ℝ) 1, p.2 + t • u ∈ Ω) :
    segment ℝ p w ⊆ J ×ˢ Ω := by
  intro q hq
  rw [segment_eq_image'] at hq
  obtain ⟨a,ha,rfl⟩ := hq
  refine ⟨hc.segment_subset hp.1 hw ?_,?_⟩
  · rw [segment_eq_image']
    exact ⟨a,ha,rfl⟩
  · change p.2 + a • (w.2 - p.2) ∈ Ω
    rw [he,add_sub_cancel_left,smul_smul]
    rcases ha.1.eq_or_lt with hz|hz
    · rw [← hz,zero_mul,zero_smul,add_zero]
      exact hp.2
    exact h _ ⟨mul_pos hz hs.1,(mul_le_of_le_one_left hs.1.le ha.2).trans hs.2⟩

theorem paths (h : LocalCone x₀ Ω U) (hu : U ⊆ Ω) (hc : Convex ℝ J)
    (t₀ : ℝ) : LocalPaths (J ×ˢ Ω) (t₀,x₀) := by
  obtain ⟨v,ε,hε,h⟩ := h
  let A := 2 / ε
  let M := A * ‖v‖
  let K := 1 + 2 * M
  have hA : 0 < A := by unfold A; positivity
  have hM : 0 ≤ M := mul_nonneg hA.le (norm_nonneg _)
  have hK : 1 ≤ K := by unfold K; linarith
  have hK' : 0 < K := zero_lt_one.trans_le hK
  refine ⟨K,hK',?_⟩
  intro r hr
  let δ := min (ε / 4) (r / K)
  have hδ : 0 < δ := by unfold δ; positivity
  have hδε : δ ≤ ε / 4 := min_le_left _ _
  have hδr : K * δ ≤ r := by
    rw [mul_comm]
    exact (le_div_iff₀ hK').mp (min_le_right _ _)
  have hδr' : δ ≤ r := (le_mul_of_one_le_left hδ.le hK).trans hδr
  refine ⟨δ,hδ,?_⟩
  intro x hx y hy
  have hxδ := mem_ball.mp hx.2
  have hyδ := mem_ball.mp hy.2
  have hx' := ball_subset_ball hδr' hx.2
  have hy' := ball_subset_ball hδr' hy.2
  by_cases heq : x = y
  · subst y
    refine ⟨x,?_,?_,by simp⟩ <;> simpa only [segment_same,singleton_subset_iff] using
      (show x ∈ (J ×ˢ Ω) ∩ ball (t₀,x₀) r from ⟨hx.1,hx'⟩)
  have hd : 0 < dist x y := dist_pos.mpr heq
  have hd' : dist x y < 2 * δ := by
    linarith [dist_triangle_right x y (t₀,x₀)]
  let s := A * dist x y
  have hs : 0 < s := mul_pos hA hd
  have hse : s * ε = 2 * dist x y := by
    unfold s A
    field_simp
  have hs' : s ≤ 1 := by
    apply (mul_le_mul_iff_of_pos_right hε).mp
    linarith
  let w : ℝ × Space d := (x.1,x.2 + s • v)
  let u := v + s⁻¹ • (x.2 - y.2)
  have hv : v ∈ ball v ε := mem_ball_self hε
  have hu' : u ∈ ball v ε := by
    have hxy : dist x.2 y.2 ≤ dist x y := le_max_right _ _
    rw [mem_ball,dist_eq_norm]
    unfold u
    rw [add_sub_cancel_left,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hs.le),
      inv_mul_lt_iff₀ hs,← dist_eq_norm,hse]
    linarith
  have hwy : w.2 = y.2 + s • u := by
    change x.2 + s • v = y.2 + s • (v + s⁻¹ • (x.2 - y.2))
    rw [smul_add,smul_inv_smul₀ hs.ne']
    abel
  have hxw : dist x w = M * dist x y := by
    rw [dist_comm]
    change dist (x.1,x.2 + s • v) (x.1,x.2) = _
    rw [dist_prod_same_left,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg hs.le]
    unfold M s
    ring
  have hw : w ∈ ball (t₀,x₀) r := by
    apply (dist_triangle _ x _).trans_lt
    rw [dist_comm w x,hxw]
    unfold K at hδr
    nlinarith [mul_le_mul_of_nonneg_left hd'.le hM]
  have hnear : ∀ p ∈ (J ×ˢ Ω) ∩ ball (t₀,x₀) δ, p.2 ∈ Ω ∩ ball x₀ ε := by
    intro p hp
    refine ⟨hp.1.2,mem_ball.mpr ?_⟩
    have hdist : dist p.2 x₀ ≤ dist p (t₀,x₀) := le_max_right _ _
    exact hdist.trans_lt ((mem_ball.mp hp.2).trans_le (by linarith))
  refine ⟨w,subset_inter ?_ ((convex_ball _ _).segment_subset hx' hw),
    subset_inter ?_ ((convex_ball _ _).segment_subset hy' hw),?_⟩
  · exact segment_in hc hx.1 hx.1.1 (show w.2 = x.2 + s • v by rfl) ⟨hs,hs'⟩
      (fun t ht => hu (h _ (hnear x hx) v hv t ht))
  · exact segment_in hc hy.1 hx.1.1 hwy ⟨hs,hs'⟩
      (fun t ht => hu (h _ (hnear y hy) u hu' t ht))
  · have htri := dist_triangle y x w
    rw [dist_comm y x] at htri
    unfold K
    nlinarith

end Kirchhoff.Weights.Domains.LocalCone
