module

public import Weights.ClusterPackets

@[expose] public section

/-!
# Uniform time and parameter bounds on one packet

The constants depend on a single parameter ball and a common coefficient
bound. They do not depend on the number or the frequencies of the other
packets. The initial value on the ball is constant.
-/

noncomputable section
namespace Damping.Clusters

open Set Filter Real Kirchhoff.Weights.Cluster
open scoped NNReal

variable {σ : Param} {r T B Λ a P : ℝ} {A : ℝ → Family Pair}
  {X : ℝ → C(Band σ r,Pair)} {z : Pair}

def responseRadius (Λ a B P : ℝ) := P * exp (Λ*a*B)
def responseParam (Λ a B P : ℝ) :=
  gronwallBound 0 (Λ*a) (a * responseRadius Λ a B P) B

def responseLip (Λ a B P : ℝ) : ℝ≥0 :=
  (Λ*a*responseRadius Λ a B P + responseParam Λ a B P).toNNReal

theorem response_bounds (hΛ : 0 ≤ Λ) (ha : 0 ≤ a)
    (hT : T ≤ B) (hQ : ∀ q : Band σ r, ‖q.val‖ ≤ Λ)
    (hA : ∀ t ∈ Icc 0 T, ‖A t‖ ≤ a)
    (hz : ‖z‖ ≤ P) (h₀ : ∀ q, X 0 q = z)
    (hX : ∀ q : Band σ r, ∀ t ∈ Icc 0 T,
      HasDerivWithinAt (fun u => X u q) (A t q.val (X t q)) (Icc 0 T) t) :
    let R := responseRadius Λ a B P
    (∀ t ∈ Icc 0 T, ∀ q, ‖X t q‖ ≤ R) ∧
      ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, ∀ p q : Band σ r,
        ‖X s p - X t q‖ ≤ Λ*a*R*‖s-t‖ + responseParam Λ a B P * ‖p.val-q.val‖ := by
  let R := responseRadius Λ a B P
  have hP := (norm_nonneg _).trans hz
  have hR : 0 ≤ R := mul_nonneg hP (exp_pos _).le
  have hK := mul_nonneg hΛ ha
  have hcont (q : Band σ r) : ContinuousOn (fun t => X t q) (Icc 0 T) :=
    fun t ht => (hX q t ht).continuousWithinAt
  have hder (q : Band σ r) (t : ℝ) (ht : t ∈ Ico 0 T) :
      HasDerivWithinAt (fun u => X u q) (A t q.val (X t q)) (Ici t) t := by
    apply (hX q t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin
    exact mem_of_superset (Icc_mem_nhdsGE ht.2) (Icc_subset_Icc_left ht.1)
  have hbound (t : ℝ) (ht : t ∈ Icc 0 T) (q : Band σ r) : ‖X t q‖ ≤ R := by
    have hg := norm_le_gronwallBound_of_norm_deriv_right_le (K := Λ*a) (ε := 0)
      (f' := fun s => A s q.val (X s q)) (hcont q) (hder q)
      (show ‖X 0 q‖ ≤ P by rw [h₀]; exact hz)
      (fun s hs => by
        rw [add_zero]
        exact op_param_bound (hQ q) (hA s (Ico_subset_Icc_self hs)) le_rfl) t ht
    rw [sub_zero] at hg
    refine hg.trans ((gronwallBound_mono hP le_rfl hK (ht.2.trans hT)).trans_eq ?_)
    exact gronwallBound_ε0 _ _ _
  refine ⟨hbound,?_⟩
  intro s hs t ht p q
  have htime : ‖X s p - X t p‖ ≤ Λ*a*R*‖s-t‖ :=
    (convex_Icc _ _).norm_image_sub_le_of_norm_hasDerivWithin_le (hX p)
      (fun u hu => op_param_bound (hQ p) (hA u hu) (hbound u hu p)) ht hs
  have htri := dist_triangle (X s p) (X t p) (X t q)
  simp only [dist_eq_norm] at htri
  refine htri.trans (add_le_add htime ?_)
  let D := fun u => A u p.val (X u p) - A u q.val (X u q)
  have hD (u : ℝ) (hu : u ∈ Ico 0 T) :
      ‖D u‖ ≤ Λ*a*‖X u p-X u q‖ + ‖p.val-q.val‖*a*R := by
    have hA' := hA u (Ico_subset_Icc_self hu)
    have he : D u = A u p.val (X u p-X u q) + A u (p.val-q.val) (X u q) := by
      rw [map_sub,map_sub]
      change A u p.val (X u p) - A u q.val (X u q) =
        (A u p.val (X u p) - A u p.val (X u q)) +
        (A u p.val (X u q) - A u q.val (X u q))
      abel
    rw [he]
    exact (norm_add_le _ _).trans (add_le_add
      (op_param_bound (hQ p) hA' le_rfl)
      (op_param_bound le_rfl hA' (hbound u (Ico_subset_Icc_self hu) q)))
  have hg := norm_le_gronwallBound_of_norm_deriv_right_le
    (f := fun u => X u p-X u q) (f' := D) ((hcont p).sub (hcont q))
    (fun u hu => (hder p u hu).sub (hder q u hu))
    (show ‖X 0 p-X 0 q‖ ≤ 0 by simp [h₀]) hD t ht
  rw [sub_zero] at hg
  refine hg.trans ((gronwallBound_mono le_rfl
    (mul_nonneg (mul_nonneg (norm_nonneg _) ha) hR) hK (ht.2.trans hT)).trans_eq ?_)
  simp only [gronwallBound, responseParam, R]
  split <;> ring

/-- The stopped response is Lipschitz in the product of time and both
spectral coordinates. -/
theorem response_lipschitz (hΛ : 0 ≤ Λ) (ha : 0 ≤ a)
    (hₜ : 0 ≤ T) (hT : T ≤ B) (hQ : ∀ q : Band σ r, ‖q.val‖ ≤ Λ)
    (hA : ∀ t ∈ Icc 0 T, ‖A t‖ ≤ a)
    (hz : ‖z‖ ≤ P) (h₀ : ∀ q, X 0 q = z)
    (hX : ∀ q : Band σ r, ∀ t ∈ Icc 0 T,
      HasDerivWithinAt (fun u => X u q) (A t q.val (X t q)) (Icc 0 T) t) :
    LipschitzWith (responseLip Λ a B P)
      (fun p : ↥(Icc 0 B) × Band σ r => X (projIcc 0 T hₜ p.1.val) p.2) := by
  let R := responseRadius Λ a B P
  have hR : 0 ≤ R := mul_nonneg ((norm_nonneg _).trans hz) (exp_pos _).le
  have hK := mul_nonneg hΛ ha
  have hJ : 0 ≤ responseParam Λ a B P :=
    (gronwallBound_x0 0 (Λ*a) (a*R)).symm.trans_le
      (gronwallBound_mono le_rfl (mul_nonneg ha hR) hK (hₜ.trans hT))
  have h := (response_bounds hΛ ha hT hQ hA hz h₀ hX).2
  refine LipschitzWith.of_dist_le_mul (fun p q => ?_)
  have ht : dist (projIcc 0 T hₜ p.1.val) (projIcc 0 T hₜ q.1.val) ≤ dist p q := by
    have hf := (LipschitzWith.projIcc hₜ).dist_le_mul p.1.val q.1.val
    simp only [NNReal.coe_one, one_mul] at hf
    exact hf.trans (le_max_left _ _)
  have hp : dist p.2.val q.2.val ≤ dist p q := le_max_right _ _
  rw [Subtype.dist_eq, dist_eq_norm] at ht
  rw [dist_eq_norm] at hp
  rw [dist_eq_norm (X _ _)]
  refine (h _ (projIcc 0 T hₜ p.1.val).property _ (projIcc 0 T hₜ q.1.val).property _ _).trans ?_
  refine (add_le_add (mul_le_mul_of_nonneg_left ht (mul_nonneg hK hR))
    (mul_le_mul_of_nonneg_left hp hJ)).trans ?_
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal _) dist_nonneg

end Damping.Clusters
