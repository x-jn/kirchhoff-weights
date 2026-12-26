module

public import Weights.ConeWords
public import Weights.ConeSlope

/-!
# The spacetime differential in coordinates

Writing the differential explicitly lets us extend it to the boundary
component by component. The resulting field need not use a choice of
differential on the closed set.
-/

@[expose] public section
noncomputable section
namespace Kirchhoff.Weights.Domains.Cone

open Set Filter
open scoped ContDiff Topology

variable {d : ℕ} {Ω T : Set (Space d)} {J : Set ℝ} {F : ℝ × Space d → ℝ}

def axis (i : Fin d) : (ℝ × Space d) →L[ℝ] ℝ :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).comp (ContinuousLinearMap.snd ℝ ℝ (Space d))

def combine (a : ℝ) (b : Fin d → ℝ) : (ℝ × Space d) →L[ℝ] ℝ :=
  a • ContinuousLinearMap.fst ℝ ℝ (Space d) + ∑ i, b i • axis i

theorem combine_eq (L : (ℝ × Space d) →L[ℝ] ℝ) :
    combine (L (1,0)) (fun i => L (0,dir i)) = L := by
  apply ContinuousLinearMap.ext
  rintro ⟨t,x⟩
  have hs : ((0:ℝ),x) = ∑ i, x i • ((0:ℝ),dir i) := by
    calc
      _ = (ContinuousLinearMap.inr ℝ ℝ (Space d)) (∑ i, x i • dir i) := by rw [sum_dir]; rfl
      _ = _ := by simp only [map_sum,map_smul]; rfl
  have he : (t,x) = t • ((1:ℝ),(0 : Space d)) + ∑ i, x i • ((0:ℝ),dir i) := by
    rw [← hs]
    simp
  unfold combine
  change L (1,0) * t + (∑ i, L (0,dir i) • axis i) (t,x) = L (t,x)
  rw [sum_apply]
  change L (1,0) * t + ∑ i, L (0,dir i) * x i = L (t,x)
  conv_rhs => rw [he,map_add,map_sum]
  simp only [map_smul,smul_eq_mul,mul_comm]

theorem combine_norm {a A : ℝ} {b B : Fin d → ℝ} (ha : ‖a‖ ≤ A) (hb : ∀ i, ‖b i‖ ≤ B i) :
    ‖combine a b‖ ≤ A * ‖ContinuousLinearMap.fst ℝ ℝ (Space d)‖ +
      ∑ i, B i * ‖axis i‖ := by
  unfold combine
  refine (norm_add_le _ _).trans (add_le_add ?_
    ((norm_sum_le _ _).trans (Finset.sum_le_sum ?_)))
  · rw [norm_smul]
    exact mul_le_mul_of_nonneg_right ha (norm_nonneg _)
  · intro i _
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right (hb i) (norm_nonneg _)

theorem smooth_combine {S : Set (ℝ × Space d)} {n : ℕ}
    {a : ℝ × Space d → ℝ} {b : Fin d → ℝ × Space d → ℝ}
    (ha : ContDiffOn ℝ n a S) (hb : ∀ i, ContDiffOn ℝ n (b i) S) :
    ContDiffOn ℝ n (fun p => combine (a p) (fun i => b i p)) S := by
  unfold combine
  exact (ha.smul contDiffOn_const).add
    (ContDiffOn.sum fun i _ => (hb i).smul contDiffOn_const)

/-- The time and space components give the relative Fréchet derivative,
including when the time parameter lies at an endpoint. -/
theorem Family.differential (h : Family Ω T J F) (p : ℝ × Space d) (hp : p ∈ J ×ˢ Ω) :
    HasFDerivWithinAt F (combine (time J F p) (fun i => coord i F p)) (J ×ˢ Ω) p := by
  obtain ⟨t,x⟩ := p
  have hs := (h.smooth.differentiableOn (by simp) _ hp).hasFDerivWithinAt
  let L := fderivWithin ℝ F (J ×ˢ Ω) (t,x)
  have ht : time J F (t,x) = L (1,0) :=
    (BoundaryJet.time_slice h.smooth hp.1 hp.2).derivWithin (h.unique t hp.1)
  have hx : (fun i => coord i F (t,x)) = fun i => L (0,dir i) := by
    funext i
    have h' := hs.comp_hasFDerivAt x (hasFDerivAt_prodMk_right t x)
      (show ∀ᶠ y in 𝓝 x, (t,y) ∈ J ×ˢ Ω from
        mem_of_superset (h.isOpen.mem_nhds hp.2) fun _ hy => ⟨hp.1,hy⟩)
    change fderiv ℝ (F ∘ fun y => (t,y)) x (dir i) = _
    rw [h'.fderiv]
    rfl
  rw [ht,hx,combine_eq]
  exact hs

end Kirchhoff.Weights.Domains.Cone
