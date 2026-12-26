module

public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# Isometric extension along a dense linear map

The source need not be separated in the induced seminorm. This allows
continuous functions to represent L² classes even when the scalar
spectral measure has a proper closed support.
-/

@[expose] public section

noncomputable section

namespace Kirchhoff.Weights

open Filter Topology

variable {C E F : Type*} [AddCommGroup C] [Module ℝ C]
variable [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [NormedAddCommGroup F] [NormedSpace ℝ F]

namespace DenseIsometry

variable (j : C →ₗ[ℝ] E) (u : C →ₗ[ℝ] F)

def graph : Submodule ℝ (E × F) := (LinearMap.range (j.prod u)).topologicalClosure

variable {j u}

theorem norm_eq (he : ∀ z, ‖u z‖ = ‖j z‖) {p : E × F}
    (hp : p ∈ graph j u) : ‖p.2‖ = ‖p.1‖ := by
  apply (closure_minimal (s := (LinearMap.range (j.prod u) : Set (E × F)))
    (t := {w | ‖w.2‖ = ‖w.1‖}) _ (isClosed_eq continuous_snd.norm continuous_fst.norm)) hp
  rintro _ ⟨z, rfl⟩
  exact he z

theorem unique (he : ∀ z, ‖u z‖ = ‖j z‖) {x : E} {y z : F}
    (hy : (x, y) ∈ graph j u) (hz : (x, z) ∈ graph j u) : y = z := by
  have h : ‖y - z‖ = ‖x - x‖ := norm_eq he ((graph j u).sub_mem hy hz)
  rwa [sub_self, norm_zero, norm_eq_zero, sub_eq_zero] at h

variable [CompleteSpace F]

theorem exists_image (hd : DenseRange j) (he : ∀ z, ‖u z‖ = ‖j z‖) (x : E) :
    ∃ y, (x, y) ∈ graph j u := by
  obtain ⟨a, ha, ht⟩ := mem_closure_iff_seq_limit.mp (hd x)
  change ∀ n, ∃ z, j z = a n at ha
  choose z hz using ha
  have hj : Tendsto (fun n => j (z n)) atTop (𝓝 x) := by
    simp only [hz]
    exact ht
  have hc : CauchySeq (fun n => u (z n)) := by
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hj.cauchySeq ε hε
    refine ⟨N, fun m hm n hn => ?_⟩
    have h := hN m hm n hn
    simp only [dist_eq_norm, ← map_sub, he] at h ⊢
    exact h
  obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨y, ?_⟩
  apply mem_closure_of_tendsto (hj.prodMk_nhds hy)
  exact .of_forall fun n => ⟨z n, rfl⟩

def image (hd : DenseRange j) (he : ∀ z, ‖u z‖ = ‖j z‖) (x : E) : F :=
  Classical.choose (exists_image hd he x)

theorem image_mem (hd : DenseRange j) (he : ∀ z, ‖u z‖ = ‖j z‖) (x : E) :
    (x, image hd he x) ∈ graph j u :=
  Classical.choose_spec (exists_image hd he x)

/-- The isometry extending the second map along the first. -/
def extend (hd : DenseRange j) (he : ∀ z, ‖u z‖ = ‖j z‖) : E →ₗᵢ[ℝ] F where
  toFun := image hd he
  map_add' x y := unique he (image_mem hd he _)
    ((graph j u).add_mem (image_mem hd he x) (image_mem hd he y))
  map_smul' a x := unique he (image_mem hd he _) ((graph j u).smul_mem a (image_mem hd he x))
  norm_map' x := norm_eq he (image_mem hd he x)

theorem extend_apply (hd : DenseRange j) (he : ∀ z, ‖u z‖ = ‖j z‖) (z : C) :
    extend hd he (j z) = u z := by
  apply unique he (image_mem hd he _)
  exact (LinearMap.range (j.prod u)).le_topologicalClosure ⟨z, rfl⟩

end DenseIsometry

end Kirchhoff.Weights
