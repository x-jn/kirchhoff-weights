module

public import Weights.FactorsSpectrum
public import Weights.WaitSchedule

@[expose] public section

/-!
# A wait shift valid throughout the spectral intervals

The shift depends on the upper factor bound. The required lower
cutoff on the physical scale can depend on the selected array and
on the displacement. Monotonicity is used on each whole interval.
-/

noncomputable section
namespace Kirchhoff.Weights.Coupled

open Cascade Cascade.Factors Cascade.PassiveRoute Filter Set Topology

variable {a f g lo hi : ℝ} {φ : ℝ → ℝ} {σ : Type*} {F : Family σ}

theorem schedule (hw : IsWeight φ) (hf : FiniteWeight φ) (ha : 1 < a) (f g lo hi : ℝ) :
    ∃ k : ℕ, 1 ≤ k ∧
      Tendsto (fun R => StageWeight.budget a R (wait φ a k R)) atTop (𝓝 0) ∧
      Tendsto (fun R => StageWeight.total a R (wait φ a k R)) atTop (𝓝 0) ∧
      ∀ (p : ℕ) [NeZero p] (K : ℕ) (z : Param p), Chosen F a f g lo hi K z →
      ∀ D : ℝ, 0 ≤ D → ∀ᶠ R in atTop,
        StageWeight.Waits a R (wait φ a k R) ∧
        Tendsto (fun j => Real.sqrt (tail (augmented φ) (scale R a (j+1)))) atTop (𝓝 0) ∧
        ∀ (j : ℕ) (d : Letter), ∀ x ∈ window a f g (factors z) R D (j+1,d),
          1 ≤ x ∧ x ≤ scale R a (j+k) ∧
          φ x ≤ Real.sqrt (tail (augmented φ) (scale R a (j+1))) * wait φ a k R j := by
  obtain ⟨k,hk,hb,ht,h⟩ := schedule_for_clusters hw hf ha (2 * (g * hi))
  refine ⟨k,hk,hb,ht,?_⟩
  intro p hp K z H D hD
  filter_upwards [h,H.windows hD] with R hR hI
  refine ⟨hR.1,hR.2.1,?_⟩
  intro j d x hx
  obtain ⟨h₁,_,h₂,_⟩ := hI.2 (j+1,d) x hx
  exact ⟨h₁,hR.2.2 j x h₁ h₂⟩

/-- The original physical frequency interval, before any recentering. -/
def cluster (a R : ℝ) (w : Label → ℝ) (i : Label) : Set ℝ :=
  let d := Real.exp (-(scale R a i.1)^2)
  Icc (w i - d) (w i + d)

theorem cluster_near (a R : ℝ) (w : Label → ℝ) (i : Label) :
    cluster a R w i ∈ 𝓝 (w i) := by
  have hd := Real.exp_pos (-(scale R a i.1)^2)
  exact Icc_mem_nhds (sub_lt_self _ hd) (lt_add_of_pos_right _ hd)

variable {p K : ℕ} [NeZero p] {z : Param p} {S : Set ℝ}

/-- The frequencies, disjoint clusters and common schedule are selected
at one scale, with bounds for all points of every cluster. -/
theorem Chosen.spectral_schedule (H : Chosen F a f g lo hi K z)
    (hw : IsWeight φ) (hf : FiniteWeight φ) (hS : RelativelyDense S) :
    ∃ k : ℕ, 1 ≤ k ∧
      Tendsto (fun R => StageWeight.budget a R (wait φ a k R)) atTop (𝓝 0) ∧
      Tendsto (fun R => StageWeight.total a R (wait φ a k R)) atTop (𝓝 0) ∧
      ∃ C : ℝ, 0 < C ∧ ∀ᶠ R in atTop,
        StageWeight.Waits a R (wait φ a k R) ∧
        Tendsto (fun j => Real.sqrt (tail (augmented φ) (scale R a (j+1)))) atTop (𝓝 0) ∧
        ∃ w : Label → ℝ, Function.Injective w ∧
          (∀ i, w i ∈ S ∧ |w i - R * Ω a f g (factors z) i| ≤ C) ∧
          (∀ i, cluster a R w i ∈ 𝓝 (w i)) ∧
          Pairwise (fun i j => Disjoint (cluster a R w i) (cluster a R w j)) ∧
          (∀ i, cluster a R w i ⊆ Ici 1 ∩ window a f g (factors z) R (C+1) i) ∧
          ∀ (j : ℕ) (d : Letter), ∀ x ∈ cluster a R w (j+1,d),
            x ≤ scale R a (j+k) ∧
            φ x ≤ Real.sqrt (tail (augmented φ) (scale R a (j+1))) * wait φ a k R j := by
  obtain ⟨k,hk,hb,ht,h⟩ := schedule (F := F) hw hf H.grows f g lo hi
  obtain ⟨C,hC,hs⟩ := H.spectral hS
  refine ⟨k,hk,hb,ht,C,hC,?_⟩
  filter_upwards [hs,h p K z H (C+1) (by positivity)] with R hm hR
  obtain ⟨w,hinj,hw',hi,hB⟩ := hm
  obtain ⟨hd,hd'⟩ := hB (fun i => Real.exp (-(scale R a i.1)^2))
    (fun i => Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _)))
  refine ⟨hR.1,hR.2.1,w,hinj,hw',cluster_near a R w,hd,?_,?_⟩
  · exact fun i => subset_inter ((hd' i).trans (hi i)) (hd' i)
  · exact fun j d x hx => (hR.2.2 j d x (hd' (j+1,d) hx)).2

end Kirchhoff.Weights.Coupled
