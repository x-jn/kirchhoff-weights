module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Topology.UniformSpace.UniformApproximation

@[expose] public section

/-!
# Passing differential equations at a moving truncation

We use the product of the approximation filter with the time filter
within the limiting interval. On this filter a local uniform limit of
continuous curves converges to its value at the given time. A mean value
estimate on shrinking intervals then passes an equation to the limit.
In particular the derivative at the initial time is one-sided.
-/

noncomputable section
open Set Filter
open scoped Topology

namespace Damping.SpectralTail

variable {α E : Type*} {l : Filter α} {T t : ℝ}
  {f g : α → ℝ → E} {u : ℝ → E} {v : E}

theorem joint_limit [MetricSpace E]
    (hu : ContinuousWithinAt u (Ico 0 T) t)
    (hf : ∀ a ∈ Ico 0 T, TendstoUniformlyOn f u l (Icc 0 a)) (ht : t ∈ Ico 0 T) :
    Tendsto (fun m : α × ℝ => f m.1 m.2) (l ×ˢ 𝓝[Ico 0 T] t) (𝓝 (u t)) := by
  obtain ⟨a,hta,ha⟩ := exists_between ht.2
  have hA : Icc 0 a ∈ 𝓝[Ico 0 T] t :=
    inter_mem (mem_of_superset self_mem_nhdsWithin Ico_subset_Ici_self)
      (mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds hta))
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have h := Metric.tendstoUniformlyOn_iff.mp
    (hf a ⟨ht.1.trans hta.le,ha⟩) (ε/2) (half_pos hε)
  have h' := Metric.tendsto_nhds.mp hu.tendsto (ε/2) (half_pos hε)
  filter_upwards [tendsto_fst.eventually h,
    tendsto_snd.eventually h', tendsto_snd.eventually hA] with m hm hm' hma
  exact (dist_triangle _ (u m.2) _).trans_lt
    ((add_lt_add (by simpa only [dist_comm] using hm _ hma) hm').trans_eq (add_halves ε))

variable [NormedAddCommGroup E] [NormedSpace ℝ E] [l.NeBot]

/-- No continuity hypothesis on the approximating derivatives is needed.
The joint limit gives a common neighbourhood on which their deviations
from the desired derivative are small. -/
theorem deriv_of_joint_limit
    (ht : t ∈ Ico 0 T)
    (hf : ∀ s ∈ Ico 0 T, Tendsto (fun n => f n s) l (𝓝 (u s)))
    (hd : ∀ᶠ m : α × ℝ in l ×ˢ 𝓝[Ico 0 T] t,
      HasDerivWithinAt (f m.1) (g m.1 m.2) (Ico 0 T) m.2)
    (hg : Tendsto (fun m : α × ℝ => g m.1 m.2) (l ×ˢ 𝓝[Ico 0 T] t) (𝓝 v)) :
    HasDerivWithinAt u v (Ico 0 T) t := by
  rw [hasDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  have hb := Metric.tendsto_nhds.mp hg ε hε
  obtain ⟨N,hN,W,hW,hW'⟩ := Filter.mem_prod_iff.mp (hd.and hb)
  obtain ⟨δ,hδ,hδ'⟩ := Metric.mem_nhdsWithin_iff.mp hW
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (Metric.ball_mem_nhds t hδ)] with s hs hst
  change ‖u s - u t - (s - t) • v‖ ≤ ε * ‖s - t‖
  let I := Metric.ball t δ ∩ Ico 0 T
  have hI := (convex_ball t δ).inter (convex_Ico (0 : ℝ) T)
  have hI₀ : t ∈ I := ⟨Metric.mem_ball_self hδ,ht⟩
  have hI₁ : s ∈ I := ⟨hst,hs⟩
  refine le_of_tendsto (((hf s hs).sub (hf t ht)).sub_const ((s - t) • v)).norm ?_
  filter_upwards [hN] with n hn
  let F := fun r => f n r - (r - t) • v
  have hder (r : ℝ) (hr : r ∈ I) :
      HasDerivWithinAt F (g n r - v) I r := by
    apply (((hW' (a := (n,r)) ⟨hn,hδ' hr⟩).1).mono inter_subset_right).sub
    simpa using ((hasDerivWithinAt_id r I).sub_const t).smul_const v
  have hbound (r : ℝ) (hr : r ∈ I) : ‖g n r - v‖ ≤ ε := by
    rw [← dist_eq_norm]
    exact (hW' (a := (n,r)) ⟨hn,hδ' hr⟩).2.le
  have hmv := hI.norm_image_sub_le_of_norm_hasDerivWithin_le hder hbound hI₀ hI₁
  simp only [F, sub_self, zero_smul, sub_zero] at hmv
  rw [sub_right_comm] at hmv
  exact hmv


variable {τ : ℕ → ℝ} {τN : α → ℕ → ℝ}

/-- Each given approximant need only solve the equation up to its own
crossing time, eventually for each fixed node. -/
theorem deriv_of_prefix
    (ht : t ∈ Ico 0 T)
    (hf : ∀ s ∈ Ico 0 T, Tendsto (fun n => f n s) l (𝓝 (u s)))
    (hlim : Tendsto τ atTop (𝓝 T)) (hN : ∀ j, Tendsto (fun n => τN n j) l (𝓝 (τ j)))
    (hd : ∀ j, ∀ᶠ n in l, ∀ r ∈ Icc 0 (τN n j),
      HasDerivWithinAt (f n) (g n r) (Icc 0 (τN n j)) r)
    (hg : Tendsto (fun m : α × ℝ => g m.1 m.2) (l ×ˢ 𝓝[Ico 0 T] t) (𝓝 v)) :
    HasDerivWithinAt u v (Ico 0 T) t := by
  refine deriv_of_joint_limit ht hf ?_ hg
  obtain ⟨j,hj⟩ := (hlim.eventually (lt_mem_nhds ht.2)).exists
  obtain ⟨a,ha,ha'⟩ := exists_between hj
  have hw : ∀ᶠ r in 𝓝[Ico 0 T] t, r ∈ Ico 0 a :=
    inter_mem (mem_of_superset self_mem_nhdsWithin Ico_subset_Ici_self)
      (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds ha))
  filter_upwards [tendsto_fst.eventually (hd j), tendsto_fst.eventually
    ((hN j).eventually (lt_mem_nhds ha')),tendsto_snd.eventually hw] with m hm hm' hr
  have hlt := hr.2.trans hm'
  apply (hm m.2 ⟨hr.1,hlt.le⟩).mono_of_mem_nhdsWithin
  exact inter_mem (mem_of_superset self_mem_nhdsWithin Ico_subset_Ici_self)
    (mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds hlt))

end Damping.SpectralTail
