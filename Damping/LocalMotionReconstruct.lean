module

public import Damping.LocalMotionLinear
public import Damping.LocalStability

@[expose] public section

/-!
# Spectral representatives from the two graph-space equations

The linear flow is chosen first for every spectral parameter. Integer
spectral cutoffs identify the resulting representatives with the
prescribed graph-space curves separately at each time. Pointwise ODE
uniqueness handles compatibility as the time interval varies.
-/

noncomputable section
open Set MeasureTheory Filter
open scoped Topology

namespace Damping.Local.Motion

variable {E Y : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace Y] {ν : Measure Y} {ω g : Y → ℝ} {c : ℝ → ℝ}
  {a b : ℝ} {J : Set ℝ} {u₀ v₀ : Y → E} {u v w z : ℝ → Y → E}

/-- Every graph-space motion with a continuous coefficient agrees at each
time, as an equivalence class, with the prescribed modal evolution. -/
theorem agree_modal (h : Motion ν ω g c (Icc a b) u v)
    (hab : a ≤ b) (hc : ContinuousOn c (Icc a b))
    (hω : ∀ y, 0 ≤ ω y) (hmω : Measurable ω) (hg : ∀ y, 0 ≤ g y) (hmg : Measurable g)
    (h₀ : InDomain ν ω u₀ v₀) (hu : u a =ᵐ[ν] u₀) (hv : v a =ᵐ[ν] v₀)
    (hm : ∀ t ∈ Icc a b, AEStronglyMeasurable (w t) ν ∧ AEStronglyMeasurable (z t) ν)
    (hw : ∀ y, IsModal (Icc a b) a (ω y) (g y) c (u₀ y) (v₀ y)
      (fun t => w t y) (fun t => z t y)) :
    ∀ t ∈ Icc a b, u t =ᵐ[ν] w t ∧ v t =ᵐ[ν] z t := by
  let S := fun n : ℕ => {y | ω y ≤ n ∧ g y ≤ n}
  have hmS (n : ℕ) : MeasurableSet (S n) :=
    (measurableSet_le hmω measurable_const).inter (measurableSet_le hmg measurable_const)
  have hu₀ : u a =ᵐ[ν] w a := hu.trans (Eventually.of_forall fun y => (hw y).initialU.symm)
  have hv₀ : v a =ᵐ[ν] z a := hv.trans (Eventually.of_forall fun y => (hw y).initialV.symm)
  intro t ht
  have hcut (n : ℕ) : ∀ᵐ y ∂ν, y ∈ S n → u t y = w t y ∧ v t y = z t y := by
    let μ := ν.restrict (S n)
    have hμ : μ ≤ ν := Measure.restrict_le_self
    have hs : ∀ᵐ y ∂μ, ω y ∈ Icc 0 (n : ℝ) ∧ g y ∈ Icc 0 (n : ℝ) := by
      filter_upwards [ae_restrict_mem (μ := ν) (hmS n)] with y hy
      exact ⟨⟨hω y, hy.1⟩, ⟨hg y, hy.2⟩⟩
    have hd : InDomain μ ω u₀ v₀ := ⟨h₀.measU.restrict, h₀.measV.restrict,
      h₀.disp.mono_measure hμ, h₀.weighted.mono_measure hμ⟩
    have hlin := of_modal hd hω hmω hmg hs hc
      (fun s hs => ⟨(hm s hs).1.restrict, (hm s hs).2.restrict⟩) hw
    have he := (h.restrict hμ (Subset.refl _)).unique hlin hab (Nat.cast_nonneg _) hs hc
      hu₀.restrict hv₀.restrict t ht
    exact (ae_restrict_iff' (hmS n)).mp (he.1.and he.2)
  have heq : ∀ᵐ y ∂ν, u t y = w t y ∧ v t y = z t y := by
    filter_upwards [ae_all_iff.mpr hcut] with y hy
    obtain ⟨n, hn⟩ := exists_nat_ge (max (ω y) (g y))
    exact hy n (max_le_iff.mp hn)
  exact ⟨heq.mono fun _ hy => hy.1, heq.mono fun _ hy => hy.2⟩

private theorem compact_near (hJ : J ⊆ Ici a) {t : ℝ} (ht : t ∈ J) :
    ∃ b ∈ J, t ∈ Icc a b ∧ Icc a b ∈ 𝓝[J] t := by
  by_cases h : ∃ b ∈ J, t < b
  · obtain ⟨b, hb, htb⟩ := h
    exact ⟨b, hb, ⟨hJ ht, htb.le⟩, mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
      ⟨Iio b, Iio_mem_nhds htb, fun _ hs => ⟨hJ hs.2, le_of_lt hs.1⟩⟩⟩
  · exact ⟨t, ht, ⟨hJ ht, le_rfl⟩, mem_of_superset self_mem_nhdsWithin fun s hs =>
      ⟨hJ hs, le_of_not_gt fun hts => h ⟨s, hs, hts⟩⟩⟩

/-- A graph-space motion on any interval with first point `a` has
representatives satisfying the modal equations for every spectral parameter. -/
theorem reconstruct [CompleteSpace E] (h : Motion ν ω g c J u v)
    (hJ : J.OrdConnected) (ha : a ∈ J) (hJ' : J ⊆ Ici a) (hc : ContinuousOn c J)
    (hω : ∀ y, 0 ≤ ω y) (hmω : Measurable ω) (hg : ∀ y, 0 ≤ g y) (hmg : Measurable g)
    (h₀ : InDomain ν ω u₀ v₀) (hu : u a =ᵐ[ν] u₀) (hv : v a =ᵐ[ν] v₀) :
    ∃ w z : ℝ → Y → E, (∀ t ∈ J, u t =ᵐ[ν] w t ∧ v t =ᵐ[ν] z t) ∧
      ∀ y, IsModal J a (ω y) (g y) c (u₀ y) (v₀ y)
        (fun t => w t y) (fun t => z t y) := by
  classical
  have lin (b : J) := spectral_linear_flow (show a ≤ b.1 from hJ' b.2)
    (hc.mono (hJ.out ha b.2)) hmω hmg h₀.measU h₀.measV
  choose W Z hm hw using lin
  let w := fun t => if ht : t ∈ J then W ⟨t, ht⟩ t else 0
  let z := fun t => if ht : t ∈ J then Z ⟨t, ht⟩ t else 0
  have heq (b : J) (t : ℝ) (ht : t ∈ Icc a b.1) (y : Y) :
      w t y = W b t y ∧ z t y = Z b t y := by
    have htJ := hJ.out ha b.2 ht
    rw [show w t = W ⟨t, htJ⟩ t from dite_eq_left htJ,
        show z t = Z ⟨t, htJ⟩ t from dite_eq_left htJ]
    exact (hw ⟨t, htJ⟩ y).unique ((hw b y).truncate ht.2)
      (hc.mono (hJ.out ha htJ)) t ⟨ht.1, le_rfl⟩
  refine ⟨w, z, ?_, ?_⟩
  · intro t ht
    rw [show w t = W ⟨t, ht⟩ t from dite_eq_left ht, show z t = Z ⟨t, ht⟩ t from dite_eq_left ht]
    have hs := hJ.out ha ht
    exact (h.restrict le_rfl hs).agree_modal (hJ' ht) (hc.mono hs) hω hmω hg hmg h₀ hu hv
      (hm ⟨t, ht⟩) (hw ⟨t, ht⟩) t ⟨hJ' ht, le_rfl⟩
  · intro y
    have he := heq ⟨a, ha⟩ a ⟨le_rfl, le_rfl⟩ y
    refine ⟨he.1.trans (hw ⟨a, ha⟩ y).initialU, he.2.trans (hw ⟨a, ha⟩ y).initialV, ?_, ?_⟩
    · intro t ht
      obtain ⟨b, hb, htb, hn⟩ := compact_near hJ' ht
      rw [(heq ⟨b, hb⟩ t htb y).2]
      exact (((hw ⟨b, hb⟩ y).du t htb).congr_of_mem
        (fun s hs => (heq ⟨b, hb⟩ s hs y).1) htb).mono_of_mem_nhdsWithin hn
    · intro t ht
      obtain ⟨b, hb, htb, hn⟩ := compact_near hJ' ht
      rw [(heq ⟨b, hb⟩ t htb y).1, (heq ⟨b, hb⟩ t htb y).2]
      exact (((hw ⟨b, hb⟩ y).dv t htb).congr_of_mem
        (fun s hs => (heq ⟨b, hb⟩ s hs y).2) htb).mono_of_mem_nhdsWithin hn

end Damping.Local.Motion
