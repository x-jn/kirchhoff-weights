module

public import Damping.GlueCover

@[expose] public section

/-!
# The maximal lifespan alternative for spectral solutions

Either the solution is global, or its differentiated graph norm tends
to infinity as time increases to a strictly positive finite endpoint.
The proof uses a local time uniform over the differentiated data ball,
not a bound on the displacement in the kernel of the operator.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology

namespace Damping.Local

variable {E Y : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace Y] {ν : Measure Y} {ω g : Y → ℝ} {m : ℝ → ℝ}
  {u₀ v₀ : Y → E} {u v : ℝ → Y → E} {a T : ℝ}

/-- Times reached by a solution on a closed interval. -/
def closedTimes (ν : Measure Y) (ω g : Y → ℝ) (m : ℝ → ℝ) (u₀ v₀ : Y → E) : Set ℝ :=
  {b | ∃ u v, IsSolution ν ω g m (Icc 0 b) 0 u₀ v₀ u v}

theorem UniformLocal.restart (hl : UniformLocal ν ω g m E) (B : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (a : ℝ) (u v : ℝ → Y → E),
      IsSolution ν ω g m (Icc 0 a) 0 u₀ v₀ u v →
      (∫ y, density (ω y) (u a y) (v a y) ∂ν) ≤ B →
      a + δ ∈ closedTimes ν ω g m u₀ v₀ := by
  obtain ⟨δ, hδ, hinit⟩ := hl (max 1 B) (le_max_left _ _)
  refine ⟨δ, hδ, ?_⟩
  intro a u v hu hv
  obtain ⟨U, V, hU⟩ := hinit a (u a) (v a) (hu.domain a (right_mem_Icc.mpr hu.start.2))
    (hv.trans (le_max_right _ _))
  exact ⟨_, _, hu.paste hU⟩

theorem UniformLocal.positive_time (hl : UniformLocal ν ω g m E)
    (hD : InDomain ν ω u₀ v₀) : ∃ b ∈ closedTimes ν ω g m u₀ v₀, 0 < b := by
  let I := ∫ y, density (ω y) (u₀ y) (v₀ y) ∂ν
  obtain ⟨δ, hδ, hinit⟩ := hl (max 1 I) (le_max_left _ _)
  exact ⟨0 + δ, hinit 0 u₀ v₀ hD (le_max_right _ _), by simpa using hδ⟩

theorem UniformLocal.longer_time (hl : UniformLocal ν ω g m E)
    (ha : a ∈ closedTimes ν ω g m u₀ v₀) :
    ∃ b ∈ closedTimes ν ω g m u₀ v₀, a < b := by
  obtain ⟨u, v, hs⟩ := ha
  obtain ⟨δ, hδ, h⟩ := hl.restart (u₀ := u₀) (v₀ := v₀)
    (∫ y, density (ω y) (u a y) (v a y) ∂ν)
  exact ⟨a + δ, h a u v hs le_rfl, lt_add_of_pos_right _ hδ⟩

/-- A maximal finite interval forces a full left limit, not just an unbounded
sequence. Every visit to the same data ball permits the same positive restart. -/
theorem UniformLocal.tendsto_density (hl : UniformLocal ν ω g m E) (hT : 0 < T)
    (hs : IsSolution ν ω g m (Ico 0 T) 0 u₀ v₀ u v)
    (hmax : ∀ b ∈ closedTimes ν ω g m u₀ v₀, b < T) :
    Tendsto (fun t => ∫ y, density (ω y) (u t y) (v t y) ∂ν) (𝓝[<] T) atTop := by
  apply tendsto_atTop.mpr
  intro B
  obtain ⟨δ, hδ, h⟩ := hl.restart (u₀ := u₀) (v₀ := v₀) B
  filter_upwards [Ioo_mem_nhdsLT hT, Ioo_mem_nhdsLT (sub_lt_self T hδ)] with t ht ht'
  have ht0 : (0 : ℝ) ∈ Icc 0 t := ⟨le_rfl, ht.1.le⟩
  have hs' := hs.restrictTo (Icc_subset_Ico_right ht.2) ht0
  exact le_of_not_gt fun hB => (sub_lt_iff_lt_add.mp ht'.1).not_ge
    (hmax _ (h t u v hs' hB.le)).le

/-- The maximal solution alternative. In the finite case all closed
solutions stop strictly before the endpoint and the norm diverges there. -/
theorem maximal_alternative (hl : UniformLocal ν ω g m E)
    (hu : UniqueClosed ν ω g m u₀ v₀) (hD : InDomain ν ω u₀ v₀) :
    (∃ u v, IsSolution ν ω g m (Ici 0) 0 u₀ v₀ u v) ∨
    ∃ T : ℝ, 0 < T ∧ ∃ u v, IsSolution ν ω g m (Ico 0 T) 0 u₀ v₀ u v ∧
      Tendsto (fun t => ∫ y, density (ω y) (u t y) (v t y) ∂ν) (𝓝[<] T) atTop ∧
      (∀ b ∈ closedTimes ν ω g m u₀ v₀, b < T) := by
  let A := closedTimes ν ω g m u₀ v₀
  obtain ⟨a, ha, ha₀⟩ := hl.positive_time hD
  have hne : A.Nonempty := ⟨a, ha⟩
  have down (b : ℝ) (hb : 0 ≤ b) (hex : ∃ d ∈ A, b < d) : b ∈ A := by
    obtain ⟨d, ⟨u, v, hs⟩, hbd⟩ := hex
    exact ⟨u, v, hs.restrictTo (Icc_subset_Icc le_rfl hbd.le) (left_mem_Icc.mpr hb)⟩
  by_cases hfin : BddAbove A
  · right
    let T := sSup A
    have hT : 0 < T := ha₀.trans_le (le_csSup hfin ha)
    have hmax : ∀ b ∈ A, b < T := by
      intro b hb
      obtain ⟨d, hd, hbd⟩ := hl.longer_time hb
      exact hbd.trans_le (le_csSup hfin hd)
    obtain ⟨u, v, hs⟩ := hu.glue_Ico hT
      (fun b hb => down b hb.1 (exists_lt_of_lt_csSup hne hb.2))
    exact ⟨T, hT, u, v, hs, hl.tendsto_density hT hs hmax, hmax⟩
  · left
    exact hu.glue_Ici (fun b hb => down b hb (not_bddAbove_iff.mp hfin b))

/-- Any solution-wise bound on each half-open finite interval suffices.
The bound can depend on both the interval and the solution. -/
theorem global_of_bounded (hl : UniformLocal ν ω g m E)
    (hu : UniqueClosed ν ω g m u₀ v₀) (hD : InDomain ν ω u₀ v₀)
    (hbound : ∀ T : ℝ, 0 < T → ∀ u v, IsSolution ν ω g m (Ico 0 T) 0 u₀ v₀ u v →
      ∃ B : ℝ, ∀ t ∈ Ico 0 T, (∫ y, density (ω y) (u t y) (v t y) ∂ν) ≤ B) :
    ∃ u v, IsSolution ν ω g m (Ici 0) 0 u₀ v₀ u v := by
  rcases maximal_alternative hl hu hD with h | ⟨T, hT, u, v, hs, hdiv, _⟩
  · exact h
  obtain ⟨B, hB⟩ := hbound T hT u v hs
  have hpos : ∀ᶠ t in 𝓝[<] T, t ∈ Ioo 0 T := Ioo_mem_nhdsLT hT
  obtain ⟨t, ht, htB⟩ := (hpos.and (hdiv.eventually (eventually_gt_atTop B))).exists
  exact False.elim (htB.not_ge (hB t ⟨ht.1.le, ht.2⟩))

/-- It is enough to control terminal data of closed solutions with a
uniform bound for all terminal times below a fixed finite horizon. -/
theorem global_of_closed_bound (hl : UniformLocal ν ω g m E)
    (hu : UniqueClosed ν ω g m u₀ v₀) (hD : InDomain ν ω u₀ v₀)
    (hbound : ∀ T : ℝ, 0 < T → ∃ B : ℝ, ∀ t ∈ Ico 0 T, ∀ u v,
      IsSolution ν ω g m (Icc 0 t) 0 u₀ v₀ u v →
      (∫ y, density (ω y) (u t y) (v t y) ∂ν) ≤ B) :
    ∃ u v, IsSolution ν ω g m (Ici 0) 0 u₀ v₀ u v := by
  apply global_of_bounded hl hu hD
  intro T hT u v hs
  obtain ⟨B, hB⟩ := hbound T hT
  exact ⟨B, fun t ht => hB t ht u v
    (hs.restrictTo (Icc_subset_Ico_right ht.2) (left_mem_Icc.mpr ht.1))⟩

end Damping.Local
