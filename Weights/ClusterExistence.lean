module

public import Weights.ClusterBalance

@[expose] public section

/-!
# Existence for the nonlinear cluster equation on every forward window

The energy controls the scalar coefficient. Grönwall then controls the
sup norms of all the packets, even away from the support of the
spectral measures. This gives one local existence interval for all
endpoint data encountered up to the requested final time.
-/

noncomputable section

namespace Kirchhoff.Weights.Cluster

open MeasureTheory Set Metric Real Filter
open scoped NNReal

variable {ι : Type*} [Fintype ι] {Ω : ι → Type*}
  [∀ j, TopologicalSpace (Ω j)] [∀ j, CompactSpace (Ω j)]
  [∀ j, MeasurableSpace (Ω j)] [∀ j, OpensMeasurableSpace (Ω j)]
  {ν : ∀ j, Measure (Ω j)} [∀ j, IsProbabilityMeasure (ν j)]
  {β a b m t T E R : ℝ} {p : Curves Ω} {Z Y : ℝ → Curves Ω} {J : Set ℝ}

theorem OnArc.rightDeriv (h : OnArc ν β p Z (Icc a b)) (ht : t ∈ Ico a b) :
    HasDerivWithinAt Z (field ν β p (Z t)) (Ici t) t := by
  apply (h t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin
  exact mem_of_superset (Icc_mem_nhdsGE ht.2) (Icc_subset_Icc_left ht.1)

theorem OnArc.congr (h : OnArc ν β p Z J) (he : EqOn Y Z J) :
    OnArc ν β p Y J := by
  intro u hu
  rw [he hu]
  exact (h u hu).congr (fun _ hv => he hv) (he hu)

theorem OnArc.glue (h : OnArc ν β p Z (Icc a m)) (g : OnArc ν β p Y (Icc m b))
    (ha : a ≤ m) (hb : m ≤ b) (he : Z m = Y m) :
    ∃ W, W a = Z a ∧ OnArc ν β p W (Icc a b) := by
  let W := fun u => if u ≤ m then Z u else Y u
  have hl : EqOn W Z (Icc a m) := fun _ hu => ite_eq_left hu.2
  have hr : EqOn W Y (Icc m b) := by
    intro u hu
    rcases hu.1.eq_or_lt with e|l
    · subst u
      exact (ite_eq_left le_rfl).trans he
    exact ite_eq_right l.not_ge
  have l := h.congr hl
  have r := g.congr hr
  refine ⟨W, hl ⟨le_rfl,ha⟩, ?_⟩
  intro u hu
  rcases lt_trichotomy u m with gu|gu|gu
  · refine (l u ⟨hu.1,gu.le⟩).mono_of_mem_nhdsWithin ?_
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds gu)]
      with v hv hv' using ⟨hv.1,le_of_lt hv'⟩
  · subst u
    rw [← Icc_union_Icc_eq_Icc ha hb]
    exact (l m ⟨ha,le_rfl⟩).union (r m ⟨le_rfl,hb⟩)
  refine (r u ⟨gu.le,hu.2⟩).mono_of_mem_nhdsWithin ?_
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds gu)]
    with v hv hv' using ⟨le_of_lt hv',hv.2⟩

/-- A scalar bound on the operator at a given energy level. -/
def speed (β : ℝ) (p : Curves Ω) (E : ℝ) := ‖p‖ * (2 * (1 + (β + (1 + 2*E))))

omit [∀ j, OpensMeasurableSpace (Ω j)] [∀ j, MeasurableSpace (Ω j)] in
theorem speed_nonneg (hβ : 0 ≤ β) (p : Curves Ω) (hE : 0 ≤ E) :
    0 ≤ speed β p E := by unfold speed; positivity

theorem OnArc.growth (h : OnArc ν β p Z (Icc a b))
    (hβ : 0 ≤ β) (hp : dissipative ν p)
    (hE : energy ν β 0 (Z a) ≤ E) (ht : t ∈ Icc a b) :
    ‖Z t‖ ≤ ‖Z a‖ * exp (speed β p E * (t-a)) := by
  rw [← gronwallBound_ε0]
  refine norm_le_gronwallBound_of_norm_deriv_right_le
    (f' := fun u => field ν β p (Z u))
    h.continuousOn (fun _ hu => h.rightDeriv hu) le_rfl ?_ _ ht
  intro u hu
  rw [add_zero]
  have hc := coefficient_of_energy ν hβ ((h.energy_le hp (Ico_subset_Icc_self hu)).trans hE)
  exact (frozen_bound p _ (Z u)).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (add_le_add le_rfl hc)
      zero_le_two) (norm_nonneg p)) (norm_nonneg _))

theorem OnArc.norm_le (h : OnArc ν β p Z (Icc 0 b))
    (hβ : 0 ≤ β) (hp : dissipative ν p)
    (hE : energy ν β 0 (Z 0) ≤ E) (hR : ‖Z 0‖ ≤ R) (hb : b ≤ T) (ht : t ∈ Icc 0 b) :
    ‖Z t‖ ≤ R * exp (speed β p E * T) := by
  have hc := speed_nonneg hβ p ((energy_nonneg ν hβ _).trans hE)
  refine (h.growth hβ hp hE ht).trans ?_
  rw [sub_zero]
  exact mul_le_mul hR (exp_le_exp.mpr (mul_le_mul_of_nonneg_left (ht.2.trans hb) hc))
    (exp_pos _).le ((norm_nonneg _).trans hR)

private theorem short_arc (ν : ∀ j, Measure (Ω j)) [∀ j, IsProbabilityMeasure (ν j)]
    (β : ℝ) (p : Curves Ω) (hab : a ≤ b) {z : Curves Ω} (hz : ‖z‖ ≤ R)
    (hs : sensitivity β p (R+1)*(R+1)*(b-a) ≤ 1) :
    ∃ Z, Z a = z ∧ OnArc ν β p Z (Icc a b) := by
  have hR := (norm_nonneg z).trans hz
  have hk := sensitivity_nonneg β p (show 0 ≤ R+1 by positivity)
  let K : ℝ≥0 := ⟨sensitivity β p (R+1), hk⟩
  let L : ℝ≥0 := ⟨sensitivity β p (R+1)*(R+1), by positivity⟩
  let t₀ : Icc a b := ⟨a, le_rfl, hab⟩
  have hb (x : Curves Ω) (hx : x ∈ closedBall z (1 : ℝ)) : ‖x‖ ≤ R+1 := by
    rw [mem_closedBall, dist_eq_norm] at hx
    linarith [norm_le_norm_sub_add x z]
  have hpl : IsPicardLindelof (fun _ => field ν β p) t₀ z 1 0 L K := by
    constructor
    · intro u _
      refine lipschitzOnWith_iff_norm_sub_le.mpr ?_
      intro x hx y hy
      exact field_sub ν β p (hb x hx) (hb y hy)
    · exact fun _ _ => continuousOn_const
    · intro u _ x hx
      exact (field_bound ν β p (hb x hx)).trans (mul_le_mul_of_nonneg_left (hb x hx) hk)
    · change sensitivity β p (R+1)*(R+1)*max (b-a) (a-a) ≤ 1 - (0:ℝ)
      rw [sub_self, max_eq_left (sub_nonneg.mpr hab), sub_zero]
      exact hs
  exact hpl.exists_eq_forall_mem_Icc_hasDerivWithinAt₀

/-- Existence for arbitrary finite time, without positivity assumptions
away from the supports and without a lower bound on the stiffness. -/
theorem exists_arc (hβ : 0 ≤ β) (hp : dissipative ν p) (z : Curves Ω) (hT : 0 ≤ T) :
    ∃ Z, Z 0 = z ∧ OnArc ν β p Z (Icc 0 T) := by
  let R := ‖z‖ * exp (speed β p (energy ν β 0 z) * T)
  have hR : 0 ≤ R := by unfold R; positivity
  let L := sensitivity β p (R+1) * (R+1)
  have hL : 0 ≤ L :=
    mul_nonneg (sensitivity_nonneg β p (by positivity)) (by positivity)
  let δ := 1 / (L+1)
  have hδ : 0 < δ := by unfold δ; positivity
  have hsize : L*δ ≤ 1 := by
    rw [show L*δ = L / (L+1) by unfold δ; ring]
    exact (div_le_one (by positivity)).mpr (by linarith)
  have hz : ‖z‖ ≤ R := by
    refine le_mul_of_one_le_right (norm_nonneg z) (Real.one_le_exp ?_)
    exact mul_nonneg (speed_nonneg hβ p (energy_nonneg ν hβ z)) hT
  have hstep (n : ℕ) : ∀ u : ℝ, 0 ≤ u → u ≤ T → u ≤ n*δ →
      ∃ Z, Z 0 = z ∧ OnArc ν β p Z (Icc 0 u) := by
    induction n with
    | zero =>
      intro u hu _ h
      simp only [Nat.cast_zero,zero_mul] at h
      exact short_arc ν β p hu hz
        ((mul_le_mul_of_nonneg_left (show u-0 ≤ δ by linarith) hL).trans hsize)
    | succ n ih =>
      intro u hu ht hn
      by_cases hh : u ≤ n*δ
      · exact ih u hu ht hh
      have hmi : n*δ ≤ u := (lt_of_not_ge hh).le
      have hm : 0 ≤ (n:ℝ)*δ := by positivity
      obtain ⟨Z,hZ,h⟩ := ih (n*δ) hm (hmi.trans ht) le_rfl
      have hZR : ‖Z (n*δ)‖ ≤ R := by
        refine h.norm_le hβ hp ?_ ?_ (hmi.trans ht) (right_mem_Icc.mpr hm)
        · rw [hZ]
        rw [hZ]
      have hlen : u - n*δ ≤ δ := by
        rw [Nat.cast_succ,add_mul,one_mul] at hn
        linarith
      obtain ⟨Y,hY,g⟩ := short_arc ν β p hmi hZR
        ((mul_le_mul_of_nonneg_left hlen hL).trans hsize)
      obtain ⟨W,hW,k⟩ := h.glue g hm hmi hY.symm
      exact ⟨W,hW.trans hZ,k⟩
  obtain ⟨n,hn⟩ := exists_nat_gt (T / δ)
  exact hstep n T hT le_rfl ((div_lt_iff₀ hδ).mp hn).le

theorem OnArc.difference (h : OnArc ν β p Z (Icc a b)) (g : OnArc ν β p Y (Icc a b))
    (hZ : ∀ u ∈ Icc a b, ‖Z u‖ ≤ R) (hY : ∀ u ∈ Icc a b, ‖Y u‖ ≤ R)
    (ht : t ∈ Icc a b) :
    ‖Z t - Y t‖ ≤ ‖Z a - Y a‖ * exp (sensitivity β p R * (t-a)) := by
  rw [← gronwallBound_ε0]
  refine norm_le_gronwallBound_of_norm_deriv_right_le
    (f := fun u => Z u - Y u) (f' := fun u => field ν β p (Z u) - field ν β p (Y u))
    (h.continuousOn.sub g.continuousOn)
    (fun _ hu => (h.rightDeriv hu).sub (g.rightDeriv hu)) le_rfl ?_ _ ht
  intro u hu
  rw [add_zero]
  exact field_sub ν β p (hZ u (Ico_subset_Icc_self hu)) (hY u (Ico_subset_Icc_self hu))

theorem OnArc.unique (h : OnArc ν β p Z (Icc a b)) (g : OnArc ν β p Y (Icc a b))
    (he : Z a = Y a) : EqOn Z Y (Icc a b) := by
  obtain ⟨R,hR⟩ := isCompact_Icc.exists_bound_of_continuousOn h.continuousOn
  obtain ⟨S,hS⟩ := isCompact_Icc.exists_bound_of_continuousOn g.continuousOn
  intro t ht
  have hd := h.difference g (fun u hu => (hR u hu).trans (le_max_left R S))
    (fun u hu => (hS u hu).trans (le_max_right R S)) ht
  simpa [he,sub_eq_zero] using hd

end Kirchhoff.Weights.Cluster
