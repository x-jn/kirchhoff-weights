module

public import Kirchhoff.Cascade.CutDecay
public import Kirchhoff.Cascade.ReturnResidual
public import Kirchhoff.Dynamics.ParameterBounds

@[expose] public section

/-!
# Uniform windows for compact families of marked cuts

Each of the three flight types has its own compact set of visits inside
its own positive-time domain. Continuity in the supremum norm controls all
visits simultaneously, including both ends of each infinite tail. After
a common restriction the same bounds also apply to short segments from
the reference coordinates to trial coordinates.
-/

noncomputable section

open Set Filter Metric BoundedContinuousFunction
open scoped Topology ContDiff

namespace Kirchhoff.Cascade.Cut

open Modal Modal.Mark

variable {ι : Type} [Fintype ι] [DecidableEq ι] {r k : ι}
  {b : Cut r k} {p : Base ι} {x : ℤ →ᵇ Coords r}
  {D m v ρ R : ℝ}

/-- Uniform bounds for a branch, recording a positive lower bound on
the entire time interval and the reserve needed at its input. -/
structure Guard (a : Branch r k) (z : Params r) (D m v ρ : ℝ) : Prop where
  safe : ReturnResidual.Safe a z D (2*m) ρ
  speed : v ≤ a.speed
  duration : Icc (a.time z - ρ) (a.time z + ρ) ⊆ Icc ρ D

/-- The terminal chart is expressed in the target coordinates. -/
structure Windows (b : Cut r k) (p : Base ι) (x : ℤ →ᵇ Coords r)
    (D m v ρ R : ℝ) : Prop where
  left : ∀ n : ℤ, n < 0 → ∀ q, ‖q - x n‖ ≤ R → Guard b.left (p,q) D m v ρ
  middle : ∀ q, ‖q - x 0‖ ≤ R → Guard b.fly (p,q) D m v ρ
  right : ∀ n : ℤ, 0 < n → ∀ q, ‖q - x n‖ ≤ R → Guard b.right (b.target (p,q)) D m v ρ

/-- One compact set for each of the three tags. -/
def visits (p : Base ι) (x : ℤ →ᵇ Coords r) (j : Fin 3) : Set (Params r) :=
  closure ((fun n => (p,x n)) '' {n | tag n = j})

theorem mem_visits (p : Base ι) (x : ℤ →ᵇ Coords r) (n : ℤ) :
    (p,x n) ∈ visits p x (tag n) :=
  subset_closure ⟨n,rfl,rfl⟩

theorem compact_visits (p : Base ι) (x : ℤ →ᵇ Coords r) (j : Fin 3) :
    IsCompact (visits p x j) := by
  refine (isCompact_closedBall (0 : Params r) (max ‖p‖ ‖x‖)).of_isClosed_subset
    isClosed_closure (closure_minimal ?_ isClosed_closedBall)
  rintro _ ⟨n, _, rfl⟩
  rw [mem_closedBall, dist_zero_right, Prod.norm_def]
  exact max_le_max le_rfl (norm_coe_le_norm x n)

section Monotonicity

variable {D' m' v' ρ' R' : ℝ}

/-- A smaller input reserve, speed threshold and time radius may be used
without changing the selected root. -/
theorem Guard.mono {a : Branch r k} {z : Params r}
    (h : Guard a z D m v ρ) (hD : D ≤ D') (hm : 0 ≤ m') (hm' : m' ≤ m)
    (hv : v' ≤ v) (hρ : ρ' ≤ ρ) : Guard a z D' m' v' ρ' := by
  have sub : Icc (a.time z - ρ') (a.time z + ρ') ⊆ Icc (a.time z - ρ) (a.time z + ρ) :=
    Icc_subset_Icc (sub_le_sub_left hρ _) (add_le_add_right hρ _)
  refine ⟨⟨h.safe.source, ?_, sub.trans h.safe.window,
      (sub.trans h.safe.duration).trans (Icc_subset_Icc le_rfl hD)⟩, hv.trans h.speed,
    (sub.trans h.duration).trans (Icc_subset_Icc hρ hD)⟩
  exact (pow_le_pow_left₀ (mul_nonneg (by norm_num) hm)
    (mul_le_mul_of_nonneg_left hm' (by norm_num)) 2).trans h.safe.margin

theorem Windows.mono (h : b.Windows p x D m v ρ R) (hD : D ≤ D')
    (hm : 0 ≤ m') (hm' : m' ≤ m) (hv : v' ≤ v) (hρ : ρ' ≤ ρ) (hR : R' ≤ R) :
    b.Windows p x D' m' v' ρ' R' :=
  ⟨fun n hn q hq => (h.left n hn q (hq.trans hR)).mono hD hm hm' hv hρ,
    fun q hq => (h.middle q (hq.trans hR)).mono hD hm hm' hv hρ,
    fun n hn q hq => (h.right n hn q (hq.trans hR)).mono hD hm hm' hv hρ⟩

end Monotonicity

private theorem finite_small {J : Type*} [Finite J] {s : J → ℝ} (h : ∀ j, 0 < s j) :
    ∃ r : ℝ, 0 < r ∧ ∀ j, r ≤ s j := by
  have small : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ j, r < s j :=
    eventually_all.mpr fun j => (gt_mem_nhds (h j)).filter_mono nhdsWithin_le_nhds
  obtain ⟨r, hr, hs⟩ := (eventually_mem_nhdsWithin.and small).exists
  exact ⟨r, hr, fun j => (hs j).le⟩

private theorem finite_large {J : Type*} [Finite J] (s : J → ℝ) :
    ∃ D : ℝ, 0 < D ∧ ∀ j, s j ≤ D := by
  have large : ∀ᶠ D in atTop, ∀ j, s j ≤ D := eventually_all.mpr fun _ => eventually_ge_atTop _
  exact ((eventually_gt_atTop 0).and large).exists

/-- Simultaneous compact control for any locally continuous parameter
family. No uniform continuity in the individual integer index is needed. -/
theorem compact_bundle {A : Type*} [TopologicalSpace A] {c : A}
    {P : A → Base ι} {f : A → (ℤ →ᵇ Coords r)}
    (hin : ∀ j, visits (P c) (f c) j ⊆ b.source j)
    (hP : ContinuousAt P c) (hf : ContinuousAt f c) :
    ∃ K : Fin 3 → Set (Params r), ∃ R : ℝ, 0 < R ∧
      (∀ j, IsCompact (K j) ∧ K j ⊆ b.source j) ∧
      ∀ᶠ d in 𝓝 c, ∀ n : ℤ, ∀ q, ‖q - f d n‖ ≤ R → (P d,q) ∈ K (tag n) := by
  choose r hr hsub using fun j =>
    (compact_visits (P c) (f c) j).exists_cthickening_subset_open (b.open_source j) (hin j)
  obtain ⟨s, hs, hsmall⟩ := finite_small hr
  let K (j : Fin 3) := cthickening (r j) (visits (P c) (f c) j)
  refine ⟨K, s/2, half_pos hs, fun j => ⟨(compact_visits _ _ j).cthickening, hsub j⟩, ?_⟩
  filter_upwards [hP (ball_mem_nhds _ hs), hf (ball_mem_nhds _ (half_pos hs))]
    with d hd hd' n q hq
  have hp : dist (P d) (P c) < s := hd
  have hdist : dist (f d n) (f c n) < s/2 :=
    lt_of_le_of_lt (dist_coe_le_dist n) (show dist (f d) (f c) < s/2 from hd')
  apply closedBall_subset_cthickening (mem_visits (P c) (f c) n) (r (tag n))
  rw [mem_closedBall, Prod.dist_eq]
  refine (max_le hp.le ((dist_triangle q (f d n) (f c n)).trans ?_)).trans (hsmall _)
  rw [dist_eq_norm q (f d n)]
  linarith only [hq, hdist]

/-- Compact subsets of the positive-time source have a common input
reserve and a common interval of transverse return times. -/
theorem guard_compact {a : Branch r k} {K : Set (Params r)}
    (hK : IsCompact K) (hin : ∀ z ∈ K, z ∈ a.source ∧ 0 < a.time z) :
    ∃ D m v ρ : ℝ, 0 < D ∧ 0 < m ∧ 0 < v ∧ 0 < ρ ∧
      ∀ z ∈ K, Guard a z D m v ρ := by
  have hc : ContinuousOn a.time K :=
    a.contDiffOn_time.continuousOn.mono fun z hz => (hin z hz).1
  obtain ⟨B,hB⟩ := hK.exists_bound_of_continuousOn hc
  let D := |B| + 1
  have htime : a.time '' K ⊆ a.window ∩ Ioo 0 D := by
    rintro _ ⟨z,hz,rfl⟩
    have hz' := hB z hz
    rw [Real.norm_eq_abs] at hz'
    exact ⟨a.time_mem _ (hin z hz).1, (hin z hz).2,
      lt_of_le_of_lt (((le_abs_self _).trans hz').trans (le_abs_self _)) (lt_add_one _)⟩
  obtain ⟨d, hd, hd'⟩ := ReturnResidual.compact_windows
    (hK.image_of_continuousOn hc) (a.isOpen_window.inter isOpen_Ioo) htime
  have hp : ∀ z ∈ K, 0 < ReturnResidual.inputRad z :=
    fun z hz => ReturnResidual.inputRad_positive (a.valid (hin z hz).1)
  obtain ⟨M, hM, hM'⟩ := hK.exists_forall_le'
    (ReturnResidual.continuous_inputRad r).continuousOn hp
  refine ⟨D, Real.sqrt M / 2, a.speed, d/2, by unfold D; positivity,
    by positivity, a.speed_pos, half_pos hd, fun z hz => ?_⟩
  have hs := hd' _ (mem_image_of_mem a.time hz)
  have hw : Icc (a.time z - d/2) (a.time z + d/2) ⊆ a.window ∩ Ioo 0 D :=
    (Icc_subset_Icc (by linarith only [hd]) (by linarith only [hd])).trans hs
  refine ⟨⟨(hin z hz).1, ?_, fun _ h => (hw h).1,
    fun _ h => Ioo_subset_Icc_self (hw h).2⟩, le_rfl, ?_⟩
  · rw [show 2 * (Real.sqrt M / 2) = Real.sqrt M by ring, Real.sq_sqrt hM.le]
    exact hM' z hz
  · intro t ht
    have hlo : 0 < a.time z - d :=
      (hs (left_mem_Icc.mpr (by linarith only [hd]))).2.1
    exact ⟨by linarith only [ht.1, hlo], (hw ht).2.2.le⟩

/-- Restrict all three branches at once, applying the frame only for the
right-hand visits. -/
theorem guards_of_compact {K : Fin 3 → Set (Params r)}
    (hK : ∀ j, IsCompact (K j) ∧ K j ⊆ b.source j) :
    ∃ D m v ρ : ℝ, 0 < D ∧ 0 < m ∧ 0 < v ∧ 0 < ρ ∧
      (∀ z ∈ K 0, Guard b.left z D m v ρ) ∧
      (∀ z ∈ K 1, Guard b.fly z D m v ρ) ∧
      (∀ z ∈ K 2, Guard b.right (b.target z) D m v ρ) := by
  obtain ⟨D₀, m₀, v₀, ρ₀, hD₀, hm₀, hv₀, hρ₀, ha⟩ := guard_compact
    (a := b.left) (hK 0).1 (fun _ hz => (hK 0).2 hz)
  obtain ⟨D₁, m₁, v₁, ρ₁, _, hm₁, hv₁, hρ₁, hb⟩ := guard_compact
    (a := b.fly) (hK 1).1 (fun _ hz => (hK 1).2 hz)
  obtain ⟨D₂, m₂, v₂, ρ₂, _, hm₂, hv₂, hρ₂, hc⟩ := guard_compact
    (a := b.right) ((hK 2).1.image b.smooth_target.continuous) (by
      rintro _ ⟨z,hz,rfl⟩
      exact (hK 2).2 hz)
  have hm : 0 < min m₀ (min m₁ m₂) := lt_min hm₀ (lt_min hm₁ hm₂)
  refine ⟨max D₀ (max D₁ D₂), min m₀ (min m₁ m₂), min v₀ (min v₁ v₂),
    min ρ₀ (min ρ₁ ρ₂), lt_max_of_lt_left hD₀, hm, lt_min hv₀ (lt_min hv₁ hv₂),
    lt_min hρ₀ (lt_min hρ₁ hρ₂), ?_, ?_, ?_⟩
  · exact fun z hz => (ha z hz).mono (le_max_left _ _) hm.le (min_le_left _ _)
      (min_le_left _ _) (min_le_left _ _)
  · exact fun z hz => (hb z hz).mono (le_max_of_le_right (le_max_left _ _)) hm.le
      (min_le_of_right_le (min_le_left _ _)) (min_le_of_right_le (min_le_left _ _))
      (min_le_of_right_le (min_le_left _ _))
  · exact fun z hz => (hc _ (mem_image_of_mem _ hz)).mono
      (le_max_of_le_right (le_max_right _ _)) hm.le (min_le_of_right_le (min_le_right _ _))
      (min_le_of_right_le (min_le_right _ _)) (min_le_of_right_le (min_le_right _ _))

/-- The time horizon and radii can be chosen before selecting any
frequency in a sufficiently small neighbourhood. -/
theorem windows_near {A : Type*} [TopologicalSpace A] {c : A}
    {P : A → Base ι} {f : A → (ℤ →ᵇ Coords r)}
    (hin : ∀ j, visits (P c) (f c) j ⊆ b.source j)
    (hP : ContinuousAt P c) (hf : ContinuousAt f c) :
    ∃ D m v ρ R : ℝ, 0 < D ∧ 0 < m ∧ 0 < v ∧ 0 < ρ ∧ 0 < R ∧
      ∀ᶠ d in 𝓝 c, b.Windows (P d) (f d) D m v ρ R := by
  obtain ⟨K, R, hR, hK, hs⟩ := compact_bundle hin hP hf
  obtain ⟨D,m,v,ρ,hD,hm,hv,hρ,ha,hb,hc⟩ := guards_of_compact hK
  refine ⟨D,m,v,ρ,R,hD,hm,hv,hρ,hR,?_⟩
  filter_upwards [hs] with d hd
  refine ⟨fun n hn q hq => ha _ ?_, fun q hq => hb _ (hd 0 q hq),
    fun n hn q hq => hc _ ?_⟩
  · rw [← tag_left hn]
    exact hd n q hq
  · rw [← tag_right hn]
    exact hd n q hq

theorem uniform_windows {β E : ℝ} {h : ι → ℝ} {f : (ι → ℝ) → (ℤ →ᵇ Coords r)}
    (hin : ∀ j, visits (params β E h) (f h) j ⊆ b.source j)
    (hf : ContinuousAt f h) :
    ∃ D m v ρ R : ℝ, 0 < D ∧ 0 < m ∧ 0 < v ∧ 0 < ρ ∧ 0 < R ∧
      ∀ᶠ q in 𝓝 h, b.Windows (params β E q) (f q) D m v ρ R :=
  windows_near (P := params β E) hin (by unfold params; fun_prop) hf

theorem windows_of_inside (hin : ∀ j, visits p x j ⊆ b.source j) :
    ∃ D m v ρ R : ℝ, 0 < D ∧ 0 < m ∧ 0 < v ∧ 0 < ρ ∧ 0 < R ∧
      b.Windows p x D m v ρ R := by
  obtain ⟨D,m,v,ρ,R,hD,hm,hv,hρ,hR,hw⟩ := windows_near
    (P := fun _ : ℝ => p) (f := fun _ => x) (c := 0) hin continuousAt_const continuousAt_const
  exact ⟨D,m,v,ρ,R,hD,hm,hv,hρ,hR,hw.self_of_nhds⟩

/-- A finite family may contain edges of different dimensions. -/
theorem finite_windows {J : Type*} [Finite J] {ι : J → Type}
    [∀ j, Fintype (ι j)] [∀ j, DecidableEq (ι j)] {r k : ∀ j, ι j}
    {b : ∀ j, Cut (r j) (k j)} {p : ∀ j, Base (ι j)} {x : ∀ j, ℤ →ᵇ Coords (r j)}
    (hin : ∀ j d, visits (p j) (x j) d ⊆ (b j).source d) :
    ∃ D m v ρ R : ℝ, 0 < D ∧ 0 < m ∧ 0 < v ∧ 0 < ρ ∧ 0 < R ∧
      ∀ j, (b j).Windows (p j) (x j) D m v ρ R := by
  choose D m v ρ R _ hm hv hρ hR hw using fun j => windows_of_inside (hin j)
  obtain ⟨d, hd, hd'⟩ := finite_large D
  obtain ⟨a, ha, ha'⟩ := finite_small hm
  obtain ⟨s, hs, hs'⟩ := finite_small hv
  obtain ⟨q, hq, hq'⟩ := finite_small hρ
  obtain ⟨r, hr, hr'⟩ := finite_small hR
  exact ⟨d,a,s,q,r,hd,ha,hs,hq,hr,
    fun j => (hw j).mono (hd' j) ha.le (ha' j) (hs' j) (hq' j) (hr' j)⟩

/-- All actual visits of one tag, and all trial points within a fixed
section radius of them, over an entire frequency neighbourhood. -/
def family {A : Type*} (U : Set A) (P : A → Base ι)
    (f : A → (ℤ →ᵇ Coords r)) (R : ℝ) (j : Fin 3) : Set (Params r) :=
  closure {z | ∃ d ∈ U, ∃ n : ℤ, tag n = j ∧ z.1 = P d ∧ ‖z.2 - f d n‖ ≤ R}

/-- A single compact parameter neighbourhood can be chosen inside any
prescribed neighbourhood. The closure for each tag stays strictly in the
source of the corresponding branch, uniformly over that neighbourhood. -/
theorem compact_neighborhood {A : Type*} [PseudoMetricSpace A] [ProperSpace A]
    {c : A} {U : Set A} {P : A → Base ι} {f : A → (ℤ →ᵇ Coords r)}
    (hin : ∀ j, visits (P c) (f c) j ⊆ b.source j)
    (hP : ContinuousAt P c) (hf : ContinuousAt f c) (hU : U ∈ 𝓝 c) :
    ∃ V : Set A, ∃ R : ℝ, V ∈ 𝓝 c ∧ IsCompact V ∧ V ⊆ U ∧ 0 < R ∧
      ∀ j, IsCompact (family V P f R j) ∧ family V P f R j ⊆ b.source j := by
  obtain ⟨K,R,hR,hK,hs⟩ := compact_bundle hin hP hf
  obtain ⟨δ,hδ,hδ'⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (inter_mem hU hs)
  refine ⟨closedBall c δ, R, closedBall_mem_nhds _ hδ, isCompact_closedBall _ _,
    fun d hd => (hδ' hd).1, hR, fun j => ?_⟩
  have sub : family (closedBall c δ) P f R j ⊆ K j := by
    apply closure_minimal _ (hK j).1.isClosed
    rintro ⟨p,q⟩ ⟨d,hd,n,hj,hp,hq⟩
    have he : p = P d := hp
    rw [he, ← hj]
    exact (hδ' hd).2 n q hq
  exact ⟨(hK j).1.of_isClosed_subset isClosed_closure sub, sub.trans (hK j).2⟩

end Kirchhoff.Cascade.Cut
