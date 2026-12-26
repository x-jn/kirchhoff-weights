module

public import Kirchhoff.Cascade.TrialTraversal
public import Kirchhoff.Cascade.Far
public import Kirchhoff.Cascade.ShortArcs
public import Kirchhoff.Cascade.BandWidth
public import Kirchhoff.Cascade.Gluing
public import Kirchhoff.Cascade.TrialUpdate

@[expose] public section

/-!
# Propagation along the actual trial arcs

A passive pair used to fill a trial table is independent of the initial data
that determine the coefficient on the same arc. This distinction persists until
the fixed point is found. The formulas below use precisely the transfer on that
coefficient, both for the initial boundary direction and for outward propagation.
-/

noncomputable section

namespace Kirchhoff.Cascade.Far

set_option linter.concreteInstances false

open Modal Directions Set Filter

variable {ι : Type*} [Fintype ι]

/-- The transfer on the full finite trial system, in Euclidean coordinates. -/
def transfer (b : ℝ) (ρ : ι → ℝ) (z : State ι) (i : ι) (T : ℝ) : Plane ≃L[ℝ] Plane :=
  asPair.trans ((Gluing.transferEquiv b ρ z i T).trans asPair.symm)

/-- The dynamics determining the coefficient on a single trial step. -/
structure Arc (ι : Type*) where
  ρ : ι → ℝ
  z : State ι
  T : ℝ

namespace Arc

variable {M D μ β E L b : ℝ} {u : Arc ι}

def coeffAt (u : Arc ι) (b t : ℝ) : ℝ := Modal.coeff b (flow b u.ρ u.z t)

def motion (u : Arc ι) (b : ℝ) (i : ι) (p : Gluing.Pair) : Motion where
  ρ := u.ρ i
  T := u.T
  c := u.coeffAt b
  d := fun t => ShortArcs.dc u.ρ (flow b u.ρ u.z t)
  e := fun t => ShortArcs.ddc b u.ρ (flow b u.ρ u.z t)
  x := fun t => (passiveColumn b u.ρ u.z (u.ρ i) p t).1
  v := fun t => (passiveColumn b u.ρ u.z (u.ρ i) p t).2

def action (u : Arc ι) (b : ℝ) (i : ι) : Gluing.Pair ≃L[ℝ] Gluing.Pair :=
  Gluing.transferEquiv b u.ρ u.z i u.T

/-- A common bound depending only on the a priori compact intervals. -/
def control (μ β E L : ℝ) : ℝ :=
  max 1 (max (β + E + 1) (max μ⁻¹ (max (ShortArcs.M μ E L) (2 * ShortArcs.J E L))))

theorem control_pos (μ β E L : ℝ) : 0 < control μ β E L :=
  zero_lt_one.trans_le (le_max_left ..)

/-- These conditions involve only the given input at the start of each trial arc. -/
structure Valid (μ β E L D b : ℝ) (u : Arc ι) : Prop where
  duration : 0 ≤ u.T
  upper : u.T ≤ D
  lower : μ ≤ b
  offset : b ≤ β
  pos : ∀ i, 0 < u.ρ i
  energy : Modal.energy b u.z ≤ E
  small : ∃ P : Finset ι, (∀ i ∉ P, |u.ρ i| ≤ L) ∧
    ShortArcs.W b u.ρ P u.z * Real.exp (ShortArcs.K μ E L * D) < 1

theorem Valid.controlled (h : Valid μ β E L D b u) (hμ : 0 < μ) (i : ι) (p : Gluing.Pair) :
    Motion.Controlled (control μ β E L) (u.motion b i p) := by
  refine ⟨h.pos i, h.duration, ?_, fun t _ => ShortArcs.hasDerivAt_coeff b u.ρ u.z t,
    fun t _ => ShortArcs.hasDerivAt_dc b u.ρ u.z t, ?_, ?_⟩
  · intro t ht
    obtain ⟨P, ha, hP⟩ := h.small
    obtain ⟨hl, hu, hd, he⟩ := ShortArcs.coefficient_bounds hμ h.lower h.offset h.energy ha hP
      (show t ∈ Icc 0 D from ⟨ht.1, ht.2.trans h.upper⟩)
    exact Bounds.of_interval hμ hl hu hd he
  · intro t _
    exact hasFDerivAt_fst.comp_hasDerivAt t (hasDerivAt_passiveColumn b u.ρ u.z (u.ρ i) p t)
  · intro t _
    exact hasFDerivAt_snd.comp_hasDerivAt t (hasDerivAt_passiveColumn b u.ρ u.z (u.ρ i) p t)

theorem motion_zero (u : Arc ι) (b : ℝ) (i : ι) (p : Gluing.Pair) :
    ((u.motion b i p).x 0, (u.motion b i p).v 0) = p := by
  simp [motion]

theorem motion_end (u : Arc ι) (b : ℝ) (i : ι) (p : Gluing.Pair) :
    ((u.motion b i p).x u.T, (u.motion b i p).v u.T) = u.action b i p := by
  have h := (Gluing.transfer_solves b u.ρ u.z i u.T).push_eq
    (passiveColumn_solves b u.ρ u.z (u.ρ i) p 0 u.T)
  rw [passiveColumn_zero] at h
  exact h.symm

theorem pair_size (p : Gluing.Pair) : √(sizeSq p.1 p.2) = ‖asPair.symm p‖ := by
  rw [← Real.sqrt_sq (norm_nonneg (asPair.symm p)), EuclideanSpace.real_norm_sq_eq,
    Fin.sum_univ_two]
  rfl

theorem length_le (u : Arc ι) (b : ℝ) (i : ι) (p : Gluing.Pair) :
    (u.motion b i p).lengthAt 0 ≤ 2 * ‖p‖ := by
  have h := asPair_symm_bound p
  rw [← pair_size] at h
  simpa [Motion.lengthAt, Motion.S, motion] using h

theorem norm_le (p : Gluing.Pair) : ‖p‖ ≤ √(sizeSq p.1 p.2) := by
  rw [pair_size]
  simpa only [ContinuousLinearEquiv.apply_symm_apply] using asPair_bound (asPair.symm p)

theorem norm_le_length (u : Arc ι) (b : ℝ) (i : ι) (p : Gluing.Pair) :
    ‖u.action b i p‖ ≤ (u.motion b i p).lengthAt u.T := by
  rw [← motion_end]
  exact norm_le _

theorem length_end_le (u : Arc ι) (b : ℝ) (i : ι) (p : Gluing.Pair) :
    (u.motion b i p).lengthAt u.T ≤ 2 * ‖u.action b i p‖ := by
  have h := asPair_symm_bound (u.action b i p)
  rw [← pair_size, ← motion_end] at h
  rw [← motion_end]
  exact h

theorem norm_start_le (u : Arc ι) (b : ℝ) (i : ι) (p : Gluing.Pair) :
    ‖p‖ ≤ (u.motion b i p).lengthAt 0 := by
  simpa [Motion.lengthAt, Motion.S, motion] using norm_le p

def slowConstant (μ β E L D F : ℝ) :=
  2 * D * control μ β E L * Real.exp (D * control μ β E L * F)

/-- In Cartesian sup norm, a factor two converts the initial norm to the
Euclidean length used by the action. -/
theorem Valid.slow (h : Valid μ β E L D b u) (hμ : 0 < μ) (i : ι)
    {F : ℝ} (hF : u.ρ i ≤ F) (p : Gluing.Pair) :
    ‖u.action b i p - p‖ ≤ slowConstant μ β E L D F * u.ρ i * ‖p‖ := by
  have hd := h.duration.trans h.upper
  have hm := control_pos μ β E L
  have hp := h.pos i
  have hs := (h.controlled hμ i p).slow_step h.upper hF
  have h₁ : ‖u.action b i p - p‖ ≤
      √(sizeSq ((u.motion b i p).x u.T - (u.motion b i p).x 0)
        ((u.motion b i p).v u.T - (u.motion b i p).v 0)) := by
    exact (norm_le (u.action b i p - p)).trans_eq
      (by rw [← u.motion_end b i p]; simp [motion])
  apply h₁.trans
  apply hs.trans
  change D * _ * _ * u.ρ i * _ ≤ _
  apply (mul_le_mul_of_nonneg_left (length_le _ _ _ _) (by positivity)).trans
  unfold slowConstant
  exact le_of_eq (by ring)

end Arc

open Trial

/-- Restrict a propagated vector to a contiguous list of full trial arcs. -/
def along (U : ℕ → Arc ι) (b : ℝ) (i : ι) (y : ℕ → Gluing.Pair) (first k : ℕ) : Motion :=
  (U (first+k)).motion b i (y (first+k))

variable {N J K n first : ℕ} {w : ℕ → ℕ} {μ β E L D b C V κ α a W B : ℝ}
  {U : ℕ → Arc ι} {i : ι} {y : ℕ → Gluing.Pair}

/-- Bounds required before application of the outward transfer. These concern
the short trial arcs only, without any agreement between their active data. -/
structure ArcBounds [Growth] (N : ℕ) (w : ℕ → ℕ) (J : ℕ) (μ β E L D b C V κ : ℝ)
    (U : ℕ → Arc ι) : Prop where
  valid : ∀ k < offset w (4*N), Arc.Valid μ β E L D b (U k)
  count : ∀ m < 4*N, (length w m : ℝ) ≤ C * H J (m / 4)
  jump : ∀ k, k+1 < offset w (4*N) →
    |(U (k+1)).coeffAt b 0 - (U k).coeffAt b (U k).T| ≤
      V * δ κ J (outgoing 0 (edge : Node N w → ℕ) k / 4)

lemma along_join (h : y (first+n+1) = (U (first+n)).action b i (y (first+n))) :
    (along U b i y first n).Joined (along U b i y first (n+1)) := by
  have he := (U (first+n)).motion_end b i (y (first+n))
  rw [← h] at he
  have hz := (U (first+n+1)).motion_zero b i (y (first+n+1))
  have heq := he.trans hz.symm
  unfold along Motion.Joined
  rw [← Nat.add_assoc]
  exact ⟨congrArg Prod.fst heq, congrArg Prod.snd heq⟩

lemma ArcBounds.schedule [Growth] (h : ArcBounds N w J μ β E L D b C V κ U)
    (hμ : 0 < μ) (hc : 0 ≤ C) (hv : 0 ≤ V)
    (hfin : first + n < offset w (4*N))
    (hy : ∀ r < offset w (4*N), y (r+1) = (U r).action b i (y r)) :
    Far.Schedule (Arc.control μ β E L) D (4*C) (4*C*V) κ J (along U b i y first) n
      (fun k => pathEdge N w first k / 4) := by
  have ht := Trial.traversal hfin
  refine ⟨⟨?_, ?_⟩, ?_, ht.count hc h.count, ?_⟩
  · intro k hk
    exact (h.valid (first+k) (by omega)).controlled hμ i (y _)
  · intro k hk
    exact along_join (hy (first+k) (by omega))
  · intro k hk
    exact (h.valid (first+k) (by omega)).upper
  · intro m
    refine ht.sum_cost hc h.count hv (jump := fun k =>
      (along U b i y first k).jumpSize (along U b i y first (k+1))) ?_ m
    intro k hk
    unfold along
    rw [← Nat.add_assoc]
    exact h.jump (first+k) (by omega)

/-- The two end lengths are compared with the same coordinate path. -/
lemma along_start (U : ℕ → Arc ι) (b : ℝ) (i : ι) (y : ℕ → Gluing.Pair) (first : ℕ) :
    ‖y first‖ ≤ (along U b i y first 0).lengthAt 0 ∧
    (along U b i y first 0).lengthAt 0 ≤ 2 * ‖y first‖ :=
  ⟨(U first).norm_start_le b i _, (U first).length_le b i _⟩

lemma along_end (h : y (first+n+1) = (U (first+n)).action b i (y (first+n))) :
    ‖y (first+n+1)‖ ≤ (along U b i y first n).lengthAt (U (first+n)).T ∧
    (along U b i y first n).lengthAt (U (first+n)).T ≤ 2 * ‖y (first+n+1)‖ := by
  rw [h]
  exact ⟨(U (first+n)).norm_le_length b i _, (U (first+n)).length_end_le b i _⟩

/-- Combined bounds for the far part of the trajectory and the outer edge
of the band when no far step is needed. -/
structure WidthBounds [Growth] (μ β E L D C V κ α a W B : ℝ) (K J : ℕ) : Prop where
  far : Propagates (Arc.control μ β E L) D (4*C) (4*C*V) κ α a W (2*B) K J
  near : ∀ l, B * Real.exp (-α*H J l/2) ≤ R α J l

theorem eventually_widthBounds [Growth] [Speed a] (μ β E L : ℝ) (hd : 0 < D) (hc : 0 < C)
    (hκ : 0 < κ) (hk : κ = Real.log a / 3) (hα : 0 < α) (ha : 1 < a) (hw : 0 < W) :
    ∀ᶠ K : ℕ in atTop, ∀ V : ℝ, 0 ≤ V → ∀ B : ℝ, 0 < B →
      ∀ᶠ J : ℕ in atTop, WidthBounds μ β E L D C V κ α a W B K J := by
  filter_upwards [eventually_propagates (Arc.control_pos μ β E L) hd
    (show 0 < 4*C by positivity) hκ hk hα ha hw] with K hK
  intro V hv B hB
  have ht : Tendsto (fun J : ℕ => α * (J:ℝ) / 4) atTop atTop :=
    (tendsto_natCast_atTop_atTop.const_mul_atTop hα).atTop_div_const (by norm_num)
  filter_upwards [hK (4*C*V) (by positivity) (2*B) (by positivity), ht.eventually (eventually_ge_atTop B),
    eventually_ge_atTop 1] with J hj hbig hJ
  refine ⟨hj, ?_⟩
  intro l
  have hj' : (1:ℝ) ≤ J := by exact_mod_cast hJ
  have hlin : (J:ℝ) ≤ H J l := by
    apply le_trans _ (Gaussian.H_sq_le J l)
    nlinarith [show (0:ℝ) ≤ l by positivity]
  calc
    _ ≤ Real.exp B * Real.exp (-α*H J l/2) :=
      mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp B]) (Real.exp_pos _).le
    _ ≤ _ := by
      rw [← Real.exp_add, R, Real.exp_le_exp]
      linarith [mul_le_mul_of_nonneg_left hlin hα.le]

variable {Ω : Label → ℝ} {R₀ : ℕ} {L₀ U₀ : ℝ} {A : ℕ → Arc (Mode N)}

/-- Frequencies on a physical step, including the factor from changing the time unit. -/
def Scaled (R₀ : ℕ) (Ω : Label → ℝ) (a : ℝ)
    (w : ℕ → ℕ) (A : ℕ → Arc (Mode N)) :=
  ∀ ⦃s t : Node N w⦄, Step s t → ∀ i : Mode N,
    (A (stamp s)).ρ i = Frequencies.ρ R₀ Ω a (gen s) i.val

lemma Scaled.at_step (h : Scaled R₀ Ω a w A) {r : ℕ} (hr : first+r < offset w (4*N))
    (i : Mode N) :
    (A (first+r)).ρ i = Frequencies.ρ R₀ Ω a (pathEdge N w first r / 4) i.val := by
  obtain ⟨s,t,hs,hst⟩ := step_at hr
  rw [pathEdge, ← hst, hs.outgoing_eq]
  exact h hs i

lemma past_generation {r l : ℕ} (hr : first+r < offset w (4*N))
    (hh : first+r < offset w (4*l)) : pathEdge N w first r / 4 < l := by
  have he := (path_spec hr).2.2
  have hs : offset w (pathEdge N w first r) < offset w (4*l) := by omega
  have := (offset_strictMono w).lt_iff_lt.mp hs
  omega

lemma future_generation {r l : ℕ} (hr : first+r < offset w (4*N))
    (hh : offset w (4*min N (l+K+1)) ≤ first+r) :
    l+K < pathEdge N w first r / 4 := by
  obtain ⟨hn,ht,he⟩ := path_spec hr
  have hs : offset w (4*min N (l+K+1)) < offset w (pathEdge N w first r + 1) := by
    rw [offset_succ]
    omega
  have := (offset_strictMono w).lt_iff_lt.mp hs
  omega

theorem WidthBounds.backward [Growth]
    (h : WidthBounds μ β E L D C V κ α a (Frequencies.scaleBound L₀ U₀) B K J)
    (hμ : 0 < μ) (hc : 0 ≤ C) (hv : 0 ≤ V) (ha : 1 < a) (hL : 0 < L₀)
    (had : Frequencies.Admissible R₀ Ω) (hs : Scaled R₀ Ω a w A)
    (hb : ArcBounds N w J μ β E L D b C V κ A) (i : Mode N)
    (hl : L₀ * a ^ i.val.1 ≤ Ω i.val) (hu : Ω i.val ≤ U₀ * a ^ i.val.1)
    (hfin : first + n < offset w (4*N))
    (hp : first + n < offset w (4*(i.val.1-K)))
    (hy : ∀ r < offset w (4*N), y (r+1) = (A r).action b i (y r))
    (hend : ‖y (first+n+1)‖ ≤ B * Real.exp (-α*H J i.val.1/2)) :
    ‖y first‖ ≤ R α J i.val.1 := by
  have hd := hb.schedule hμ hc hv hfin hy
  apply (along_start A b i y first).1.trans
  refine (h.far (l := i.val.1) hd).1 ?_ ?_
  · intro r hr
    have ht : first+r < offset w (4*N) := by omega
    have hg := past_generation (l := i.val.1-K) ht (by omega)
    refine ⟨hg, ?_⟩
    change ((A (first+r)).ρ i)⁻¹ ≤ _
    rw [hs.at_step ht]
    exact had.past_bound (zero_lt_one.trans ha) hL hl hu (by omega)
  · apply (along_end (hy _ hfin)).2.trans
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hend (by norm_num)

theorem WidthBounds.forward [Growth]
    (h : WidthBounds μ β E L D C V κ α a (Frequencies.scaleBound L₀ U₀) B K J)
    (hμ : 0 < μ) (hc : 0 ≤ C) (hv : 0 ≤ V) (ha : 1 < a)
    (had : Frequencies.Admissible R₀ Ω) (hs : Scaled R₀ Ω a w A)
    (hb : ArcBounds N w J μ β E L D b C V κ A) (i : Mode N)
    (hl : L₀ * a ^ i.val.1 ≤ Ω i.val) (hu : Ω i.val ≤ U₀ * a ^ i.val.1)
    (hfin : first + n < offset w (4*N))
    (hp : offset w (4*min N (i.val.1+K+1)) ≤ first)
    (hy : ∀ r < offset w (4*N), y (r+1) = (A r).action b i (y r))
    (hstart : ‖y first‖ ≤ B * Real.exp (-α*H J i.val.1/2)) :
    ‖y (first+n+1)‖ ≤ R α J i.val.1 := by
  have hd := hb.schedule hμ hc hv hfin hy
  apply (along_end (hy _ hfin)).1.trans
  refine (h.far (l := i.val.1) hd).2 ?_ ?_
  · intro r hr
    have ht : first+r < offset w (4*N) := by omega
    have hg := future_generation (l := i.val.1) (K := K) ht (by omega)
    refine ⟨hg, ?_⟩
    change (A (first+r)).ρ i ≤ _
    rw [hs.at_step ht]
    exact had.future_bound (zero_lt_one.trans ha) hl hu (by omega)
  · apply (along_start A b i y first).2.trans
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hstart (by norm_num)

/-- The band includes both boundary stamps. On either complementary interval
its outer stamp is the input for an estimate that runs outwards. -/
theorem WidthBounds.outward [Growth]
    (h : WidthBounds μ β E L D C V κ α a (Frequencies.scaleBound L₀ U₀) B K J)
    (hμ : 0 < μ) (hc : 0 ≤ C) (hv : 0 ≤ V) (ha : 1 < a) (hL : 0 < L₀)
    (had : Frequencies.Admissible R₀ Ω) (hs : Scaled R₀ Ω a w A)
    (hb : ArcBounds N w J μ β E L D b C V κ A) (s : Node N w) (i : Mode N)
    (hp : i.val ∉ activeAt (edge s))
    (hl : L₀ * a ^ i.val.1 ≤ Ω i.val) (hu : Ω i.val ≤ U₀ * a ^ i.val.1)
    (hy : ∀ r < offset w (4*N), y (r+1) = (A r).action b i (y r))
    (hnear : ∀ r ∈ uIcc (stamp (anchor s i)) (bandEnd K s i),
      ‖y r‖ ≤ B * Real.exp (-α*H J i.val.1/2)) :
    ‖y (stamp s)‖ ≤ R α J i.val.1 := by
  by_cases hm : stamp s ∈ uIcc (stamp (anchor s i)) (bandEnd K s i)
  · exact (hnear _ hm).trans (h.near i.val.1)
  have he := hnear _ right_mem_uIcc
  rw [mem_uIcc] at hm
  by_cases hbefore : edge s < introEdge i.val
  · have hsa : stamp s ≤ stamp (anchor s i) := by
      refine (stamp_range s).2.trans (le_trans ?_ (stamp_range (anchor s i)).1)
      apply (offset_strictMono w).monotone
      rw [(anchor_past hbefore).1]
      exact hbefore
    have hl' := mem_allLabels.mp i.property
    have hbnd : bandEnd K s i ≤ offset w (4*N) := by
      rw [bandEnd, ite_eq_left hbefore]
      apply (offset_strictMono w).monotone
      omega
    have hd : stamp s < bandEnd K s i := by omega
    let q := bandEnd K s i - stamp s - 1
    have eq : stamp s + q + 1 = bandEnd K s i := by dsimp [q]; omega
    refine h.backward (first := stamp s) (n := q) hμ hc hv ha hL had hs hb i hl hu
      (by omega) ?_ hy ?_
    · rw [bandEnd, ite_eq_left hbefore] at eq
      omega
    · rw [eq]; exact he
  · rw [mem_active_iff] at hp
    have hafter : removeEdge i.val < edge s := by omega
    have has : stamp (anchor s i) ≤ stamp s := by
      refine (stamp_range (anchor s i)).2.trans (le_trans ?_ (stamp_range s).1)
      apply (offset_strictMono w).monotone
      rw [(anchor_future hafter).1]
      exact hafter
    have hd : bandEnd K s i < stamp s := by omega
    let q := stamp s - bandEnd K s i - 1
    have eq : bandEnd K s i + q + 1 = stamp s := by dsimp [q]; omega
    have ht := stamp_le s
    rw [← eq]
    refine h.forward hμ hc hv ha had hs hb i hl hu (by omega) ?_ hy he
    rw [bandEnd, ite_eq_right hbefore]

/-- Passive entries of an actual trial update satisfy both inequalities of the
finite box. The in-band estimate and the outward step use the very same family
of transfers. The small-frequency difference bound holds for every input in the
allowed ball, including before any fixed point has been found. -/
theorem WidthBounds.propagationBounds [Growth]
    (h : WidthBounds μ β E L D C V κ α a (Frequencies.scaleBound L₀ U₀) B K J)
    (hμ : 0 < μ) (hc : 0 ≤ C) (hv : 0 ≤ V) (ha : 1 < a) (hL : 0 < L₀) (hU : 0 < U₀)
    (had : Frequencies.Admissible R₀ Ω) (hs : Scaled R₀ Ω a w A)
    (hb : ArcBounds N w J μ β E L D b C V κ A)
    (hl : ∀ i, L₀ * a ^ i.1 ≤ Ω i) (hu : ∀ i, Ω i ≤ U₀ * a ^ i.1)
    {d : Data N w Gluing.Pair} {c : Table N w Gluing.Pair}
    {T : ℕ → Mode N → Gluing.Pair ≃L[ℝ] Gluing.Pair}
    (hr : d.R = R α J) (hρ : d.ρ = Frequencies.ρ R₀ Ω a)
    (hd : Arc.slowConstant μ β E L D (3 * U₀ / 2) ≤ d.C)
    (ht : ∀ k < offset w (4*N), ∀ i, T k i = (A k).action b i)
    (hnear : ∀ s, ∀ i : Mode N, i.val ∉ activeAt (edge s) →
      ∀ r ∈ uIcc (stamp (anchor s i)) (bandEnd K s i),
      ‖move (fun k => T k i) (stamp (anchor s i)) r (c (anchor s i) i)‖ ≤
        B * Real.exp (-α*H J i.val.1/2)) :
    PropagationBounds d c T := by
  constructor
  · intro s i hi
    rw [hr]
    refine h.outward hμ hc hv ha hL had hs hb s i hi (hl i.val) (hu i.val)
      (y := fun r => move (fun k => T k i) (stamp (anchor s i)) r (c (anchor s i) i))
      ?_ (hnear s i hi)
    intro r hlt
    rw [move_succ, ht r hlt]
  · intro s t st i hslow p hp
    have hvalid := hb.valid (stamp s) st.stamp_lt
    have hfreq := hs st i
    have hF : (A (stamp s)).ρ i ≤ 3 * U₀ / 2 := by
      rw [hfreq]
      exact (le_abs_self _).trans (had.slow_bound ha.le hU (hl _) (hu _) hslow.le)
    rw [ht _ st.stamp_lt, Data.slow, hρ, ← hfreq]
    have hd' := hvalid.duration.trans hvalid.upper
    have hf := hvalid.pos i
    have hm := Arc.control_pos μ β E L
    have hn : 0 ≤ Arc.slowConstant μ β E L D (3 * U₀ / 2) := by
      unfold Arc.slowConstant
      positivity
    exact (hvalid.slow hμ i hF p).trans
      (mul_le_mul (mul_le_mul_of_nonneg_right hd hf.le) hp (norm_nonneg _)
        (mul_nonneg (hn.trans hd) hf.le))

set_option maxHeartbeats 600000 in
/-- Derivation of all aggregated costs from reference tubes. The two
nearby endpoints at a middle are estimated against one marked coefficient.
No equality of the two trial endpoint coefficients is used. -/
theorem ArcBounds.of_tubes [Growth] {ν G : ℝ} {ref : ℕ → ℕ → ℝ} {mark : ℕ → ℝ}
    (hν : 0 ≤ ν) (hκ : 0 ≤ κ) (hg : 0 ≤ G) (hj : 1 ≤ J) (hJ : κ ≤ ν * J)
    (hw : ∀ m : ℕ, H J (m/4) ≤ w m) (hu : ∀ m : ℕ, (w m : ℝ) ≤ 2 * H J (m/4))
    (hvalid : ∀ k < offset w (4*N), Arc.Valid μ β E L D b (U k))
    (hstart : ∀ s t : Node N w, Step s t →
      |(U (stamp s)).coeffAt b 0 - ref (edge s) (index s)| ≤ G * δ κ J (gen s))
    (hend : ∀ s t : Node N w, Step s t →
      |(U (stamp s)).coeffAt b (U (stamp s)).T - ref (edge s) (index s+1)| ≤
        G * δ κ J (gen s))
    (hbefore : ∀ m, m+1 < 4*N →
      |ref m (length w m) - mark (m+1)| ≤ G * Real.exp (-ν * w (m+1)))
    (hafter : ∀ m, m+1 < 4*N →
      |ref (m+1) 0 - mark (m+1)| ≤ G * Real.exp (-ν * w (m+1))) :
    ArcBounds N w J μ β E L D b 11 (4*G) κ U := by
  refine ⟨hvalid, fun m _ => Freeze.length_bound hj le_rfl hu m, ?_⟩
  intro k hk
  have href : Freeze.ArcBounds N 1 J κ ν G (length w) (pathEdge N w k) (pathIndex N w k) w
      (fun r => (U (k+r)).coeffAt b 0) (fun r => (U (k+r)).coeffAt b (U (k+r)).T)
      ref mark := by
    refine ⟨?_, ?_, hbefore, hafter⟩
    · intro r hr
      obtain ⟨s,t,st,hs⟩ := step_at (N := N) (w := w) (r := k+r) (by omega)
      rw [pathEdge, pathIndex, ← hs, st.outgoing_eq, st.outgoing_eq]
      exact hstart s t st
    · intro r hr
      obtain ⟨s,t,st,hs⟩ := step_at (N := N) (w := w) (r := k+r) (by omega)
      rw [pathEdge, pathIndex, ← hs, st.outgoing_eq, st.outgoing_eq]
      exact hend s t st
  rw [abs_sub_comm]
  have hjump := href.jump (Trial.traversal hk) hκ hν hg hJ hw (show 0 < 1 by decide)
  dsimp only [pathEdge, Nat.add_zero] at hjump
  exact hjump

end Kirchhoff.Cascade.Far
