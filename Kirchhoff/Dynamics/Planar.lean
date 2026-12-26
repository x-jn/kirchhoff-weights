module

public import Kirchhoff.Certificate.Symbolic
public import Kirchhoff.Dynamics.Hyperbolic
public import Kirchhoff.Dynamics.Nearby

@[expose] public section

/-!
# Persistence, hyperbolicity, and splitting of the planar trajectories

The strict mixed tests are stable on all 93 edges under a single
perturbation of the physical frequencies. We transfer the inverse to
section coordinates before using area preservation. Frame maps themselves
may have determinants different from one.
-/

noncomputable section

open Filter
open scoped ContDiff Topology

namespace Kirchhoff.Planar

open Certificate Certificate.Symbolic Itinerary Bilateral

/-- The signed and framed return satisfies the strict scalar tests on
each edge. The derivative bounds are required on the entire rectangle. -/
def Tested (F : SectionMap) : Prop :=
  ∀ i j, Follows i j → ∃ l m b c d σ : ℝ,
    Mixed.Bounds Section.radius Table.rate l m b c d σ ∧
    Mixed.Centre Section.radius Table.rate l b c d (edge F i j 0).1 (edge F i j 0).2 ∧
    Mixed.Encloses Section.radius l m b c d σ (edge F i j)

def ConservesArea (F : SectionMap) : Prop :=
  ∀ (i : Node) (z : Plane), Section.InBox i true z.1 z.2 →
    Hyperbolic.Area (fderiv ℝ (F i) z)

/-- The linearized section dynamics in physical Cartesian coordinates. -/
def linear (F : SectionMap) (p : ℤ → Node) (a : ℤ → Plane) (n : ℤ) : Plane → Plane :=
  fderiv ℝ (F (p n)) (a n)

def frameCost : ℝ := (finite_frame_bound frame).choose

theorem frameCost_nonneg : 0 ≤ frameCost := (finite_frame_bound frame).choose_spec.1
theorem frame_bound (i : Node) : ‖(frame i).toContinuousLinearMap‖ ≤ frameCost :=
  (finite_frame_bound frame).choose_spec.2.1 i
theorem frame_symm_bound (i : Node) : ‖(frame i).symm.toContinuousLinearMap‖ ≤ frameCost :=
  (finite_frame_bound frame).choose_spec.2.2 i

theorem dist_chart_bound (i : Node) (z w : Plane) :
    dist (chart i z) (chart i w) ≤ frameCost * dist z w := by
  rw [chart, chart, dist_add_left, dist_eq_norm, dist_eq_norm, ← map_sub]
  exact ((frame i).toContinuousLinearMap.le_opNorm (z-w)).trans
    (mul_le_mul_of_nonneg_right (frame_bound i) (norm_nonneg _))

theorem dist_coords_bound (i : Node) (a b : Plane) :
    dist a b ≤ frameCost * dist (coords i a) (coords i b) := by
  simpa only [chart_coords] using dist_chart_bound i (coords i a) (coords i b)

variable {F : SectionMap} {p q : ℤ → Node} {a b : ℤ → Plane}

namespace Tested

variable (ht : Tested F)
include ht

theorem valid : ∃ s : Node → Node → ℝ, ∀ i j,
    Follows i j → Valid Section.radius Table.rate (edge F i j) (s i j) := by
  have h (i j : Node) : ∃ t : ℝ, Follows i j →
      Valid Section.radius Table.rate (edge F i j) t := by
    by_cases he : Follows i j
    · obtain ⟨_, _, _, _, _, _, hb, hc, hg⟩ := ht i j he
      exact ⟨_, fun _ => valid_of_bounds hb hg hc⟩
    · exact ⟨0, fun hf => (he hf).elim⟩
  choose s hs using h
  exact ⟨s, hs⟩

theorem unique (hp : Itinerary.Path p) : ∃! a, SectionOrbit F p a := by
  obtain ⟨_, hv⟩ := ht.valid
  exact existsUnique_section hv hp

theorem periodic (hp : Itinerary.Path p) (ha : SectionOrbit F p a) {k : ℤ}
    (hk : Function.Periodic p k) : Function.Periodic a k := by
  obtain ⟨_, hv⟩ := ht.valid
  exact ha.periodic hv hp hk

theorem locality (hp : Itinerary.Path p) (ha : SectionOrbit F p a) (hb : SectionOrbit F q b)
    (n : ℤ) (d : ℕ) (hag : ∀ j, n - d ≤ j → j ≤ n + d → p j = q j) :
    dist (a n) (b n) ≤ frameCost * (2 * Section.radius * Table.rate ^ d) := by
  obtain ⟨_, hv⟩ := ht.valid
  have hc := ha.locality hv hp hb n d hag
  rw [← hag n (by omega) (by omega)] at hc
  exact (dist_coords_bound (p n) _ _).trans (mul_le_mul_of_nonneg_left hc frameCost_nonneg)

theorem inverse_with_frame_bounds {C D : ℝ} (hC₀ : 0 ≤ C) (hD₀ : 0 ≤ D)
    (hC : ∀ i, ‖(frame i).toContinuousLinearMap‖ ≤ C)
    (hD : ∀ i, ‖(frame i).symm.toContinuousLinearMap‖ ≤ D)
    (hp : Itinerary.Path p) (ha : SectionOrbit F p a)
    {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 4 * (19/2000)) (k : ℤ) :
    HasInverse (fun n => fderiv ℝ (F (p n)) (a n)) (weight r k)
      (C * (481 / 19) * D) := by
  choose l m u c d σ hb hc hg using fun n => ht _ _ (hp n)
  have hdiff (n : ℤ) : DifferentiableAt ℝ (OnPath (edge F) p n) (coords (p n) (a n)) := by
    obtain ⟨_, hv, _⟩ := hg n _ (ha.1 n)
    exact hv.differentiableAt
  apply physical_inverse_bounds ha (fun n => (weight_pos _ _ n).le) hC₀ hD₀ hC hD hdiff
  exact inverse_certificate_weight
    (tests_of_enclosures hb hg (z := fun n => coords (p n) (a n)) ha.1) hr hr' k

theorem inverse (hp : Itinerary.Path p) (ha : SectionOrbit F p a)
    {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 4 * (19/2000)) (k : ℤ) :
    HasInverse (fun n => fderiv ℝ (F (p n)) (a n)) (weight r k)
      (frameCost * (481 / 19) * frameCost) :=
  ht.inverse_with_frame_bounds frameCost_nonneg frameCost_nonneg frame_bound
    frame_symm_bound hp ha hr hr' k

/-- The two independent frame bounds give a uniform numerical norm
estimate on every admissible weight, including weight one. -/
theorem inverse_2224 (hp : Itinerary.Path p) (ha : SectionOrbit F p a)
    {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 4 * (19/2000)) (k : ℤ) :
    HasInverse (fun n => fderiv ℝ (F (p n)) (a n)) (weight r k)
      2224 := by
  rw [show (2224 : ℝ) = 19/20 * (481/19) * (44480/481) by norm_num]
  exact ht.inverse_with_frame_bounds (by norm_num) (by norm_num) frame_norm
    inverse_frame_norm hp ha hr hr' k

theorem unweighted (hp : Itinerary.Path p) (ha : SectionOrbit F p a) :
    HasInverse (fun n => fderiv ℝ (F (p n)) (a n)) (fun _ => 1)
      (frameCost * (481 / 19) * frameCost) := by
  simpa only [weight_zero] using ht.inverse hp ha (r := 0) le_rfl (by norm_num) 0

theorem kernel (hp : Itinerary.Path p) (ha : SectionOrbit F p a) :
    Hyperbolic.TrivialKernel (linear F p a) :=
  (ht.unweighted hp ha).kernel

theorem onto (hp : Itinerary.Path p) (ha : SectionOrbit F p a) :
    Hyperbolic.Surjective (linear F p a) :=
  (ht.unweighted hp ha).onto

theorem impulse (hp : Itinerary.Path p) (ha : SectionOrbit F p a) (k : ℤ) :
    Hyperbolic.ImpulseBound (linear F p a) k (frameCost * (481 / 19) * frameCost) (19/2000) :=
  (ht.unweighted hp ha).impulse (r := 19/2000) (by norm_num)
    (ht.inverse hp ha (by norm_num) (by norm_num)) k

theorem linear_periodic (hp : Itinerary.Path p) (ha : SectionOrbit F p a)
    {k : ℤ} (hk : Function.Periodic p k) : Function.Periodic (linear F p a) k := by
  intro n
  rw [linear, linear, hk n, ht.periodic hp ha hk n]

variable (hd : ConservesArea F)
include hd

/-- Stable and unstable traces of bounded half-line variations are
complementary lines at every hit of any admissible path. -/
theorem splitting (hp : Itinerary.Path p) (ha : SectionOrbit F p a) (k : ℤ) :
    Hyperbolic.Splitting (linear F p a) k :=
  (ht.onto hp ha).splitting (fun n => hd _ _ (ha.inBox n)) k

theorem angle (hp : Itinerary.Path p) (ha : SectionOrbit F p a) {k : ℤ} {s u : Plane}
    (hs : Hyperbolic.Forward (linear F p a) k s)
    (hu : Hyperbolic.Backward (linear F p a) k u) :
    ‖s‖ * ‖u‖ ≤ (frameCost * (481 / 19) * frameCost) * |Hyperbolic.wedge s u| :=
  (ht.impulse hp ha k).angle (fun n => hd _ _ (ha.inBox n)) (ht.onto hp ha) hs hu

/-- A periodic physical section trajectory is a saddle, with reciprocal
real multipliers and a symplectically normalized eigenbasis. -/
theorem saddle (hp : Itinerary.Path p) (ha : SectionOrbit F p a)
    {k : ℕ} (hkpos : 0 < k) (hk : Function.Periodic p (k : ℤ)) :
    Hyperbolic.Saddle (Hyperbolic.advance (linear F p a) k) :=
  Hyperbolic.periodic_saddle (fun n => hd _ _ (ha.inBox n)) (ht.kernel hp ha)
    hkpos (ht.linear_periodic hp ha hk)

/-- Taking further turns to restore the original physical signs
retains the same saddle type. -/
theorem saddle_iterate (hp : Itinerary.Path p) (ha : SectionOrbit F p a)
    {k r : ℕ} (hkpos : 0 < k) (hk : Function.Periodic p (k : ℤ)) (hr : 0 < r) :
    Hyperbolic.Saddle (Hyperbolic.advance (linear F p a) k)^[r] :=
  (ht.saddle hd hp ha hkpos hk).iterate
    (Hyperbolic.area_advance (fun n => hd _ _ (ha.inBox n)) k) hr

end Tested

theorem area_of_jacobian {f : Plane → Plane} {z : Plane}
    (hdet : (Modal.planarJacobian f z).det = 1) :
    Hyperbolic.Area (fderiv ℝ f z) := by
  have he : (Rows.ofMaps (fun _ => fderiv ℝ f z) (fun _ => 0)).act 0 =
      (fderiv ℝ f z : Plane → Plane) :=
    funext (Rows.act_ofMaps _ _ _)
  rw [← he]
  exact Hyperbolic.area_of_det (by
    rw [Modal.planarJacobian, Matrix.det_fin_two] at hdet
    exact hdet)

theorem area {h : Nearby.Freq} (hh : ∀ j, 0 < h j) :
    ConservesArea (Nearby.returnMap h) :=
  fun _ _ hz => area_of_jacobian (Nearby.returnMap_det_one (hh 0) (hh 1).ne' hz)

theorem nominal_area : ConservesArea Physical.returnMap :=
  fun _ _ hz => area_of_jacobian (Physical.returnMap_det_one hz)

theorem nominal (hr : ∀ i, Table.RawBounds i (raw i)) : Tested Physical.returnMap := by
  intro i j he
  rw [edge_eq_G]
  exact ⟨_, _, _, _, _, _, Table.mixed_bounds he, Table.mixed_centre he (hr i),
    Table.mixed_encloses he (hr i)⟩

theorem positive_frequencies :
    ∀ᶠ h : Nearby.Freq in 𝓝 Physical.frequencies, ∀ j, 0 < h j := by
  apply eventually_all.mpr
  intro j
  have h : 0 < Physical.frequencies j := by fin_cases j <;> norm_num [Physical.frequencies]
  exact (continuous_apply j).continuousAt.tendsto.eventually_const_lt h

theorem chart_smooth (i : Node) : ContDiff ℝ ∞ (chart i) :=
  contDiff_const.add (frame i).contDiff

theorem coords_smooth (i : Node) : ContDiff ℝ ∞ (coords i) :=
  (frame i).symm.contDiff.comp (contDiff_id.sub contDiff_const)

theorem edge_smooth {h : Nearby.Freq} (hh : 0 < h 0) (i j : Node)
    {z : Plane} (hz : ‖z‖ ≤ Section.radius) :
    ContDiffAt ℝ ∞ (fun w : Nearby.Freq × Plane => edge (Nearby.returnMap w.1) i j w.2)
      (h,z) := by
  have hs := Nearby.returnMap_smooth hh (chart_inBox (i := i) hz)
  have hi : ContDiffAt ℝ ∞ (fun w : Nearby.Freq × Plane => (w.1, chart i w.2)) (h,z) :=
    (contDiff_fst.prodMk ((chart_smooth i).comp contDiff_snd)).contDiffAt
  exact (coords_smooth j).contDiffAt.comp _
    (hs.comp (f := fun w : Nearby.Freq × Plane => (w.1, chart i w.2)) (h,z) hi)

theorem edge_derivative_smooth {h : Nearby.Freq} (hh : 0 < h 0) (i j : Node)
    {z : Plane} (hz : ‖z‖ ≤ Section.radius) :
    ContDiffAt ℝ ∞ (fun w : Nearby.Freq × Plane =>
      fderiv ℝ (edge (Nearby.returnMap w.1) i j) w.2) (h,z) := by
  refine ContDiffAt.fderiv (n := ∞)
    (f := fun w : Nearby.Freq × Plane => edge (Nearby.returnMap w.1) i j)
    (g := Prod.snd) ?_ contDiffAt_snd (by simp)
  exact (edge_smooth hh i j hz).comp
    (f := fun u : (Nearby.Freq × Plane) × Plane => (u.1.1, u.2))
    ((h,z),z) (contDiffAt_fst.fst.prodMk contDiffAt_snd)

set_option maxRecDepth 4096 in
/-- Uniform persistence at every tested frequency. The rate and signed
inverse scales can be held fixed over a common neighborhood of all edges. -/
theorem Tested.uniform_transfer {h₀ : Nearby.Freq} (ht : Tested (Nearby.returnMap h₀))
    (hp : 0 < h₀ 0) :
    ∃ τ, 0 < τ ∧ τ < Table.rate ∧ ∃ s : Node → Node → ℝ,
      ∀ᶠ h in 𝓝 h₀,
        Tested (Nearby.returnMap h) ∧ ∀ i j, Follows i j →
          Valid Section.radius τ (edge (Nearby.returnMap h) i j) (s i j) := by
  let E := {ij : Node × Node // Follows ij.1 ij.2}
  let f (e : E) (h : Nearby.Freq) := edge (Nearby.returnMap h) e.val.1 e.val.2
  choose l m b c d σ hb₀ he₀ hg₀ using fun e : E => ht _ _ e.property
  have hc (e : E) : ContinuousAt (fun h => f e h 0) h₀ := by
    have hd := edge_smooth hp e.val.1 e.val.2 (z := 0) (by simpa using Section.radius_pos.le)
    exact hd.continuousAt.comp (f := fun h : Nearby.Freq => (h, (0 : Plane)))
      (continuous_id.prodMk continuous_const).continuousAt
  have hd (e : E) (z : Plane) (hz : ‖z‖ ≤ Section.radius) :
      ContinuousAt (fun w : Nearby.Freq × Plane => fderiv ℝ (f e w.1) w.2)
        (h₀,z) :=
    (edge_derivative_smooth hp _ _ hz).continuousAt
  obtain ⟨τ, hτ, hτ', δ, _, hb, he⟩ := Mixed.finite_persistence
    (F := f) (p₀ := h₀) (γ := Table.rate) (by norm_num [Table.rate])
    hb₀ he₀ hg₀ hc hd
  let s (i j : Node) := if h : Follows i j then
    σ ⟨(i,j),h⟩ / (m ⟨(i,j),h⟩ + δ ⟨(i,j),h⟩) else 0
  refine ⟨τ, hτ, hτ', s, ?_⟩
  filter_upwards [he] with h hh
  constructor
  · intro i j hij
    let e : E := ⟨(i,j),hij⟩
    obtain ⟨hcentre, hbounds⟩ := hh e
    refine ⟨_, _, _, _, _, _, ?_, ?_, hbounds⟩
    · exact { hb e with
        rate_nonneg := hτ.le.trans hτ'.le
        rate_lt := by norm_num [Table.rate]
        first := (hb e).first.trans hτ'
        second := (hb e).second.trans hτ' }
    · exact ⟨hcentre.first.trans hτ', hcentre.second.trans hτ'⟩
  · intro i j hij
    let e : E := ⟨(i,j),hij⟩
    unfold s
    rw [dite_eq_left hij]
    exact valid_of_bounds (hb e) (hh e).2 (hh e).1

theorem Tested.eventually {h : Nearby.Freq} (ht : Tested (Nearby.returnMap h))
    (hh : 0 < h 0) : ∀ᶠ k in 𝓝 h, Tested (Nearby.returnMap k) := by
  obtain ⟨_, _, _, _, he⟩ := ht.uniform_transfer hh
  exact he.mono fun _ hk => hk.1

/-- The finite family of strict scalar inequalities provides a fixed
contraction rate below 231/250 and a single graph of scales throughout a
neighbourhood of the nominal frequencies. -/
theorem uniform_transfer (hr : ∀ i, Table.RawBounds i (raw i)) :
    ∃ τ, 0 < τ ∧ τ < Table.rate ∧ ∃ s : Node → Node → ℝ,
      ∀ᶠ h in 𝓝 Physical.frequencies,
        Tested (Nearby.returnMap h) ∧ ∀ i j, Follows i j →
          Valid Section.radius τ (edge (Nearby.returnMap h) i j) (s i j) := by
  have ht : Tested (Nearby.returnMap Physical.frequencies) := by
    rw [Nearby.returnMap_nominal]
    exact nominal hr
  exact ht.uniform_transfer zero_lt_one

theorem transfer (hr : ∀ i, Table.RawBounds i (raw i)) :
    ∀ᶠ h in 𝓝 Physical.frequencies,
      Tested (Nearby.returnMap h) ∧ ConservesArea (Nearby.returnMap h) ∧ ∀ j, 0 < h j := by
  obtain ⟨_, _, _, _, hu⟩ := uniform_transfer hr
  filter_upwards [hu, positive_frequencies] with h hh hpos
  exact ⟨hh.1, area hpos, hpos⟩

section Shadow

variable {H : SectionMap} {δ : ℝ}

private theorem scale_le_one {G : Plane → Plane} {s R γ : ℝ}
    (hv : Valid R γ G s) : |s| ≤ 1 := by
  have hz : ‖(0 : Plane)‖ ≤ R := by simpa using hv.radius.le
  have hr : ‖(R, (0 : ℝ))‖ = R := by
    rw [Prod.norm_def, Real.norm_eq_abs, abs_of_pos hv.radius, norm_zero, max_eq_left hv.radius.le]
  have hd := hv.lipschitz _ _ _ _ hz hr.le hz hz
  rw [Prod.dist_eq, dist_self, dist_zero_right, hr, max_eq_right hv.radius.le] at hd
  have hfst := (max_le_iff.mp hd).1
  rw [Real.dist_eq] at hfst
  have he : (Mixed.update G s 0 (R, 0)).1 - (Mixed.update G s 0 0).1 =
      s * R := by
    simp only [Mixed.update, Prod.fst_zero]
    ring
  rw [he, abs_mul, abs_of_pos hv.radius] at hfst
  exact ((mul_le_mul_iff_left₀ hv.radius).mp hfst).trans hv.rate_lt.le

private theorem update_dist {g g' : Plane → Plane} {s : ℝ}
    (hs : |s| ≤ 1) (z z' : Plane) :
    dist (Mixed.update g s z z') (Mixed.update g' s z z') ≤ dist (g z) (g' z) := by
  rw [Prod.dist_eq, Prod.dist_eq]
  refine max_le_max ?_ le_rfl
  rw [Real.dist_eq, Real.dist_eq]
  have he : (Mixed.update g s z z').1 - (Mixed.update g' s z z').1 =
      -(s * ((g z).1 - (g' z).1)) := by
    simp only [Mixed.update]
    ring
  rw [he, abs_neg, abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) hs

/-- Dependence of the bilateral fixed point on a change of all the edge
maps. A residual estimate only along the second orbit is sufficient. -/
theorem orbit_perturb {R γ : ℝ} {g g' : ℤ → Plane → Plane} {s : ℤ → ℝ}
    (hv : ∀ n, Valid R γ (g n) (s n))
    (ha : IsOrbit R g a) (hb : IsOrbit R g' b)
    (hpert : ∀ n, dist (g n (b n)) (g' n (b n)) ≤ δ) (n : ℤ) :
    dist (a n) (b n) ≤ δ / (1 - γ) := by
  let d (j : ℤ) := dist (a j) (b j)
  let M := sSup (Set.range d)
  have hbound : BddAbove (Set.range d) := by
    refine ⟨2 * R, ?_⟩
    rintro _ ⟨j, rfl⟩
    exact ha.1.dist_le hb.1 j
  have hle (j : ℤ) : dist (a j) (b j) ≤ M := le_csSup hbound (Set.mem_range_self j)
  have hT (j : ℤ) : dist (sweep g s a j) (sweep g s b j) ≤ γ * M :=
    sweep_dist_le hv ha.1 hb.1 j (fun _ _ _ => rfl) (fun k _ _ => hle k)
  have hrow (j : ℤ) : dist (row g s b j) (row g' s b j) ≤ δ :=
    (update_dist (scale_le_one (hv j)) _ _).trans (hpert j)
  have hT' (j : ℤ) : dist (sweep g s b j) (sweep g' s b j) ≤ δ := by
    simp only [Prod.dist_eq, max_le_iff] at hrow
    rw [Prod.dist_eq]
    exact max_le (hrow j).1 (hrow (j-1)).2
  have hM : M ≤ γ * M + δ := by
    apply csSup_le (Set.range_nonempty d)
    rintro _ ⟨j, rfl⟩
    have htri := (dist_triangle (sweep g s a j) (sweep g s b j) (sweep g' s b j)).trans
      (add_le_add (hT j) (hT' j))
    rwa [ha.sweep_eq s, hb.sweep_eq s] at htri
  apply (hle n).trans
  rw [le_div_iff₀ (sub_pos.mpr (hv 0).rate_lt)]
  linarith only [hM]

theorem Tested.shadow_frame (ht : Tested F) (hp : Itinerary.Path p) (ha : SectionOrbit F p a)
    (hb : SectionOrbit H p b)
    (hpert : ∀ i j, Follows i j → ∀ z, ‖z‖ ≤ Section.radius →
      dist (edge F i j z) (edge H i j z) ≤ δ) (n : ℤ) :
    dist (coords (p n) (a n)) (coords (p n) (b n)) ≤ δ / (1 - Table.rate) := by
  obtain ⟨_, hv⟩ := ht.valid
  exact orbit_perturb (path_valid hv hp) ha.toFrame hb.toFrame
    (fun k => hpert _ _ (hp k) _ (hb.1 k)) n

theorem Tested.shadow (ht : Tested F) (hp : Itinerary.Path p) (ha : SectionOrbit F p a)
    (hb : SectionOrbit H p b)
    (hpert : ∀ i j, Follows i j → ∀ z, ‖z‖ ≤ Section.radius →
      dist (edge F i j z) (edge H i j z) ≤ δ) (n : ℤ) :
    dist (a n) (b n) ≤ frameCost * (δ / (1 - Table.rate)) :=
  (dist_coords_bound (p n) _ _).trans
    (mul_le_mul_of_nonneg_left (ht.shadow_frame hp ha hb hpert n) frameCost_nonneg)

end Shadow

section Margin

private theorem compact_margin {X Y : Type*} [PseudoMetricSpace X] [NormedAddCommGroup Y]
    {R γ : ℝ} {u : X → Y} {K : Set X} (hK : IsCompact K) (hne : K.Nonempty)
    (hγ : 0 ≤ γ) (hc : ∀ x ∈ K, ∀ y ∈ K, dist (u x) (u y) ≤ γ * dist x y)
    (hi : ∀ x ∈ K, ‖u x‖ < R) :
    ∃ η : ℝ, 0 < η ∧ ∀ z ∈ K, ‖u z‖ ≤ R - η := by
  have hl : LipschitzOnWith ⟨γ, hγ⟩ u K := LipschitzOnWith.of_dist_le_mul hc
  obtain ⟨w, hw, hmax⟩ := hK.exists_isMaxOn hne hl.continuousOn.norm
  refine ⟨R - ‖u w‖, sub_pos.mpr (hi w hw), ?_⟩
  intro z hz
  rw [sub_sub_cancel]
  exact hmax hz

private theorem one_edge_margin {R γ s : ℝ} {g : Plane → Plane} (h : Valid R γ g s) :
    ∃ η : ℝ, 0 < η ∧ ∀ z z', ‖z‖ ≤ R → ‖z'‖ ≤ R → ‖Mixed.update g s z z'‖ ≤ R - η := by
  let K := Metric.closedBall (0 : Plane × Plane) R
  let u (z : Plane × Plane) := Mixed.update g s z.1 z.2
  have hm (z : Plane × Plane) : z ∈ K ↔ ‖z.1‖ ≤ R ∧ ‖z.2‖ ≤ R := by
    rw [show K = Metric.closedBall (0 : Plane × Plane) R from rfl,
      mem_closedBall_zero_iff, Prod.norm_def, max_le_iff]
  have hc (z : Plane × Plane) (hz : z ∈ K) (w : Plane × Plane) (hw : w ∈ K) :
      dist (u z) (u w) ≤ γ * dist z w := by
    rw [Prod.dist_eq (x := z)]
    exact h.lipschitz z.1 z.2 w.1 w.2 ((hm z).mp hz).1 ((hm z).mp hz).2
      ((hm w).mp hw).1 ((hm w).mp hw).2
  have hi (z : Plane × Plane) (hz : z ∈ K) : ‖u z‖ < R :=
    h.inside z.1 z.2 ((hm z).mp hz).1 ((hm z).mp hz).2
  have hne : K.Nonempty := ⟨0, mem_closedBall_zero_iff.mpr (by simpa using h.radius.le)⟩
  obtain ⟨η, hη, he⟩ := compact_margin (isCompact_closedBall _ _) hne h.rate_nonneg hc hi
  exact ⟨η, hη, fun z z' hz hz' => he (z,z') ((hm (z,z')).mpr ⟨hz,hz'⟩)⟩

private theorem orbit_margin {R η : ℝ} {g : ℤ → Plane → Plane} {s : ℤ → ℝ}
    (ha : IsOrbit R g a) (hu : ∀ j, ‖row g s a j‖ ≤ R - η) (n : ℤ) :
    ‖a n‖ ≤ R - η := by
  have hh := hu n
  have hl := hu (n-1)
  rw [Prod.norm_def, max_le_iff] at hh hl
  rw [← ha.sweep_eq s, Prod.norm_def, max_le_iff]
  exact ⟨hh.1, hl.2⟩

/-- A single positive interior margin works for all itineraries, including
periods with arbitrarily many switches. -/
theorem Tested.interior (ht : Tested F) :
    ∃ η : ℝ, 0 < η ∧ ∀ {p : ℤ → Node} {a : ℤ → Plane}, Itinerary.Path p →
      SectionOrbit F p a → ∀ n, ‖coords (p n) (a n)‖ ≤ Section.radius - η := by
  obtain ⟨s, hs⟩ := ht.valid
  let E := {ij : Node × Node // Follows ij.1 ij.2}
  choose ε hε hm using fun e : E => one_edge_margin (hs _ _ e.property)
  have hsmall : ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ e, η < ε e :=
    eventually_all.mpr fun e => (gt_mem_nhds (hε e)).filter_mono nhdsWithin_le_nhds
  obtain ⟨η, hη, hη'⟩ := (eventually_mem_nhdsWithin.and hsmall).exists
  refine ⟨η, hη, ?_⟩
  intro p a hp ha n
  let z (j : ℤ) := coords (p j) (a j)
  let t := OnPath s p
  have hu (j : ℤ) : ‖row (OnPath (edge F) p) t z j‖ ≤ Section.radius - η := by
    let e : E := ⟨(p j, p (j+1)), hp j⟩
    exact (hm e _ _ (ha.1 j) (ha.1 (j+1))).trans
      (sub_le_sub_left (hη' e).le _)
  exact orbit_margin ha.toFrame hu n

set_option maxRecDepth 4096 in
/-- Uniform continuity in the frequencies on all closed frame rectangles.
Only smoothness at the nominal family is used. -/
theorem edge_close {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ h in 𝓝 Physical.frequencies, ∀ i j, ∀ z : Plane, ‖z‖ ≤ Section.radius →
      dist (edge Physical.returnMap i j z) (edge (Nearby.returnMap h) i j z) ≤ ε := by
  apply eventually_all.mpr
  intro i
  apply eventually_all.mpr
  intro j
  let P (h : Nearby.Freq) (z : Plane) :=
    dist (edge Physical.returnMap i j z) (edge (Nearby.returnMap h) i j z) ≤ ε
  let K := Metric.closedBall (0 : Plane) Section.radius
  have hs (z : Plane) (hz : z ∈ K) :
      ∀ᶠ w : Nearby.Freq × Plane in 𝓝 (Physical.frequencies,z), P w.1 w.2 := by
    have ht := (edge_smooth (h := Physical.frequencies) zero_lt_one i j
      (mem_closedBall_zero_iff.mp hz)).continuousAt
    have hc : ContinuousAt (fun w : Nearby.Freq × Plane => edge Physical.returnMap i j w.2)
        (Physical.frequencies,z) := by
      exact ht.comp (x := (Physical.frequencies,z))
        (f := fun w : Nearby.Freq × Plane => (Physical.frequencies,w.2))
        (continuous_const.prodMk continuous_snd).continuousAt
    have hl : Tendsto (fun w : Nearby.Freq × Plane => dist (edge Physical.returnMap i j w.2)
        (edge (Nearby.returnMap w.1) i j w.2)) (𝓝 (Physical.frequencies,z)) (𝓝 0) := by
      simpa only [Nearby.returnMap_nominal, dist_self] using hc.tendsto.dist ht.tendsto
    exact (hl.eventually_lt_const hε).mono (fun _ hw => hw.le)
  filter_upwards [(isCompact_closedBall _ _).eventually_forall_of_forall_eventually
    (P := P) hs] with h hv
  exact fun z hz => hv z (mem_closedBall_zero_iff.mpr hz)

/-- The estimate holds simultaneously for every fixed hit of every path
and every pair of local orbits having those labels. -/
theorem uniform_shadow_frame (hr : ∀ i, Table.RawBounds i (raw i))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ h in 𝓝 Physical.frequencies, ∀ {p : ℤ → Node} {a b : ℤ → Plane},
      Itinerary.Path p → SectionOrbit Physical.returnMap p a →
      SectionOrbit (Nearby.returnMap h) p b → ∀ n,
      dist (coords (p n) (a n)) (coords (p n) (b n)) ≤ ε := by
  have hrate : 0 < 1 - Table.rate := by norm_num [Table.rate]
  filter_upwards [edge_close (mul_pos hε hrate)] with h hh
  intro p a b hp ha hb n
  have he := (nominal hr).shadow_frame hp ha hb (fun i j _ => hh i j) n
  rwa [mul_div_cancel_right₀ _ hrate.ne'] at he

theorem uniform_shadow (hr : ∀ i, Table.RawBounds i (raw i))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ h in 𝓝 Physical.frequencies, ∀ {p : ℤ → Node} {a b : ℤ → Plane},
      Itinerary.Path p → SectionOrbit Physical.returnMap p a →
      SectionOrbit (Nearby.returnMap h) p b → ∀ n, dist (a n) (b n) ≤ ε := by
  have hf : 0 < 1 + frameCost := add_pos_of_pos_of_nonneg zero_lt_one frameCost_nonneg
  filter_upwards [uniform_shadow_frame hr (div_pos hε hf)] with h hh
  intro p a b hp ha hb n
  apply (dist_coords_bound (p n) (a n) (b n)).trans
  have hl := hh hp ha hb n
  calc
    _ ≤ (1 + frameCost) * (ε / (1 + frameCost)) :=
      mul_le_mul (le_add_of_nonneg_left zero_le_one) hl dist_nonneg hf.le
    _ = ε := mul_div_cancel₀ ε hf.ne'

theorem uniform_interior (hr : ∀ i, Table.RawBounds i (raw i)) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ h in 𝓝 Physical.frequencies, ∀ {p : ℤ → Node} {a : ℤ → Plane},
      Itinerary.Path p → SectionOrbit (Nearby.returnMap h) p a →
      ∀ n, ‖coords (p n) (a n)‖ ≤ Section.radius - η := by
  obtain ⟨η, hη, hm⟩ := (nominal hr).interior
  refine ⟨η/2, half_pos hη, ?_⟩
  filter_upwards [uniform_shadow_frame hr (half_pos hη)] with h hh
  intro p a hp ha n
  obtain ⟨b, hb, _⟩ := (nominal hr).unique hp
  have hc := hh hp hb ha n
  have htri := dist_triangle 0 (coords (p n) (b n)) (coords (p n) (a n))
  rw [dist_zero_left, dist_zero_left] at htri
  have hbound := hm hp hb n
  linarith only [hc, htri, hbound]

end Margin

section Return

/-- Composition of elementary signed returns along the first `k` transitions. -/
def segment (F : SectionMap) (p : ℤ → Node) : ℕ → Plane → Plane
  | 0 => id
  | k + 1 => F (p k) ∘ segment F p k

theorem segment_orbit (ha : SectionOrbit F p a) (k : ℕ) : segment F p k (a 0) = a k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [segment, Function.comp_apply, ih, Nat.cast_succ, ha.2]

theorem Tested.differentiableAt (ht : Tested F) (hp : Itinerary.Path p)
    (ha : SectionOrbit F p a) (n : ℤ) : DifferentiableAt ℝ (F (p n)) (a n) := by
  obtain ⟨_, _, _, _, _, _, _, _, h⟩ := ht _ _ (hp n)
  obtain ⟨_, hA, _⟩ := h _ (ha.1 n)
  have hd := (derivative_conjugacy (F := F) (i := p n) (j := p (n+1))
    (z := coords (p n) (a n)) hA.differentiableAt).1
  rwa [chart_coords] at hd

theorem Tested.segment_derivative (ht : Tested F) (hp : Itinerary.Path p)
    (ha : SectionOrbit F p a) (k : ℕ) :
    DifferentiableAt ℝ (segment F p k) (a 0) ∧
    (fderiv ℝ (segment F p k) (a 0) : Plane → Plane) =
      Hyperbolic.advance (linear F p a) k := by
  induction k with
  | zero =>
    refine ⟨differentiableAt_id, ?_⟩
    rw [segment, (hasFDerivAt_id _).fderiv]
    rfl
  | succ k ih =>
    have hf : DifferentiableAt ℝ (F (p k)) (segment F p k (a 0)) := by
      rw [segment_orbit ha]
      exact ht.differentiableAt hp ha k
    rw [segment]
    refine ⟨hf.comp _ ih.1, ?_⟩
    rw [fderiv_comp _ hf ih.1, segment_orbit ha]
    funext u
    rw [ContinuousLinearMap.comp_apply, Hyperbolic.advance, Function.comp_apply, ← ih.2]
    rfl

theorem Tested.return_saddle (ht : Tested F) (hd : ConservesArea F) (hp : Itinerary.Path p)
    (ha : SectionOrbit F p a) {k : ℕ} (hkpos : 0 < k) (hk : Function.Periodic p (k : ℤ)) :
    segment F p k (a 0) = a 0 ∧ DifferentiableAt ℝ (segment F p k) (a 0) ∧
    Hyperbolic.Saddle (fderiv ℝ (segment F p k) (a 0)) := by
  obtain ⟨hder, he⟩ := ht.segment_derivative hp ha k
  refine ⟨?_, hder, ?_⟩
  · rw [segment_orbit ha]
    simpa only [zero_add] using ht.periodic hp ha hk 0
  · rw [he]
    exact ht.saddle hd hp ha hkpos hk

end Return

end Kirchhoff.Planar
