module

public import Kirchhoff.Certificate.EventDiff
public import Kirchhoff.Certificate.PhysicalBox
public import Kirchhoff.Certificate.WordIntegrals
public import Kirchhoff.Certificate.Marker
public import Kirchhoff.Dynamics.LinearInverse
public import Kirchhoff.Dynamics.Itinerary

@[expose] public section

/-!
# Symbolic dynamics on the certified section

A signed two-mode section map acts in physical `(y,v)` coordinates. The
source and receiving frames are kept separate. Conjugating the difference
equation transfers the bounded inverse from frame coordinates to physical
coordinates with a constant independent of the itinerary.
-/

noncomputable section

namespace Kirchhoff.Certificate.Symbolic

open Itinerary Bilateral

abbrev Plane := ℝ × ℝ
abbrev SectionMap := Node → Plane → Plane

/-- Linear part of the chart of an individual rectangle. -/
def frame (i : Node) : Plane ≃L[ℝ] Plane :=
  Event.frameEquiv (input i) (Section.det_pos i).ne'

/-- From frame coordinates to physical section coordinates. -/
def chart (i : Node) (z : Plane) : Plane :=
  Section.center i + frame i z

/-- The inverse affine chart, defined on the whole section plane. -/
def coords (i : Node) (a : Plane) : Plane :=
  (frame i).symm (a - Section.center i)

@[simp] theorem chart_coords (i : Node) (a : Plane) : chart i (coords i a) = a := by
  simp [chart, coords]

@[simp] theorem coords_chart (i : Node) (z : Plane) : coords i (chart i z) = z := by
  simp [chart, coords]

theorem chart_injective (i : Node) : Function.Injective (chart i) :=
  Function.LeftInverse.injective (coords_chart i)

theorem chart_point (i : Node) (z : Plane) : chart i z = Section.point i z.1 z.2 := rfl

theorem chart_inBox {i : Node} {z : Plane} (hz : ‖z‖ ≤ Section.radius) :
    Section.InBox i true (chart i z).1 (chart i z).2 := by
  have he : |z.1| ≤ Section.radius ∧ |z.2| ≤ Section.radius := by
    simpa [Prod.norm_def, Real.norm_eq_abs] using hz
  exact Section.point_inBox i he.1 he.2

theorem chart_derivative (i : Node) (z : Plane) :
    HasFDerivAt (chart i) (frame i).toContinuousLinearMap z :=
  (frame i).toContinuousLinearMap.hasFDerivAt.const_add (Section.center i)

theorem coords_derivative (i : Node) (a : Plane) :
    HasFDerivAt (coords i) (frame i).symm.toContinuousLinearMap a :=
  (frame i).symm.toContinuousLinearMap.hasFDerivAt.comp a
    ((hasFDerivAt_id (𝕜 := ℝ) a).sub_const (Section.center i))

/-- The map for an edge in local coordinates. -/
def edge (F : SectionMap) (i j : Node) (z : Plane) : Plane :=
  coords j (F i (chart i z))

theorem edge_recovers (F : SectionMap) (i j : Node) (z : Plane) :
    chart j (edge F i j z) = F i (chart i z) :=
  chart_coords _ _

theorem edge_eq_iff (F : SectionMap) (i j : Node) (z w : Plane) :
    edge F i j z = w ↔ F i (chart i z) = chart j w := by
  rw [← (chart_injective j).eq_iff, edge_recovers]

/-- Directional conjugacy in physical variables, including the fact that
the map is differentiable there. -/
theorem derivative_conjugacy {F : SectionMap} {i j : Node} {z : Plane}
    (hd : DifferentiableAt ℝ (edge F i j) z) :
    DifferentiableAt ℝ (F i) (chart i z) ∧ ∀ u,
      frame j (fderiv ℝ (edge F i j) z u) =
      fderiv ℝ (F i) (chart i z) (frame i u) := by
  have h₁ := coords_derivative i (chart i z)
  have h₂ := hd.hasFDerivAt
  have h₃ := chart_derivative j (edge F i j z)
  have hc : HasFDerivAt ((chart j ∘ edge F i j) ∘ coords i)
      (((frame j).toContinuousLinearMap.comp (fderiv ℝ (edge F i j) z)).comp
        (frame i).symm.toContinuousLinearMap) (chart i z) := by
    apply HasFDerivAt.comp _ _ h₁
    rw [coords_chart]
    exact h₃.comp z h₂
  have he : ((chart j ∘ edge F i j) ∘ coords i) = F i := by
    ext a <;> simp only [Function.comp_apply, edge_recovers, chart_coords]
  rw [he] at hc
  refine ⟨hc.differentiableAt, fun u => ?_⟩
  rw [hc.fderiv]
  simp

/-- The same section point may lie in more than one rectangle, so the label
sequence is part of the local uniqueness assertion. -/
def SectionOrbit (F : SectionMap) (p : ℤ → Node) (a : ℤ → Plane) : Prop :=
  (∀ n, ‖coords (p n) (a n)‖ ≤ Section.radius) ∧
    ∀ n, a (n + 1) = F (p n) (a n)

section Orbits

variable {F : SectionMap} {p q : ℤ → Node} {a b : ℤ → Plane}
  {γ : ℝ} {s : Node → Node → ℝ}

theorem SectionOrbit.toFrame (ha : SectionOrbit F p a) :
    IsOrbit Section.radius (OnPath (edge F) p) (fun n => coords (p n) (a n)) := by
  refine ⟨ha.1, fun n => ?_⟩
  simp only [OnPath, edge, chart_coords, ha.2 n]

theorem fromFrame {z : ℤ → Plane} (hz : IsOrbit Section.radius (OnPath (edge F) p) z) :
    SectionOrbit F p (fun n => chart (p n) (z n)) := by
  constructor
  · intro n
    simpa only [coords_chart] using hz.1 n
  · intro n
    dsimp only
    rw [hz.2 n]
    exact edge_recovers _ _ _ _

theorem SectionOrbit.inBox (ha : SectionOrbit F p a) (n : ℤ) :
    Section.InBox (p n) true (a n).1 (a n).2 := by
  simpa only [chart_coords] using chart_inBox (i := p n) (ha.1 n)

theorem SectionOrbit.marker (ha : SectionOrbit F p a) (n : ℤ) :
    |(a n).1| < 1 / 10 ↔ (p n).val = 46 :=
  (ha.inBox n).marker

theorem SectionOrbit.nonzero (ha : SectionOrbit F p a) (n : ℤ) :
    0 < Section.x (a n).1 (a n).2 ∧ (1 / 10 : ℝ) ^ 2 < (a n).1 ^ 2 + (a n).2 ^ 2 :=
  ⟨(ha.inBox n).x_pos, (ha.inBox n).high_pair⟩

theorem SectionOrbit.shift (ha : SectionOrbit F p a) (k : ℤ) :
    SectionOrbit F (fun n => p (n + k)) (fun n => a (n + k)) := by
  refine ⟨fun n => ha.1 (n + k), fun n => ?_⟩
  dsimp only
  rw [show n + 1 + k = n + k + 1 by omega, ha.2]

variable (h : ∀ i j, Follows i j → Valid Section.radius γ (edge F i j) (s i j))
  (hp : Itinerary.Path p)
include h hp

theorem existsUnique_section :
    ∃! a, SectionOrbit F p a := by
  obtain ⟨z, hz, hu⟩ := existsUnique_path_orbit h hp
  refine ⟨_, fromFrame hz, fun b hb => ?_⟩
  rw [← hu _ hb.toFrame]
  funext n
  exact (chart_coords _ _).symm

set_option maxRecDepth 4096 in
theorem SectionOrbit.strict (ha : SectionOrbit F p a) (n : ℤ) :
    ‖coords (p n) (a n)‖ < Section.radius :=
  ha.toFrame.inside (path_valid h hp) n

theorem SectionOrbit.periodic (ha : SectionOrbit F p a)
    {k : ℤ} (hk : Function.Periodic p k) :
    Function.Periodic a k := by
  have hs := ha.shift k
  have ht : (fun n => p (n + k)) = p := funext hk
  rw [ht] at hs
  exact fun n => congrFun ((existsUnique_section h hp).unique hs ha) n

theorem SectionOrbit.locality (ha : SectionOrbit F p a) (hb : SectionOrbit F q b)
    (n : ℤ) (d : ℕ) (hag : ∀ j, n - d ≤ j → j ≤ n + d → p j = q j) :
    dist (coords (p n) (a n)) (coords (q n) (b n)) ≤ 2 * Section.radius * γ ^ d := by
  refine ha.toFrame.locality hb.toFrame (path_valid h hp) n d ?_
  intro j hj hj'
  unfold OnPath
  rw [hag j hj hj'.le, hag (j + 1) (by omega) (by omega)]

end Orbits

theorem sectionOrbit_iff {F : SectionMap} {p : ℤ → Node} {a : ℤ → Plane} :
    SectionOrbit F p a ↔
      IsOrbit Section.radius (OnPath (edge F) p) (fun n => coords (p n) (a n)) :=
  ⟨SectionOrbit.toFrame, fun hz => by simpa only [chart_coords] using fromFrame hz⟩

/-- The exact integer row sums of each source frame give a common
operator norm bound, sharper than mere inclusion in the axis-aligned box. -/
private theorem frame_rows : ∀ i : Node,
    20 * (|(input i).a| + |(input i).b|) ≤ 19 * frameDen ∧
    20 * (|(input i).c| + |(input i).d|) ≤ 19 * frameDen := by decide +kernel

private theorem frame_row {a b : ℤ} (h : 20 * (|a| + |b|) ≤ 19 * frameDen)
    (z : Plane) :
    |Section.frame a * z.1 + Section.frame b * z.2| ≤ (19 / 20) * ‖z‖ := by
  have h₁ : |Section.frame a| + |Section.frame b| ≤ 19 / 20 := by
    rw [Section.frame, Section.frame, abs_div, abs_div, abs_of_pos Section.frameDen_pos,
      ← add_div, div_le_div_iff₀ Section.frameDen_pos (by norm_num), mul_comm]
    exact_mod_cast h
  have hz : |z.1| ≤ ‖z‖ ∧ |z.2| ≤ ‖z‖ := by
    rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
    exact ⟨le_max_left _ _, le_max_right _ _⟩
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h₁ (norm_nonneg z))
  rw [add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left hz.1 (abs_nonneg _))
    (mul_le_mul_of_nonneg_left hz.2 (abs_nonneg _))

theorem frame_norm (i : Node) : ‖(frame i).toContinuousLinearMap‖ ≤ 19 / 20 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro z
  rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
  exact max_le (frame_row (frame_rows i).1 z) (frame_row (frame_rows i).2 z)

/-- Integer row sums of the adjugates. All determinants are positive.
The denominator 481 cancels the weighted inverse numerator. -/
private theorem adjugate_rows : ∀ i : Node,
    frameDen * (|(input i).d| + |(input i).b|) * 481 ≤ 44480 * (input i).det ∧
    frameDen * (|(input i).a| + |(input i).c|) * 481 ≤ 44480 * (input i).det := by
  decide +kernel

private theorem dual_row {a b Δ : ℤ} {x y M : ℝ} (hΔ : 0 < Δ)
    (h : frameDen * (|a| + |b|) * 481 ≤ 44480 * Δ)
    (hx : |x| ≤ M) (hy : |y| ≤ M) :
    |(frameDen : ℝ) * (a*x-b*y) / Δ| ≤ (44480 / 481) * M := by
  have ht : (0:ℝ) < Δ := by exact_mod_cast hΔ
  have hc : (frameDen:ℝ) * (|(a:ℝ)| + |(b:ℝ)|) / Δ ≤ 44480 / 481 := by
    rw [div_le_div_iff₀ ht (by norm_num)]
    exact_mod_cast h
  rw [abs_div, abs_mul, abs_of_pos ht, abs_of_pos Section.frameDen_pos]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hc ((abs_nonneg x).trans hx))
  rw [div_mul_eq_mul_div, mul_assoc]
  refine div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left ?_ Section.frameDen_pos.le) ht.le
  rw [sub_eq_add_neg]
  refine (abs_add_le _ _).trans ?_
  rw [abs_neg, abs_mul, abs_mul, add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left hx (abs_nonneg _))
    (mul_le_mul_of_nonneg_left hy (abs_nonneg _))

theorem inverse_frame_norm (i : Node) :
    ‖(frame i).symm.toContinuousLinearMap‖ ≤ 44480 / 481 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro z
  have hz : |z.1| ≤ ‖z‖ ∧ |z.2| ≤ ‖z‖ := by
    rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
    exact ⟨le_max_left _ _, le_max_right _ _⟩
  change ‖Event.project (input i) z‖ ≤ _
  rw [Event.project_apply, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
  exact max_le (dual_row (Section.det_pos i) (adjugate_rows i).1 hz.1 hz.2)
    (dual_row (Section.det_pos i) (adjugate_rows i).2 hz.2 hz.1)

/-- Transport the inverse along a physical trajectory using separate
bounds for the forward and inverse frames. -/
theorem physical_inverse_bounds {F : SectionMap} {p : ℤ → Node} {a : ℤ → Plane}
    {w : ℤ → ℝ} {K C C' : ℝ} (_ha : SectionOrbit F p a) (hw : ∀ n, 0 ≤ w n)
    (hC : 0 ≤ C) (hC' : 0 ≤ C') (hb : ∀ i, ‖(frame i).toContinuousLinearMap‖ ≤ C)
    (hb' : ∀ i, ‖(frame i).symm.toContinuousLinearMap‖ ≤ C')
    (hd : ∀ n, DifferentiableAt ℝ (OnPath (edge F) p n) (coords (p n) (a n)))
    (hi : HasInverse (fun n => fderiv ℝ (OnPath (edge F) p n) (coords (p n) (a n))) w K) :
    HasInverse (fun n => fderiv ℝ (F (p n)) (a n)) w (C * K * C') := by
  refine hi.changeFrameBounds hw (fun n => frame (p n)) hC hC' (fun n => hb (p n))
    (fun n => hb' (p n)) ?_
  intro n u
  have hdiff := (derivative_conjugacy (F := F) (i := p n) (j := p (n + 1))
    (z := coords (p n) (a n)) (hd n)).2 u
  rw [chart_coords] at hdiff
  exact hdiff

/-- The inverse along a physical trajectory. The frame constant is chosen
once for the entire finite collection of rectangles. -/
theorem physical_inverse {F : SectionMap} {p : ℤ → Node} {a : ℤ → Plane}
    {w : ℤ → ℝ} {K C : ℝ} (_ha : SectionOrbit F p a) (hw : ∀ n, 0 ≤ w n)
    (hC : 0 ≤ C) (hb : ∀ i, ‖(frame i).toContinuousLinearMap‖ ≤ C)
    (hb' : ∀ i, ‖(frame i).symm.toContinuousLinearMap‖ ≤ C)
    (hd : ∀ n, DifferentiableAt ℝ (OnPath (edge F) p n) (coords (p n) (a n)))
    (hi : HasInverse (fun n => fderiv ℝ (OnPath (edge F) p n) (coords (p n) (a n))) w K) :
    HasInverse (fun n => fderiv ℝ (F (p n)) (a n)) w (C * K * C) :=
  physical_inverse_bounds _ha hw hC hC hb hb' hd hi

/-- The unsigned return as a function of the source frame coordinates.
Its two derivative columns use the true first-return time. -/
def raw (i : Node) : Plane → Plane :=
  Event.rawReturn Physical.time Physical.y Physical.v ∘ chart i

theorem edge_eq_G (i j : Node) :
    edge Physical.returnMap i j = Table.G i j (raw i) := rfl

/-- Signed pivot for the horizontal equation. -/
def scale (i j : Node) : ℝ := (Table.onEdge i j).sign / (Table.onEdge i j).upper

section Certificate

variable (hr : ∀ i, Table.RawBounds i (raw i))
include hr

theorem valid (i j : Node) (h : Follows i j) :
    Valid Section.radius Table.rate (edge Physical.returnMap i j) (scale i j) := by
  rw [edge_eq_G]
  exact valid_of_bounds (Table.mixed_bounds h) (Table.mixed_encloses h (hr i))
    (Table.mixed_centre h (hr i))

set_option maxRecDepth 4096 in
/-- A single strict margin below the rational threshold on the full graph. -/
theorem strict_rate :
    ∃ γ : ℝ, 0 < γ ∧ γ < 231 / 250 ∧ ∀ i j, Follows i j →
      Valid Section.radius γ (edge Physical.returnMap i j) (scale i j) := by
  let E := {ij : Node × Node // Follows ij.1 ij.2}
  let g (e : E) := Table.G e.val.1 e.val.2 (raw e.val.1)
  obtain ⟨γ, hγ, hγ', ht⟩ := Mixed.common_rate (G := g) (γ := Table.rate)
    (by norm_num [Table.rate]) (fun e : E => Table.mixed_bounds e.property)
    (fun e : E => Table.mixed_centre e.property (hr e.val.1))
  refine ⟨γ, hγ, hγ', fun i j h => ?_⟩
  have hh := ht ⟨(i, j), h⟩
  rw [edge_eq_G]
  exact valid_of_bounds hh.1 (Table.mixed_encloses h (hr i)) hh.2

/-- The physical signed orbit is locally unique along every allowed path. -/
theorem path_orbit {p : ℤ → Node} (hp : Itinerary.Path p) :
    ∃! a, SectionOrbit Physical.returnMap p a :=
  existsUnique_section (valid hr) hp

theorem word_orbit (σ : ℤ → Word) :
    ∃! a, SectionOrbit Physical.returnMap (labels σ) a :=
  path_orbit hr (path_labels σ)

end Certificate

section Inverse

variable (hr : ∀ i, Table.RawBounds i (raw i))
include hr

set_option maxRecDepth 4096 in
/-- The weighted inverse of the physical difference equation has a
uniform numerical bound at every mark of every admissible path. -/
theorem quantitative_inverse {p : ℤ → Node} {a : ℤ → Plane}
    (hp : Itinerary.Path p) (ha : SectionOrbit Physical.returnMap p a)
    {r : ℝ} (h₁ : 0 ≤ r) (h₂ : r ≤ 4 * (19 / 2000)) (k : ℤ) :
    HasInverse (fun n => fderiv ℝ (Physical.returnMap (p n)) (a n)) (weight r k) 2224 := by
  have hE (n : ℤ) := Table.mixed_encloses (hp n) (hr (p n))
  have hD (n : ℤ) :
      DifferentiableAt ℝ (OnPath (edge Physical.returnMap) p n) (coords (p n) (a n)) := by
    obtain ⟨A, hA, _⟩ := hE n _ (ha.1 n)
    exact hA.differentiableAt
  have tests := tests_of_enclosures (fun n => Table.mixed_bounds (hp n)) hE ha.1
  rw [show (2224 : ℝ) = 19/20 * (481/19) * (44480/481) by norm_num]
  exact physical_inverse_bounds ha (fun n => (weight_pos r k n).le)
    (by norm_num) (by norm_num) frame_norm inverse_frame_norm hD
    (inverse_certificate_weight tests h₁ h₂ k)

/-- The same constant works at every mark of every path, including weight
zero. Thus the statement controls both the bounded inverse and the
exponential locality of its response to a single-site forcing. -/
theorem uniform_inverse :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {p : ℤ → Node} {a : ℤ → Plane}, Itinerary.Path p →
      SectionOrbit Physical.returnMap p a →
      ∀ r : ℝ, 0 ≤ r → r ≤ 4 * (19 / 2000) → ∀ k : ℤ,
      HasInverse (fun n => fderiv ℝ (Physical.returnMap (p n)) (a n)) (weight r k) K :=
  ⟨2224, by norm_num, fun hp ha _ h₁ h₂ => quantitative_inverse hr hp ha h₁ h₂⟩

theorem inverse :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {p : ℤ → Node} {a : ℤ → Plane}, Itinerary.Path p →
      SectionOrbit Physical.returnMap p a →
      HasInverse (fun n => fderiv ℝ (Physical.returnMap (p n)) (a n)) (fun _ => 1) K := by
  obtain ⟨K, hK, hw⟩ := uniform_inverse hr
  refine ⟨K, hK, fun hp ha => ?_⟩
  simpa [weight] using hw hp ha 0 le_rfl (by norm_num) 0

end Inverse

section Cycles

/-- A constant word yields a label sequence periodic with its number of hits. -/
theorem constant_period (P : Word) :
    Function.Periodic (labels (fun _ => P)) (P.hits : ℤ) := by
  have h : Function.Periodic (fun _ : ℤ => P) 1 := fun _ => rfl
  have he := start_succ (fun _ => P) 0
  rw [zero_add, start_zero, zero_add] at he
  simpa only [he] using periodic_labels h

theorem constant_label (P : Word) {n : ℕ} (hn : n < P.hits) :
    labels (fun _ => P) (n : ℤ) = P.nodes[n]'hn := by
  have h₁ : start (fun _ => P) 0 ≤ (n : ℤ) := by simp
  have h₂ : (n : ℤ) < start (fun _ => P) (0 + 1) := by
    rw [start_succ, start_zero, zero_add]
    exact_mod_cast hn
  rw [labels_get h₁ h₂]
  simp
  rfl

/-- Node 0 is the whole short word. Node `j > 0` is hit `j-1` in the long one. -/
def indexed (a : ℤ → Plane) (i : Node) : Plane := a ((i.val - 1 : ℕ) : ℤ)

theorem indexed_at (a : ℤ → Plane) (P : Word) {n : ℕ} (hn : n < P.hits) :
    indexed a (P.nodes[n]'hn) = a n := by
  rw [indexed]
  erw [Word.val_node P n hn]
  split
  · subst P
    rw [Word.hits_a] at hn
    have : n = 0 := by omega
    simp [this]
  · simp

theorem SectionOrbit.indexed_inBox {P : Word} {a : ℤ → Plane}
    (ha : SectionOrbit Physical.returnMap (labels (fun _ => P)) a) :
    ∀ j ∈ P.nodes, Section.InBox j true (indexed a j).1 (indexed a j).2 := by
  intro j hj
  obtain ⟨n, hn, rfl⟩ := List.mem_iff_getElem.mp hj
  rw [indexed_at a P hn]
  have h := ha.inBox n
  rw [constant_label P hn] at h
  exact h

theorem SectionOrbit.indexed_closes {P : Word} {a : ℤ → Plane}
    (ha : SectionOrbit Physical.returnMap (labels (fun _ => P)) a)
    (hper : Function.Periodic a (P.hits : ℤ)) (n : ℕ) (hn : n < P.hits) :
    Physical.returnMap (P.nodes[n]'hn) (indexed a (P.nodes[n]'hn)) =
      indexed a (P.nodes[(n + 1) % P.hits]'(Nat.mod_lt _ P.hits_pos)) := by
  rw [indexed_at, indexed_at]
  have h := ha.2 n
  rw [constant_label P hn] at h
  rw [← h]
  by_cases he : n + 1 = P.hits
  · rw [← Nat.cast_add_one, he, Nat.mod_self, Nat.cast_zero]
    simpa using hper 0
  · rw [Nat.mod_eq_of_lt (by omega : n + 1 < P.hits), Nat.cast_add_one]

/-- Recover one point at each node of the chosen period and the cyclic
physical return relations, including the closing edge. -/
theorem cycle (hr : ∀ i, Table.RawBounds i (raw i)) (P : Word) :
    ∃ z : Node → Plane, Physical.Boxed P z ∧ Physical.Closes P z := by
  obtain ⟨a, ha, _⟩ := word_orbit hr (fun _ => P)
  have hper := ha.periodic (valid hr) (path_labels _) (constant_period P)
  exact ⟨indexed a, ha.indexed_inBox, ha.indexed_closes hper⟩

end Cycles

/-- Every output row must enclose the centre and every physical point
of its source box. The event times need not be the same. -/
def AllRows : Prop :=
  ∀ (i : Node) (z : Plane), Section.InBox i true z.1 z.2 →
    ∃ t₀ t, EventBox.IsReturn (Physical.trace i (Section.center i)) t₀ ∧
      EventBox.IsReturn (Physical.trace i z) t ∧
      EventBox.OutputMem (Table.output i) (Physical.trace i z 0)
        (Physical.trace i (Section.center i) t₀) (Physical.trace i z t)

namespace AllRows

variable (h : AllRows)
include h

theorem raw_bounds (i : Node) : Table.RawBounds i (raw i) :=
  Physical.raw_return_bounds i (h i)

theorem arc_bounds {i : Node} {z : Plane} (hz : Section.InBox i true z.1 z.2) :
    Physical.ArcBounds i z := by
  obtain ⟨_, t, _, ht, hm⟩ := h i z hz
  exact Physical.arcBounds_of_trace ht hm

theorem orbits (σ : ℤ → Word) :
    ∃! a, SectionOrbit Physical.returnMap (labels σ) a :=
  word_orbit h.raw_bounds σ

theorem weighted :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {p : ℤ → Node} {a : ℤ → Plane}, Itinerary.Path p →
      SectionOrbit Physical.returnMap p a →
      ∀ r : ℝ, 0 ≤ r → r ≤ 4 * (19 / 2000) → ∀ k : ℤ,
      HasInverse (fun n => fderiv ℝ (Physical.returnMap (p n)) (a n)) (weight r k) K :=
  uniform_inverse h.raw_bounds

theorem weighted_bound {p : ℤ → Node} {a : ℤ → Plane}
    (hp : Itinerary.Path p) (ha : SectionOrbit Physical.returnMap p a)
    {r : ℝ} (h₁ : 0 ≤ r) (h₂ : r ≤ 4 * (19 / 2000)) (k : ℤ) :
    HasInverse (fun n => fderiv ℝ (Physical.returnMap (p n)) (a n)) (weight r k) 2224 :=
  quantitative_inverse h.raw_bounds hp ha h₁ h₂ k

theorem unweighted_bound {p : ℤ → Node} {a : ℤ → Plane}
    (hp : Itinerary.Path p) (ha : SectionOrbit Physical.returnMap p a) :
    HasInverse (fun n => fderiv ℝ (Physical.returnMap (p n)) (a n)) (fun _ => 1) 2224 := by
  simpa only [weight_zero] using h.weighted_bound hp ha (r := 0) le_rfl (by norm_num) 0

/-- The same physical solution obeys the impulse estimate at every output,
using the largest weight exponent of the certified interval. -/
theorem impulse_bound {p : ℤ → Node} {a : ℤ → Plane}
    (hp : Itinerary.Path p) (ha : SectionOrbit Physical.returnMap p a)
    (k : ℤ) (y : ℤ → Plane) (hy : ∀ m, m ≠ k → y m = 0) :
    ∃ x : ℤ → Plane, (∃ C : ℝ, ∀ n, ‖x n‖ ≤ C) ∧
      (∀ n, x (n+1) = fderiv ℝ (Physical.returnMap (p n)) (a n) (x n) + y (n+1)) ∧
      ∀ n, ‖x n‖ ≤ 2224 * (weight (19 / 500) n k * ‖y k‖) :=
  (h.unweighted_bound hp ha).impulse (by norm_num)
    (h.weighted_bound hp ha (by norm_num) (by norm_num)) k y hy

end AllRows

namespace AllRows

/-- Canonical section orbit selected by its proven uniqueness. -/
def orbit (h : AllRows) (σ : ℤ → Word) : ℤ → Plane :=
  (h.orbits σ).choose

theorem orbit_spec (h : AllRows) (σ : ℤ → Word) :
    SectionOrbit Physical.returnMap (labels σ) (h.orbit σ) :=
  (h.orbits σ).choose_spec.1

/-- Even independent sign choices at the hits cannot identify different codes. -/
theorem code_injective (h : AllRows) :
    Function.Injective (fun σ n => |(h.orbit σ n).1|) := by
  intro σ τ he
  exact word_eq_of_abs_positions σ τ
    (y := fun n => (h.orbit σ n).1) (v := fun n => (h.orbit σ n).2)
    (Y := fun n => (h.orbit τ n).1) (V := fun n => (h.orbit τ n).2)
    (h.orbit_spec σ).inBox (h.orbit_spec τ).inBox (fun n => congrFun he n)

/-- The points of both periodic words, indexed by their disjoint node lists. -/
def periodicPoint (h : AllRows) (i : Node) : Plane :=
  indexed (h.orbit (fun _ => if i.val = 0 then .a else .b)) i

theorem periodicPoint_eq (h : AllRows) {P : Word} {i : Node}
    (hi : i ∈ P.nodes) :
    h.periodicPoint i = indexed (h.orbit (fun _ => P)) i := by
  have hp : (if i.val = 0 then Word.a else .b) = P := by
    obtain ⟨n, hn, rfl⟩ := List.mem_iff_getElem.mp hi
    rw [Word.val_node]
    cases P <;> simp
  simp only [periodicPoint, hp]

theorem boxed (h : AllRows) (P : Word) : Physical.Boxed P h.periodicPoint := by
  intro i hi
  rw [h.periodicPoint_eq hi]
  exact (h.orbit_spec (fun _ => P)).indexed_inBox i hi

theorem closes (h : AllRows) (P : Word) : Physical.Closes P h.periodicPoint := by
  intro n hn
  have hi : (P.nodes[n]'hn) ∈ P.nodes := List.mem_of_getElem rfl
  have ha := h.orbit_spec (fun _ => P)
  have hper := ha.periodic (valid h.raw_bounds) (path_labels _) (constant_period P)
  rw [h.periodicPoint_eq hi, h.periodicPoint_eq (Physical.cycleNode_mem P (n + 1))]
  exact ha.indexed_closes hper n hn

theorem periodicPoint_start (h : AllRows) (P : Word) :
    h.periodicPoint (Physical.cycleNode P 0) = h.orbit (fun _ => P) 0 := by
  rw [h.periodicPoint_eq (Physical.cycleNode_mem P 0), Physical.cycleNode_eq P.hits_pos,
    indexed_at]
  rfl

theorem joined_inBox (h : AllRows) (i : Node) :
    Section.InBox i true (h.periodicPoint i).1 (h.periodicPoint i).2 := by
  have hmem : i ∈ Itinerary.A ++ Itinerary.B := by
    have hab : Itinerary.A ++ Itinerary.B = List.finRange 91 := by decide
    rw [hab]
    exact List.mem_finRange _
  rcases List.mem_append.mp hmem with hi | hi
  · exact h.boxed .a i hi
  · exact h.boxed .b i hi

theorem periodic_arcs (h : AllRows) (i : Node) :
    Physical.ArcBounds i (h.periodicPoint i) :=
  h.arc_bounds (h.joined_inBox i)

def base (h : AllRows) (P : Word) : Plane := h.periodicPoint (Physical.cycleNode P 0)
def duration (h : AllRows) (P : Word) : ℝ := Physical.duration P h.periodicPoint

theorem duration_pos (h : AllRows) (P : Word) : 0 < h.duration P :=
  Physical.duration_pos (h.boxed P)

theorem periodic (h : AllRows) (P : Word) :
    Function.Periodic (Physical.path (h.base P)) (2 * h.duration P) :=
  Physical.physical_period (h.boxed P) (h.closes P)

/-- Shear, action and ratio for the entire word before sign restoration. -/
def shear (h : AllRows) (P : Word) (j : Fin 2) : ℝ :=
  Physical.phaseC (h.base P) (h.duration P) j

def action (h : AllRows) (P : Word) (j : Fin 2) : ℝ :=
  Physical.phaseD (h.base P) (h.duration P) j

def ratio (h : AllRows) (P : Word) (j : Fin 2) : ℝ :=
  Real.sqrt (h.action P j / (-h.shear P j))

theorem windows_A (h : AllRows) :
    Table.Window 11711 (h.shear .a 0) (h.action .a 0) ∧
    Table.Window 2115 (h.shear .a 1) (h.action .a 1) :=
  Physical.windows_A (h.boxed .a) (h.closes .a) (fun j _ => h.periodic_arcs j)

theorem windows_B (h : AllRows) :
    Table.Window 11733 (h.shear .b 0) (h.action .b 0) ∧
    Table.Window 2090 (h.shear .b 1) (h.action .b 1) :=
  Physical.windows_B (h.boxed .b) (h.closes .b) (fun j _ => h.periodic_arcs j)

theorem strict_order (h : AllRows) :
    (0 < h.ratio .a 0 ∧ h.ratio .a 0 < h.ratio .b 0) ∧
    (0 < h.ratio .b 1 ∧ h.ratio .b 1 < h.ratio .a 1) := by
  obtain ⟨haf, hag⟩ := h.windows_A
  obtain ⟨hbf, hbg⟩ := h.windows_B
  exact ⟨⟨lt_trans (by norm_num) haf.lower, haf.upper.trans ((by norm_num :
      ((11711 : ℝ) + 1) / 10000 < 11733 / 10000).trans hbf.lower)⟩,
    ⟨lt_trans (by norm_num) hbg.lower, hbg.upper.trans ((by norm_num :
      ((2090 : ℝ) + 1) / 10000 < 2115 / 10000).trans hag.lower)⟩⟩

end AllRows

section Locality

theorem dist_chart_le (i : Node) (z w : Plane) :
    dist (chart i z) (chart i w) ≤ 19/20 * dist z w := by
  rw [chart, chart, dist_add_left, dist_eq_norm, dist_eq_norm, ← map_sub]
  exact ((frame i).toContinuousLinearMap.le_opNorm (z-w)).trans
    (mul_le_mul_of_nonneg_right (frame_norm i) (norm_nonneg _))

theorem dist_coords_le (i : Node) (z w : Plane) :
    dist z w ≤ 19/20 * dist (coords i z) (coords i w) := by
  simpa only [chart_coords] using dist_chart_le i (coords i z) (coords i w)

theorem SectionOrbit.physical_locality {F : SectionMap} {p q : ℤ → Node}
    {a b : ℤ → Plane} {γ : ℝ} {s : Node → Node → ℝ}
    (ha : SectionOrbit F p a) (hb : SectionOrbit F q b)
    (h : ∀ i j, Follows i j → Valid Section.radius γ (edge F i j) (s i j))
    (hp : Itinerary.Path p)
    (n : ℤ) (d : ℕ) (hag : ∀ j, n - d ≤ j → j ≤ n + d → p j = q j) :
    dist (a n) (b n) ≤ 19 / 20 * (2 * Section.radius * γ ^ d) := by
  have he := ha.locality h hp hb n d hag
  rw [← hag n (by omega) (by omega)] at he
  exact (dist_coords_le (p n) _ _).trans (mul_le_mul_of_nonneg_left he (by norm_num))

namespace AllRows

theorem labels_shift (σ : ℤ → Word) (k n : ℤ) :
    labels (fun r => σ (r + k)) n = labels σ (n + start σ k) := by
  have he : ∀ r : ℤ, -(n.natAbs : ℤ) ≤ r → r ≤ n.natAbs → σ (0 + r + k) = σ (k + r) :=
    fun r _ _ => by rw [zero_add, add_comm r]
  simpa only [start_zero, sub_zero] using
    labels_agree_between (σ := fun r => σ (r + k)) (τ := σ) (k := 0) (m := k)
      he ((σ (0 + k)).hits_pos) n
      (by simp only [start_zero, Nat.cast_zero]; omega)
      (by simp only [start_zero, Nat.cast_zero]; omega)

/-- A shift of the word origin is exactly the corresponding shift of
the physical hit sequence, in either time direction. -/
theorem orbit_shift (h : AllRows) (σ : ℤ → Word) (k n : ℤ) :
    h.orbit (fun r => σ (r + k)) n = h.orbit σ (n + start σ k) := by
  have hs := (h.orbit_spec σ).shift (start σ k)
  rw [← (show labels (fun r => σ (r + k)) = (fun m => labels σ (m + start σ k))
    from funext (labels_shift σ k))] at hs
  exact congrFun ((h.orbits _).unique (h.orbit_spec _) hs) n

/-- Hit-by-hit physical error in two words whose neighbouring words agree.
The alignment is by word index, irrespective of their two preceding tails. -/
theorem word_locality (h : AllRows) {σ τ : ℤ → Word} {k m : ℤ} {d ℓ : ℕ}
    (hrun : ∀ r : ℤ, -(d : ℤ) ≤ r → r ≤ d → σ (k+r) = τ (m+r))
    (hℓ : ℓ < (σ k).hits) :
    dist (h.orbit σ (start σ k + ℓ)) (h.orbit τ (start τ m + ℓ)) ≤
      19 / 20 * (2 * Section.radius * Table.rate ^ d) := by
  have he := (h.orbit_spec σ).toFrame.word_locality_between (h.orbit_spec τ).toFrame
    (valid h.raw_bounds) hrun hℓ
  have hlabel := labels_agree_between hrun hℓ (start σ k + ℓ) (by omega) (by omega)
  rw [show start σ k + ↑ℓ - start σ k + start τ m = start τ m + ↑ℓ by omega] at hlabel
  rw [← hlabel] at he
  exact (dist_coords_le _ _ _).trans (mul_le_mul_of_nonneg_left he (by norm_num))

theorem stay_locality (h : AllRows) {σ : ℤ → Word} {P : Word} {k : ℤ} {d ℓ : ℕ}
    (hrun : ∀ r : ℤ, k - d ≤ r → r ≤ k + d → σ r = P)
    (hℓ : ℓ < P.hits) :
    dist (h.orbit σ (start σ k + ℓ)) (h.orbit (fun _ => P) ℓ) ≤
      19 / 20 * (2 * Section.radius * Table.rate ^ d) := by
  simpa using h.word_locality (σ := σ) (τ := fun _ => P)
    (d := d) (k := k) (m := 0) (ℓ := ℓ)
    (fun r hr hr' => hrun _ (by omega) (by omega))
    (by rw [hrun k (by omega) (by omega)]; exact hℓ)

open Filter Topology

theorem stay_periodic (h : AllRows) {σ : ℤ → Word} {P : Word} {k : ℤ} {d ℓ : ℕ}
    (hrun : ∀ r : ℤ, k - d ≤ r → r ≤ k + d → σ r = P)
    (hℓ : ℓ < P.hits) :
    dist (h.orbit σ (start σ k + ℓ)) (h.periodicPoint (Physical.cycleNode P ℓ)) ≤
      19 / 20 * (2 * Section.radius * Table.rate ^ d) := by
  rw [h.periodicPoint_eq (Physical.cycleNode_mem P ℓ), Physical.cycleNode_eq hℓ,
    indexed_at]
  exact h.stay_locality hrun hℓ

private theorem bound_small {ε : ℝ} (hε : 0 < ε) :
    ∃ d : ℕ, 19 / 20 * (2 * Section.radius * Table.rate ^ d) < ε := by
  have hlim := (geometric_bound_tendsto (γ := Table.rate)
    (by norm_num [Table.rate]) (by norm_num [Table.rate]) Section.radius).const_mul (19/20)
  rw [mul_zero] at hlim
  exact (hlim.eventually (gt_mem_nhds hε)).exists

set_option maxRecDepth 4096 in
/-- Varying codes converging at each word induce convergent points at
the corresponding hit of a specified word, with each code's own clock. -/
theorem tendsto_marked (h : AllRows) {ι : Type*} {L : Filter ι}
    {σ : ι → ℤ → Word} {τ : ℤ → Word}
    (he : ∀ j, ∀ᶠ i in L, σ i j = τ j) {k : ℤ} {ℓ : ℕ} (hℓ : ℓ < (τ k).hits) :
    Tendsto (fun i => h.orbit (σ i) (start (σ i) k + ℓ)) L
      (𝓝 (h.orbit τ (start τ k + ℓ))) := by
  refine Metric.tendsto_nhds.mpr ?_
  intro ε hε
  obtain ⟨d, hd⟩ := bound_small hε
  have H : ∀ᶠ i in L, ∀ j ∈ Set.Icc (-(d:ℤ)) (d:ℤ), σ i (k+j) = τ (k+j) :=
    (eventually_all_finite (Set.finite_Icc _ _)).mpr (fun j _ => he (k+j))
  filter_upwards [H] with i hi
  rw [dist_comm]
  exact (h.word_locality (σ := τ) (τ := σ i) (k := k) (m := k) (d := d) (ℓ := ℓ)
    (fun r hr hr' => (hi r ⟨hr, hr'⟩).symm) hℓ).trans_lt hd

set_option maxRecDepth 4096 in
/-- Pointwise convergence of codes implies pointwise convergence of the
entire section orbit, now indexed by a common elementary clock. -/
theorem tendsto_orbit (h : AllRows) {ι : Type*} {L : Filter ι}
    {σ : ι → ℤ → Word} {τ : ℤ → Word} (he : ∀ j, ∀ᶠ i in L, σ i j = τ j) :
    Tendsto (fun i => h.orbit (σ i)) L (𝓝 (h.orbit τ)) := by
  refine tendsto_pi_nhds.mpr fun n => Metric.tendsto_nhds.mpr ?_
  intro ε hε
  obtain ⟨d, hd⟩ := bound_small hε
  let D := n.natAbs + d
  have H : ∀ᶠ i in L, ∀ j ∈ Set.Icc (-(D:ℤ)) (D:ℤ), σ i j = τ j :=
    (eventually_all_finite (Set.finite_Icc _ _)).mpr (fun j _ => he j)
  filter_upwards [H] with i hi
  refine lt_of_le_of_lt ((h.orbit_spec (σ i)).physical_locality (h.orbit_spec τ)
    (valid h.raw_bounds) (path_labels _) n d ?_) hd
  intro j hj hj'
  have agree (r : ℤ) (hr : -(D:ℤ) ≤ r) (hr' : r ≤ D) : σ i (0+r) = τ (0+r) := by
    rw [zero_add]
    exact hi r ⟨hr, hr'⟩
  simpa only [start_zero, sub_zero, add_zero] using
    labels_agree_between agree ((σ i 0).hits_pos) j
      (by simp only [start_zero, Nat.cast_zero]; omega)
      (by simp only [start_zero, Nat.cast_zero]; omega)

scoped instance wordTopology : TopologicalSpace Word := ⊥
scoped instance wordDiscrete : DiscreteTopology Word := ⟨rfl⟩

theorem continuous_orbit (h : AllRows) : Continuous h.orbit := by
  apply continuous_iff_continuousAt.mpr
  intro τ
  refine h.tendsto_orbit (σ := id) (τ := τ) ?_
  intro j
  have he : Tendsto (fun σ : ℤ → Word => σ j) (𝓝 τ) (𝓝 (τ j)) :=
    (continuous_apply j).continuousAt
  rwa [nhds_discrete Word, tendsto_pure] at he

/-- Even the absolute high positions alone encode the full two-sided
word shift as a compact subspace of the space of traces. -/
theorem code_embedding (h : AllRows) :
    IsClosedEmbedding (fun σ n => |(h.orbit σ n).1|) := by
  let _ : Fintype Word := ⟨{.a, .b}, fun P => by cases P <;> simp⟩
  refine Continuous.isClosedEmbedding ?_ h.code_injective
  exact continuous_pi (fun n => ((continuous_apply n).comp h.continuous_orbit).fst.abs)

end AllRows

end Locality

end Kirchhoff.Certificate.Symbolic
