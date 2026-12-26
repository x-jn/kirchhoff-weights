module

public import Kirchhoff.Cascade.WeightedProfiles
public import Kirchhoff.Cascade.Gaussian
public import Kirchhoff.Cascade.Trial

@[expose] public section

/-!
# Boundary rows on the four-edge itinerary

The chronological node and the signed coordinate on a truncated connection
are equivalent. Internal values are duplicated at shared middles. Two
scalar equations couple the copies, using reciprocal ratios of the two
generation weights. The other rows are the scalar line constraints at
the global ends and on the external slots of switches.
-/

noncomputable section

namespace Kirchhoff.Cascade.Wiring

open UniformInverse

abbrev Edge (N : ℕ) := Fin (4*N)

variable {N : ℕ} {w : ℕ → ℕ} {K : Type*}

/-- Left and right waiting counts at a particular edge. -/
abbrev Times (w : ℕ → ℕ) (e : Edge N) := Slice (w e.val) (w (e.val+1))

abbrev layout (w : ℕ → ℕ) (kind : Edge N → K) : Layout K (Edge N) :=
  ⟨kind, fun e => w e.val, fun e => w (e.val+1)⟩

theorem long_of_waits (kind : Edge N → K) {n : ℕ} (h : ∀ m, n ≤ w m) :
    (layout w kind).Long n := fun _ => ⟨h _,h _⟩

/-- The index in the original trial table. -/
def node (w : ℕ → ℕ) (e : Edge N) (i : Times w e) : Trial.Node N w :=
  ⟨e, sliceEquiv (w e.val) (w (e.val+1)) i⟩

def time (s : Trial.Node N w) : Times w s.1 :=
  (sliceEquiv (w s.1.val) (w (s.1.val+1))).symm s.2

@[simp] theorem node_time (s : Trial.Node N w) : node w s.1 (time s) = s := by
  obtain ⟨e,k⟩ := s
  exact congrArg (fun i => (⟨e,i⟩ : Trial.Node N w))
    ((sliceEquiv (w e.val) (w (e.val+1))).apply_symm_apply k)

@[simp] theorem time_node (e : Edge N) (i : Times w e) : time (node w e i) = i :=
  (sliceEquiv _ _).symm_apply_apply i

@[simp] theorem edge_node (e : Edge N) (i : Times w e) :
    Trial.edge (node w e i) = e.val := rfl

theorem index_node (e : Edge N) (i : Times w e) :
    Trial.index (node w e i) = (i.val + w e.val).toNat := rfl

theorem index_time (s : Trial.Node N w) :
    (time s).val = (Trial.index s:ℤ) - w (Trial.edge s) := rfl

theorem chart_time (s : Trial.Node N w) :
    Trial.chart s = if (time s).val ≤ 0 then Trial.edge s else Trial.edge s + 1 := by
  rw [Trial.chart, index_time]
  split_ifs <;> omega

theorem depth_time (s : Trial.Node N w) :
    Profile.distance (time s).val = (Trial.depth s : ℝ) := by
  rw [Profile.distance, index_time, Trial.depth]
  by_cases h : Trial.index s ≤ w (Trial.edge s)
  · rw [ite_eq_left (by omega), ite_eq_left h, Nat.cast_sub h]
    push_cast
    ring
  · rw [ite_eq_right (by omega), ite_eq_right h, Nat.cast_sub (by omega)]
    push_cast
    ring

theorem step_time {s t : Trial.Node N w} (h : Trial.Step s t) :
    (time t).val = (time s).val + 1 := by
  rw [index_time, index_time, h.2, h.1]
  omega

theorem index_first (e : Edge N) :
    Trial.index (node w e (first _ _)) = 0 := by
  rw [index_node]
  simp [first]

theorem index_last (e : Edge N) :
    Trial.index (node w e (last _ _)) = Trial.length w e.val := by
  rw [index_node, Trial.length]
  change ((w (e.val+1):ℤ) + 1 + w e.val).toNat = _
  omega

theorem join_time {s t : Trial.Node N w} (h : Trial.Join s t) :
    time s = last _ _ ∧ time t = first _ _ := by
  constructor
  · apply Subtype.ext
    rw [index_time, h.2.1, Trial.length]
    change _ = (w (Trial.edge s+1):ℤ)+1
    omega
  · apply Subtype.ext
    rw [index_time, h.2.2]
    change _ = -(w (Trial.edge t):ℤ)
    omega


/-- At the global ends these total functions return the current edge.
The corresponding coupling rows are disabled there. -/
def previous (e : Edge N) : Edge N := ⟨e.val-1, by have := e.isLt; omega⟩

def following (e : Edge N) : Edge N :=
  ⟨min (e.val+1) (4*N-1), by have := e.isLt; omega⟩

theorem adjacent {e f : Edge N} (h : f.val = e.val+1) :
    following e = f ∧ previous f = e := by
  constructor <;> apply Fin.ext <;> simp only [following, previous] <;> omega

/-- Internal scale on an edge, including both of its endpoint copies. -/
def unitScale (κ : ℝ) (J : ℕ) (e : Edge N) := δ κ J (e.val/4)

theorem unit_pos (κ : ℝ) (J : ℕ) (e : Edge N) : 0 < unitScale κ J e :=
  Gaussian.delta_pos _ _ _

theorem ratio_bound {κ : ℝ} (hκ : 0 ≤ κ) (J : ℕ) {e f : Edge N}
    (h : e.val ≤ f.val + 1) :
    |unitScale κ J f / unitScale κ J e| ≤ Real.exp κ := by
  have hgen : (e.val/4 : ℕ) ≤ f.val/4 + 1 := by omega
  have hgen' : ((e.val/4 : ℕ):ℝ) ≤ (f.val/4 : ℕ) + (1:ℝ) := by exact_mod_cast hgen
  rw [abs_of_pos (div_pos (unit_pos _ _ _) (unit_pos _ _ _))]
  unfold unitScale δ
  rw [← Real.exp_sub, Real.exp_le_exp]
  nlinarith [mul_le_mul_of_nonneg_left hgen' hκ]

theorem ratio_next {κ : ℝ} (hκ : 0 ≤ κ) (J : ℕ) (e : Edge N) :
    |unitScale κ J (following e) / unitScale κ J e| ≤ Real.exp κ := by
  apply ratio_bound hκ
  simp only [following]
  omega

theorem ratio_prev {κ : ℝ} (hκ : 0 ≤ κ) (J : ℕ) (e : Edge N) :
    |unitScale κ J (previous e) / unitScale κ J e| ≤ Real.exp κ := by
  apply ratio_bound hκ
  simp only [previous]
  omega


variable {S : K → Type*} {kind : Edge N → K}

abbrev Table (w : ℕ → ℕ) (kind : Edge N → K) (S : K → Type*) :=
  (layout w kind).States S

abbrev Ends (kind : Edge N → K) (S : K → Type*) :=
  ∀ e : Edge N, Space (S (kind e))

def sample (x : Table w kind S) (s : Trial.Node N w) : Space (S (kind s.1)) :=
  x s.1 (time s)

@[simp] theorem sample_node (x : Table w kind S) (e : Edge N) (i : Times w e) :
    sample x (node w e i) = x e i :=
  congrArg (x e) (time_node e i)


open scoped Classical

variable (I : ∀ k, S k)

/-- Every slot other than the internal one is external. -/
def external (k : K) (j : S k) : Bool := decide (j ≠ I k)

@[simp] theorem external_internal (k : K) : external I k (I k) = false := by
  simp [external]

theorem external_other {k : K} {j : S k} (hj : j ≠ I k) :
    external I k j = true := by simp [external,hj]

/-- Incidence of the two rows. At global ends an internal row has
coefficient zero, so its formal source is immaterial. -/
def wiring (w : ℕ → ℕ) (kind : Edge N → K) : (layout w kind).Wiring S :=
  fun e j =>
    if j = I (kind e) then
      (⟨following e, I (kind (following e)), true⟩,
       ⟨previous e, I (kind (previous e)), false⟩)
    else (⟨e,j,false⟩,⟨e,j,true⟩)

/-- External data are slopes on the right and left, in that order.
The internal rows use exact ratios or zero at the two global ends. -/
def coefficients (κ : ℝ) (J : ℕ) (z : Ends kind S) : Ends kind S :=
  fun e j =>
    if j = I (kind e) then
      (if e.val+1 < 4*N then unitScale κ J (following e) / unitScale κ J e else 0,
       if 0 < e.val then unitScale κ J (previous e) / unitScale κ J e else 0)
    else z e j

theorem coefficients_continuous (κ : ℝ) (J : ℕ) :
    Continuous (coefficients (kind := kind) I κ J) := by
  apply continuous_pi
  intro e
  apply continuous_pi
  intro j
  unfold coefficients
  by_cases h : j = I (kind e)
  · simp only [ite_eq_left h]
    exact continuous_const
  · simp only [ite_eq_right h]
    exact (continuous_apply j).comp (continuous_apply e)

variable [∀ k, Fintype (S k)]

theorem coefficients_bound {κ : ℝ} (hκ : 0 ≤ κ) (J : ℕ) (z : Ends kind S)
    (hz : ∀ e j, j ≠ I (kind e) → ‖z e j‖ ≤ 1) :
    ‖coefficients I κ J z‖ ≤ Real.exp κ := by
  apply (pi_norm_le_iff_of_nonneg (Real.exp_pos _).le).2
  intro e
  apply (pi_norm_le_iff_of_nonneg (Real.exp_pos _).le).2
  intro j
  unfold coefficients
  by_cases hj : j = I (kind e)
  · simp only [ite_eq_left hj, Prod.norm_def, Real.norm_eq_abs]
    apply max_le
    · split
      · exact ratio_next hκ J e
      · rw [abs_zero]; exact (Real.exp_pos _).le
    · split
      · exact ratio_prev hκ J e
      · rw [abs_zero]; exact (Real.exp_pos _).le
  · rw [ite_eq_right hj]
    exact (hz e j hj).trans (Real.one_le_exp_iff.mpr hκ)

def boundary (w : ℕ → ℕ) (κ : ℝ) (J : ℕ) (z : Ends kind S) :
    Ends kind S →L[ℝ] Ends kind S :=
  (layout w kind).route S (wiring I w kind) (coefficients I κ J z)

theorem boundary_continuous (w : ℕ → ℕ) (κ : ℝ) (J : ℕ) :
    Continuous (boundary (kind := kind) I w κ J) :=
  ((layout w kind).route_continuous S (wiring I w kind)).comp
    (coefficients_continuous I κ J)

theorem boundary_bound (w : ℕ → ℕ) {κ : ℝ} (hκ : 0 ≤ κ)
    (J : ℕ) (z : Ends kind S)
    (hz : ∀ e j, j ≠ I (kind e) → ‖z e j‖ ≤ 1) :
    ‖boundary I w κ J z‖ ≤ Real.exp κ :=
  ((layout w kind).route_bound S _ _).trans (coefficients_bound I hκ J z hz)


omit [∀ k, Fintype (S k)] in
theorem outgoing_apply (x : Table w kind S) (e : Edge N) (j : S (kind e)) :
    (layout w kind).outgoing S x e j =
    ((x e (first _ _) j).1, (x e (last _ _) j).2) := rfl

omit [∀ k, Fintype (S k)] in
theorem incoming_apply (x : Table w kind S) (e : Edge N) (j : S (kind e)) :
    (layout w kind).incoming S x e j =
    ((x e (last _ _) j).1, (x e (first _ _) j).2) := rfl

theorem boundary_internal (w : ℕ → ℕ) (κ : ℝ) (J : ℕ)
    (z b : Ends kind S) (e : Edge N) :
    boundary I w κ J z b e (I (kind e)) =
      ((if e.val + 1 < 4*N then unitScale κ J (following e) / unitScale κ J e else 0)
        * (b (following e) (I (kind (following e)))).1,
       (if 0 < e.val then unitScale κ J (previous e) / unitScale κ J e else 0)
        * (b (previous e) (I (kind (previous e)))).2) := by
  rw [boundary, Layout.route_apply]
  rw [wiring, ite_eq_left rfl]
  simp [coefficients, Layout.read]

theorem boundary_external (w : ℕ → ℕ) (κ : ℝ) (J : ℕ)
    (z b : Ends kind S) {e : Edge N} {j : S (kind e)} (hj : j ≠ I (kind e)) :
    boundary I w κ J z b e j =
      ((z e j).1 * (b e j).2, (z e j).2 * (b e j).1) := by
  rw [boundary, Layout.route_apply]
  rw [wiring, ite_eq_right hj]
  simp [coefficients, Layout.read, hj]

/-- Read the corner row of each edge as actual endpoint conditions. -/
def Rows (κ : ℝ) (J : ℕ) (z d : Ends kind S) (x : Table w kind S) : Prop :=
  (layout w kind).incoming S x - boundary I w κ J z ((layout w kind).outgoing S x) = d

variable {I} {κ : ℝ} {J : ℕ} {z d : Ends kind S} {x : Table w kind S}

theorem rows_of_matrix {A : ∀ k, ℤ → Operator (S k)} {y : Table w kind S}
    (h : (layout w kind).matrix S A (boundary I w κ J z) x = y) :
    Rows I κ J z (fun e => y e (first _ _)) x := by
  unfold Rows
  funext e
  rw [← Layout.matrix_first _ _ A, h]


theorem Rows.internal (h : Rows I κ J z d x) (e : Edge N) :
    ((x e (last _ _) (I (kind e))).1 -
       (if e.val + 1 < 4*N then unitScale κ J (following e) / unitScale κ J e else 0) *
         (x (following e) (first _ _) (I (kind (following e)))).1,
     (x e (first _ _) (I (kind e))).2 -
       (if 0 < e.val then unitScale κ J (previous e) / unitScale κ J e else 0) *
         (x (previous e) (last _ _) (I (kind (previous e)))).2) = d e (I (kind e)) := by
  have he := congrFun (congrFun h e) (I (kind e))
  rw [Pi.sub_apply, Pi.sub_apply, incoming_apply, boundary_internal] at he
  exact he

theorem Rows.external (h : Rows I κ J z d x)
    {e : Edge N} {j : S (kind e)} (hj : j ≠ I (kind e)) :
    ((x e (last _ _) j).1 - (z e j).1 * (x e (last _ _) j).2,
     (x e (first _ _) j).2 - (z e j).2 * (x e (first _ _) j).1) = d e j := by
  have he := congrFun (congrFun h e) j
  rw [Pi.sub_apply, Pi.sub_apply, incoming_apply, boundary_external _ _ _ _ _ _ hj] at he
  exact he

theorem Rows.adjacent_rows (h : Rows I κ J z d x) {e f : Edge N}
    (hef : f.val = e.val+1) :
    (x e (last _ _) (I (kind e))).1 - unitScale κ J f / unitScale κ J e *
        (x f (first _ _) (I (kind f))).1 = (d e (I (kind e))).1 ∧
    (x f (first _ _) (I (kind f))).2 - unitScale κ J e / unitScale κ J f *
        (x e (last _ _) (I (kind e))).2 = (d f (I (kind f))).2 := by
  obtain ⟨h₁,h₂⟩ := adjacent hef
  have he := congrArg Prod.fst (h.internal e)
  have hf := congrArg Prod.snd (h.internal f)
  have he' : e.val+1 < 4*N := by omega
  have hf' : 0 < f.val := by omega
  have h₁' := congrArg (fun g : Edge N => (x g (first _ _) (I (kind g))).1) h₁
  have h₂' := congrArg (fun g : Edge N => (x g (last _ _) (I (kind g))).2) h₂
  simp only [ite_eq_left he', h₁, h₁'] at he
  simp only [ite_eq_left hf', h₂, h₂'] at hf
  exact ⟨he,hf⟩


/-- The two remaining internal conditions are homogeneous projections. -/
theorem Rows.left (h : Rows I κ J z d x) {e : Edge N} (he : e.val = 0) :
    (x e (first _ _) (I (kind e))).2 = (d e (I (kind e))).2 := by
  simpa only [ite_eq_right (show ¬0 < e.val by omega), zero_mul, sub_zero]
    using congrArg Prod.snd (h.internal e)

theorem Rows.right (h : Rows I κ J z d x) {e : Edge N} (he : e.val+1 = 4*N) :
    (x e (last _ _) (I (kind e))).1 = (d e (I (kind e))).1 := by
  simpa only [ite_eq_right (show ¬e.val+1 < 4*N by omega), zero_mul, sub_zero]
    using congrArg Prod.fst (h.internal e)

/-- Read a non-corner row of the same square matrix. -/
theorem step_of_matrix {A : ∀ k, ℤ → Operator (S k)} {y : Table w kind S}
    {P : Ends kind S →L[ℝ] Ends kind S}
    (h : (layout w kind).matrix S A P x = y)
    {e : Edge N} {i j : Times w e} (hij : j.val = i.val+1) :
    x e j - A (kind e) i.val (x e i) = y e j := by
  obtain ⟨i,hi,hi'⟩ := i
  obtain ⟨j,hj,hj'⟩ := j
  change j = i+1 at hij
  subst j
  have he := (layout w kind).matrix_step S A P x e i hi (by
    change i < (w (e.val+1):ℤ)+1
    omega)
  rw [h, Layout.sample_eq _ _ _ _ ⟨hj,hj'⟩, Layout.sample_eq _ _ _ _ ⟨hi,hi'⟩] at he
  exact he.symm

omit [∀ k, Fintype (S k)] in
theorem step_cases {s t : Trial.Node N w} (h : Trial.Step s t) :
    ∃ (e : Edge N) (i j : Times w e),
      s = node w e i ∧ t = node w e j ∧ j.val = i.val + 1 := by
  obtain ⟨e,i⟩ := s
  obtain ⟨f,j⟩ := t
  have hef : e = f := Fin.ext h.1
  subst f
  exact ⟨e,time ⟨e,i⟩,time ⟨e,j⟩,(node_time _).symm,(node_time _).symm,step_time h⟩


variable (I)

/-- Internal jumps are in common eigenbases, before division by the
two edge scales. The exterior rows already include their denominators. -/
def corner (κ : ℝ) (J : ℕ) (gap : Edge N → Plane) (d : Ends kind S) :
    Ends kind S :=
  fun e j =>
    if j = I (kind e) then
      (if e.val+1 < 4*N then (gap e).1 / unitScale κ J e else 0,
       if 0 < e.val then -(gap (previous e)).2 / unitScale κ J e else 0)
    else d e j

/-- Merging the right sides of the recurrence and corner equations uses
no extra slot, even when the two adjacent edge types differ. -/
def pack (r : Table w kind S) (d : Ends kind S) : Table w kind S :=
  fun e i => if i.val = -(w e.val:ℤ) then d e else r e i

omit [∀ k, Fintype (S k)] in
theorem pack_first (r : Table w kind S) (d : Ends kind S) (e : Edge N) :
    pack r d e (first _ _) = d e := by simp [pack,first,layout]

omit [∀ k, Fintype (S k)] in
theorem pack_step (r : Table w kind S) (d : Ends kind S)
    {e : Edge N} {i j : Times w e} (hij : j.val = i.val+1) :
    pack r d e j = r e j := by
  have hi : -(w e.val:ℤ) ≤ i.val := i.property.1
  unfold pack
  exact ite_eq_right (by omega)


theorem pack_bound {R : ℝ} (hR : 0 ≤ R) {r : Table w kind S}
    (hr : ∀ (e : Edge N) (i : Times w e), i.val ≠ -(w e.val:ℤ) → ‖r e i‖ ≤ R)
    (hd : ‖d‖ ≤ R) : ‖pack r d‖ ≤ R := by
  apply (pi_norm_le_iff_of_nonneg hR).2
  intro e
  apply (pi_norm_le_iff_of_nonneg hR).2
  intro i
  unfold pack
  split
  · exact (norm_le_pi_norm d _).trans hd
  · exact hr e i ‹_›

theorem corner_bound {R : ℝ} (hR : 0 ≤ R) {gap : Edge N → Plane}
    (hg : ∀ e f : Edge N, f.val = e.val+1 →
      ‖gap e‖ / min (unitScale κ J e) (unitScale κ J f) ≤ R)
    (hd : ∀ e j, j ≠ I (kind e) → ‖d e j‖ ≤ R) :
    ‖corner I κ J gap d‖ ≤ R := by
  apply (pi_norm_le_iff_of_nonneg hR).2
  intro e
  apply (pi_norm_le_iff_of_nonneg hR).2
  intro j
  unfold corner
  split
  · simp only [Prod.norm_def, Real.norm_eq_abs]
    apply max_le
    · split
      · exact (join_data (unit_pos _ _ _) (unit_pos _ _ _) (gap e)).1.trans
          (hg e (following e) (by simp only [following]; omega))
      · simpa using hR
    · split
      · exact (join_data (unit_pos _ _ _) (unit_pos _ _ _) (gap (previous e))).2.trans
          (hg (previous e) e (by simp only [previous]; omega))
      · simpa using hR
  · exact hd e j ‹_›


omit [∀ k, Fintype (S k)] in
theorem pack_continuous {W : Type*} [TopologicalSpace W]
    {r : W → Table w kind S} {b : W → Ends kind S}
    (hr : Continuous r) (hb : Continuous b) :
    Continuous (fun t => pack (r t) (b t)) := by
  apply continuous_pi
  intro e
  apply continuous_pi
  intro i
  by_cases h : i.val = -(w e.val:ℤ)
  · simp only [pack, ite_eq_left h]
    exact (continuous_apply e).comp hb
  · simp only [pack, ite_eq_right h]
    exact (continuous_apply i).comp ((continuous_apply e).comp hr)

omit [∀ k, Fintype (S k)] in
theorem corner_continuous (κ : ℝ) (J : ℕ) (gap : Edge N → Plane) :
    Continuous (corner (kind := kind) I κ J gap) := by
  apply continuous_pi
  intro e
  apply continuous_pi
  intro j
  by_cases h : j = I (kind e)
  · simp only [corner,ite_eq_left h]
    exact continuous_const
  · simp only [corner,ite_eq_right h]
    exact (continuous_apply j).comp (continuous_apply e)

variable {I} {gap : Edge N → Plane}

theorem Rows.join (h : Rows I κ J z (corner I κ J gap d) x)
    {e f : Edge N} (hef : f.val = e.val+1) :
    unitScale κ J e • x e (last _ _) (I (kind e)) -
    unitScale κ J f • x f (first _ _) (I (kind f)) = gap e := by
  rw [join_rows (unit_pos _ _ _) (unit_pos _ _ _)]
  have h₁ : e.val+1 < 4*N := by omega
  have h₂ : 0 < f.val := by omega
  simpa only [corner, ite_eq_left rfl, ite_true, ite_eq_left h₁, ite_eq_left h₂,
    (adjacent hef).2] using h.adjacent_rows hef

theorem Rows.initial (h : Rows I κ J z (corner I κ J gap d) x)
    {e : Edge N} (he : e.val = 0) :
    (x e (first _ _) (I (kind e))).2 = 0 := by
  simpa only [corner, ite_eq_left rfl, ite_true, ite_eq_right (show ¬0 < e.val by omega)]
    using h.left he

theorem Rows.final (h : Rows I κ J z (corner I κ J gap d) x)
    {e : Edge N} (he : e.val+1 = 4*N) :
    (x e (last _ _) (I (kind e))).1 = 0 := by
  simpa only [corner, ite_eq_left rfl, ite_true, ite_eq_right (show ¬e.val+1 < 4*N by omega)]
    using h.right he

theorem Rows.line (h : Rows I κ J z (corner I κ J gap d) x)
    {e : Edge N} {j : S (kind e)} (hj : j ≠ I (kind e)) :
    ((x e (last _ _) j).1 - (z e j).1 * (x e (last _ _) j).2 = (d e j).1) ∧
    ((x e (first _ _) j).2 - (z e j).2 * (x e (first _ _) j).1 = (d e j).2) := by
  have he := h.external hj
  rw [corner, ite_eq_right hj] at he
  exact ⟨congrArg Prod.fst he, congrArg Prod.snd he⟩


/-- A recurrence includes the central flight and uses the right side at
the target node. -/
def Recurrence (A : ∀ k, ℤ → Operator (S k)) (r x : Table w kind S) : Prop :=
  ∀ (e : Edge N) (i j : Times w e), j.val = i.val + 1 →
    x e j - A (kind e) i.val (x e i) = r e j

theorem scaled_solve [Finite K] {A : ∀ k, ℤ → Operator (S k)}
    (hA : ∀ k, Regular (A k)) (hκ : 0 ≤ κ) (I : ∀ k, S k) :
    ∃ n : ℕ, ∃ C : ℝ, 0 < C ∧
    ∀ (N J : ℕ) (w : ℕ → ℕ) (kind : Edge N → K), (∀ m, n ≤ w m) →
    ∀ (W : Type*) [TopologicalSpace W] (z d : W → Ends kind S)
      (gap : Edge N → Plane) (r : W → Table w kind S) (ε : ℝ),
    Continuous z → Continuous d → Continuous r → 0 ≤ ε →
    (∀ t e j, j ≠ I (kind e) → ‖z t e j‖ ≤ 1) →
    (∀ t e j, j ≠ I (kind e) → ‖d t e j‖ ≤ ε) →
    (∀ e f : Edge N, f.val = e.val+1 →
      ‖gap e‖ / min (unitScale κ J e) (unitScale κ J f) ≤ ε) →
    (∀ t (e : Edge N) (i : Times w e), i.val ≠ -(w e.val:ℤ) → ‖r t e i‖ ≤ ε) →
    ∃ x : W → Table w kind S, Continuous x ∧ ∀ t,
      Recurrence A (r t) (x t) ∧
      Rows I κ J (z t) (corner I κ J gap (d t)) (x t) ∧ ‖x t‖ ≤ C * ε := by
  obtain ⟨n,C,hC,H⟩ := uniform_solve hA (Real.exp_pos κ).le
  refine ⟨n,C,hC,?_⟩
  intro N J w kind hw W _ z d gap r ε hz hd hr hε hzb hdb hgb hrb
  let P := fun t => boundary I w κ J (z t)
  let b := fun t => corner I κ J gap (d t)
  let y := fun t => pack (r t) (b t)
  have hP : Continuous P := (boundary_continuous I w κ J).comp hz
  have hP' : ∀ t, ‖P t‖ ≤ Real.exp κ :=
    fun t => boundary_bound I w hκ J _ (hzb t)
  have hy : Continuous y := pack_continuous hr ((corner_continuous I κ J gap).comp hd)
  have hy' (t : W) : ‖y t‖ ≤ ε :=
    pack_bound hε (hrb t) (corner_bound I hε hgb (hdb t))
  obtain ⟨x,hx,hx'⟩ := H (Edge N) (layout w kind) (long_of_waits kind hw)
    W P y hP' hP hy
  refine ⟨x,hx,fun t => ⟨?_,?_,(hx' t).2.1.trans (mul_le_mul_of_nonneg_left (hy' t) hC.le)⟩⟩
  · intro e i j hij
    exact (step_of_matrix (hx' t).1 hij).trans (pack_step (r t) (b t) hij)
  · have he := rows_of_matrix (I := I) (z := z t) (J := J) (κ := κ) (hx' t).1
    have hb : (fun e => y t e (first _ _)) = b t := funext (pack_first _ _)
    rw [hb] at he
    exact he

end Kirchhoff.Cascade.Wiring
