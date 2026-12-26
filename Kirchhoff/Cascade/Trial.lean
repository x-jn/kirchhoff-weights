module

public import Kirchhoff.Cascade.Bands
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Data.Fintype.Sigma

@[expose] public section

/-!
# The finite trial set for the four-edge itinerary

Each edge has two half-stays and one central flight. Both copies of a
middle are kept in a table. Agreement of their stored coordinates is a
linear constraint. The marked F oscillator has a zero storage slot only.
Its physical velocity must be recovered by the positive energy chart.

Keeping the ends of external slots at zero in the initial trial avoids
any jump in a slow passive slot. The needed estimate is the same one
which makes the normalized endpoint residual small.
-/

noncomputable section

namespace Kirchhoff.Cascade.Trial

open Letter Metric

/-- For waiting counts `w`, the number of steps from mark `m` to mark `m+1`. -/
def length (w : ℕ → ℕ) (m : ℕ) := w m + 1 + w (m+1)

theorem length_pos (w : ℕ → ℕ) (m : ℕ) : 0 < length w m := by
  unfold length
  omega

/-- Chronological index of the first node of edge `m`. -/
def offset (w : ℕ → ℕ) (m : ℕ) := ∑ e ∈ Finset.range m, length w e

@[simp] theorem offset_zero (w : ℕ → ℕ) : offset w 0 = 0 := by simp [offset]

theorem offset_succ (w : ℕ → ℕ) (m : ℕ) :
    offset w (m+1) = offset w m + length w m := Finset.sum_range_succ ..

theorem offset_strictMono (w : ℕ → ℕ) : StrictMono (offset w) :=
  strictMono_nat_of_lt_succ fun m => by
    rw [offset_succ]
    exact Nat.lt_add_of_pos_right (length_pos w m)

/-- A section node is local to one of the `4*N` edges, including both endpoints. -/
abbrev Node (N : ℕ) (w : ℕ → ℕ) := Σ m : Fin (4*N), Fin (length w m.val + 1)

/-- The labels include both oscillators of generation `N`. -/
abbrev Mode (N : ℕ) := ↥(allLabels N)

abbrev Table (N : ℕ) (w : ℕ → ℕ) (E : Type*) := Node N w → Mode N → E

variable {N : ℕ} {w : ℕ → ℕ} {E : Type*}

def edge (s : Node N w) : ℕ := s.1.val
def index (s : Node N w) : ℕ := s.2.val
def gen (s : Node N w) : ℕ := edge s / 4

theorem edge_lt (s : Node N w) : edge s < 4*N := s.1.isLt
theorem index_le (s : Node N w) : index s ≤ length w (edge s) :=
  Nat.le_of_lt_succ s.2.isLt

/-- The old chart persists through the first cut. The new one starts at the other cut. -/
def chart (s : Node N w) : ℕ :=
  if index s ≤ w (edge s) then edge s else edge s + 1

/-- Number of returns from the cut on the same side. -/
def depth (s : Node N w) : ℕ :=
  if index s ≤ w (edge s) then w (edge s) - index s
  else index s - (w (edge s) + 1)

def omitted (s : Node N w) : Label := ((chart s + 3) / 4, F)
def internal (s : Node N w) : Label := ((chart s + 1) / 4, G)

def Endpoint (s : Node N w) : Prop := index s = 0 ∨ index s = length w (edge s)

instance (s : Node N w) : Decidable (Endpoint s) := by unfold Endpoint; infer_instance

def Step (s t : Node N w) : Prop := edge s = edge t ∧ index t = index s + 1

def Join (s t : Node N w) : Prop :=
  edge t = edge s + 1 ∧ index s = length w (edge s) ∧ index t = 0

theorem chart_start {s : Node N w} (h : index s = 0) : chart s = edge s := by
  simp [chart, h]

theorem chart_end {s : Node N w} (h : index s = length w (edge s)) :
    chart s = edge s + 1 := by
  rw [chart, ite_eq_right]
  unfold length at h
  omega

theorem Join.chart_eq {s t : Node N w} (h : Join s t) : chart s = chart t := by
  rw [chart_end h.2.1, chart_start h.2.2, h.1]

theorem depth_endpoint {s : Node N w} (h : Endpoint s) : depth s = w (chart s) := by
  rcases h with h | h
  · simp [depth, chart_start h, h]
  · rw [chart_end h, depth, h, length, ite_eq_right (by omega)]
    omega


theorem support_subset (s : Node N w) : supportAt (chart s) ⊆ activeAt (edge s) := by
  rw [chart, activeAt]
  split
  · exact Finset.subset_union_left
  · exact Finset.subset_union_right

theorem support_chart (s : Node N w) :
    supportAt (chart s) = {omitted s, internal s} := rfl

theorem internal_active (s : Node N w) : internal s ∈ activeAt (edge s) :=
  support_subset s (by simp [support_chart])
theorem omitted_active (s : Node N w) : omitted s ∈ activeAt (edge s) :=
  support_subset s (by simp [support_chart])
theorem internal_ne_omitted (s : Node N w) : internal s ≠ omitted s := by
  simp [internal, omitted]

theorem slow_inactive {s : Node N w} {i : Label} (h : i.1 < gen s) :
    i ∉ activeAt (edge s) := (mem_passiveLabels.mp
      (slow_passive h le_rfl (edge_lt s)).1).2

/-- Data in the trial inequalities. The reference is stored in the appropriate
chart, and the common internal value at a shared mark is indexed by that mark. -/
structure Data (N : ℕ) (w : ℕ → ℕ) (E : Type*) where
  ref : Table N w E
  marked : ℕ → E
  δ : ℕ → ℝ
  α : ℝ
  R : ℕ → ℝ
  C : ℝ
  ρ : ℕ → Label → ℝ

namespace Data

variable [NormedAddCommGroup E] (D : Data N w E)

/-- For the active slots use exactly the internal and external denominators. -/
def scale (s : Node N w) (i : Mode N) : ℝ :=
  if i.val = internal s then D.δ (gen s)
  else D.δ (gen s) * Real.exp (-D.α * depth s)

def center (s : Node N w) (i : Mode N) : E :=
  if i.val = omitted s then 0 else
  if i.val ∈ activeAt (edge s) then D.ref s i else 0

def radius (s : Node N w) (i : Mode N) : ℝ :=
  if i.val = omitted s then 0 else
  if i.val ∈ activeAt (edge s) then D.scale s i else D.R i.val.1

def slow (s : Node N w) (i : Mode N) : ℝ :=
  D.C * D.ρ (gen s) i.val * D.R i.val.1

/-- The active ball, passive or external cap, slow-difference constraint
and exact agreement at each middle. -/
def box : Set (Table N w E) :=
  {x | (∀ s i, ‖x s i - D.center s i‖ ≤ D.radius s i) ∧
    (∀ s, Endpoint s → ∀ i : Mode N, i.val ∉ supportAt (chart s) → ‖x s i‖ ≤ D.R i.val.1) ∧
    (∀ s t, Step s t → ∀ i : Mode N, i.val.1 < gen s → ‖x t i - x s i‖ ≤ D.slow s i) ∧
    (∀ s t, Join s t → x s = x t)}

theorem omitted_zero {x : Table N w E} (hx : x ∈ D.box) (s : Node N w) (i : Mode N)
    (hi : i.val = omitted s) : x s i = 0 := by
  simpa [center, radius, hi] using hx.1 s i

theorem passive {x : Table N w E} (hx : x ∈ D.box) (s : Node N w) (i : Mode N)
    (hi : i.val ∉ activeAt (edge s)) : ‖x s i‖ ≤ D.R i.val.1 := by
  have hne : i.val ≠ omitted s := fun h => hi (h.symm ▸ omitted_active s)
  simpa [center, radius, hne, hi] using hx.1 s i

theorem active {x : Table N w E} (hx : x ∈ D.box) (s : Node N w) (i : Mode N)
    (h : i.val ∈ activeAt (edge s)) (ho : i.val ≠ omitted s) :
    ‖x s i - D.ref s i‖ ≤ D.scale s i := by
  simpa [center, radius, ho, h] using hx.1 s i


private theorem coord_continuous (s : Node N w) (i : Mode N) :
    Continuous (fun x : Table N w E => x s i) :=
  (continuous_apply i).comp (continuous_apply s)

/-- Closedness does not require any compatibility between the input bounds. -/
theorem box_isClosed : IsClosed D.box := by
  simp only [box, Set.ofPred_and, Set.ofPred_forall]
  refine IsClosed.inter ?_ (IsClosed.inter ?_ (IsClosed.inter ?_ ?_))
  · exact isClosed_iInter fun s => isClosed_iInter fun i =>
      isClosed_le ((coord_continuous s i).sub continuous_const).norm continuous_const
  · exact isClosed_iInter fun s => isClosed_iInter fun _ => isClosed_iInter fun i =>
      isClosed_iInter fun _ => isClosed_le (coord_continuous s i).norm continuous_const
  · exact isClosed_iInter fun s => isClosed_iInter fun t => isClosed_iInter fun _ =>
      isClosed_iInter fun i => isClosed_iInter fun _ =>
        isClosed_le ((coord_continuous t i).sub (coord_continuous s i)).norm continuous_const
  · exact isClosed_iInter fun s => isClosed_iInter fun t => isClosed_iInter fun _ =>
      isClosed_eq (continuous_apply s) (continuous_apply t)

section Convexity

variable [NormedSpace ℝ E]

theorem box_isCompact [FiniteDimensional ℝ E] : IsCompact D.box := by
  let _ := FiniteDimensional.proper_real E
  have h : IsCompact {x : Table N w E | ∀ s i,
      x s i ∈ closedBall (D.center s i) (D.radius s i)} :=
    isCompact_pi_infinite fun s => isCompact_pi_infinite fun i => isCompact_closedBall _ _
  apply h.of_isClosed_subset D.box_isClosed
  intro x hx s i
  rw [mem_closedBall, dist_eq_norm]
  exact hx.1 s i

private theorem combo {x y c : E} {r a b : ℝ} (hx : ‖x - c‖ ≤ r) (hy : ‖y - c‖ ≤ r)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    ‖a • x + b • y - c‖ ≤ r := by
  simp only [← dist_eq_norm, ← mem_closedBall] at *
  exact convex_closedBall c r hx hy ha hb hab

private theorem combo_zero {x y : E} {r a b : ℝ} (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    ‖a • x + b • y‖ ≤ r := by
  simpa using combo (c := (0 : E)) (x := x) (y := y) (r := r)
    (by simpa) (by simpa) ha hb hab

theorem box_convex : Convex ℝ D.box := by
  intro x hx y hy a b ha hb hab
  refine ⟨fun s i => combo (hx.1 s i) (hy.1 s i) ha hb hab,
    fun s h i hi => combo_zero (hx.2.1 s h i hi) (hy.2.1 s h i hi) ha hb hab, ?_, ?_⟩
  · intro s t h i hi
    have H := combo_zero (hx.2.2.1 s t h i hi) (hy.2.2.1 s t h i hi) ha hb hab
    simpa only [Pi.add_apply, Pi.smul_apply, smul_sub, sub_add_sub_comm] using H
  · intro s t h
    simp only [Pi.add_apply, Pi.smul_apply, hx.2.2.2 s t h, hy.2.2.2 s t h]


end Convexity

/-- The trial used to prove nonemptiness. Keep the active reference in the
interior, use the common mark at a middle and put all other entries at zero. -/
def seed : Table N w E := fun s i =>
  if Endpoint s then
    if i.val = internal s then D.marked (chart s) else 0
  else D.center s i

theorem seed_passive {s : Node N w} {i : Mode N} (hi : i.val ∉ activeAt (edge s)) :
    D.seed s i = 0 := by
  have hne : i.val ≠ internal s := fun h => hi (h.symm ▸ internal_active s)
  simp [seed, hne, center, hi]

theorem seed_endpoint {s : Node N w} (hs : Endpoint s) {i : Mode N}
    (hi : i.val ∉ supportAt (chart s)) : D.seed s i = 0 := by
  have hne : i.val ≠ internal s := by
    intro he
    apply hi
    simp [he, support_chart]
  simp [seed, hs, hne]

theorem seed_step {s t : Node N w} (h : Step s t) {i : Mode N} (hi : i.val.1 < gen s) :
    D.seed t i - D.seed s i = 0 := by
  have hp := slow_inactive hi
  rw [D.seed_passive (s := s) hp, D.seed_passive (s := t) (by rw [← h.1]; exact hp), sub_self]

theorem seed_join {s t : Node N w} (h : Join s t) : D.seed s = D.seed t := by
  funext i
  have hs : Endpoint s := Or.inr h.2.1
  have ht : Endpoint t := Or.inl h.2.2
  have he : internal s = internal t := by simp [internal, h.chart_eq]
  by_cases hi : i.val = internal t <;> simp [seed, hs, ht, he, h.chart_eq, hi]

/-- Sufficient inequalities for the endpoint error. They involve no trial unknowns. -/
def EndpointBounds : Prop :=
  ∀ s, Endpoint s → ∀ i : Mode N, i.val ∈ activeAt (edge s) → i.val ≠ omitted s →
    ‖(if i.val = internal s then D.marked (chart s) else 0) - D.ref s i‖ ≤ D.scale s i


theorem seed_mem (hd : ∀ j, 0 ≤ D.δ j) (hr : ∀ l, 0 ≤ D.R l)
    (hc : 0 ≤ D.C) (hp : ∀ j i, 0 ≤ D.ρ j i) (he : D.EndpointBounds) :
    D.seed ∈ D.box := by
  refine ⟨?_, ?_, ?_, fun _ _ h => D.seed_join h⟩
  · intro s i
    by_cases ho : i.val = omitted s
    · simp [seed, center, radius, ho, (internal_ne_omitted s).symm]
    by_cases ha : i.val ∈ activeAt (edge s)
    · by_cases hs : Endpoint s
      · simpa [seed, hs, center, radius, ha, ho] using he s hs i ha ho
      · have hscl : 0 ≤ D.scale s i := by
          unfold scale
          split
          · exact hd _
          · exact mul_nonneg (hd _) (Real.exp_pos _).le
        simpa [seed, hs, radius, ho, ha] using hscl
    · rw [D.seed_passive ha]
      simpa [center, radius, ho, ha] using hr i.val.1
  · intro s hs i hi
    rw [D.seed_endpoint hs hi, norm_zero]
    exact hr _
  · intro s t h i hi
    rw [D.seed_step h hi, norm_zero]
    exact mul_nonneg (mul_nonneg hc (hp _ _)) (hr _)

theorem box_nonempty (hd : ∀ j, 0 ≤ D.δ j) (hr : ∀ l, 0 ≤ D.R l)
    (hc : 0 ≤ D.C) (hp : ∀ j i, 0 ≤ D.ρ j i) (he : D.EndpointBounds) :
    D.box.Nonempty :=
  ⟨D.seed, D.seed_mem hd hr hc hp he⟩


end Data

/-! ## Flattening the edge-local indexing -/

def mode (i : Label) (hi : i.1 ≤ N) : Mode N := ⟨i, mem_allLabels.mpr hi⟩

def node {m k : ℕ} (hm : m < 4*N) (hk : k ≤ length w m) : Node N w :=
  ⟨⟨m, hm⟩, ⟨k, Nat.lt_succ_of_le hk⟩⟩

@[simp] theorem edge_node {m k : ℕ} (hm : m < 4*N) (hk : k ≤ length w m) :
    edge (node hm hk) = m := rfl

@[simp] theorem index_node {m k : ℕ} (hm : m < 4*N) (hk : k ≤ length w m) :
    index (node hm hk) = k := rfl

theorem node_ext {s t : Node N w} (hm : edge s = edge t) (hk : index s = index t) :
    s = t := by
  obtain ⟨m, i⟩ := s
  obtain ⟨n, j⟩ := t
  have h : m = n := Fin.ext hm
  subst n
  rw [show i = j from Fin.ext hk]

def stamp (s : Node N w) : ℕ := offset w (edge s) + index s

theorem stamp_range (s : Node N w) :
    offset w (edge s) ≤ stamp s ∧ stamp s ≤ offset w (edge s + 1) :=
  ⟨Nat.le_add_right _ _, by rw [offset_succ]; exact Nat.add_le_add_left (index_le s) _⟩

theorem stamp_le (s : Node N w) : stamp s ≤ offset w (4*N) :=
  (stamp_range s).2.trans ((offset_strictMono w).monotone (edge_lt s))

theorem Step.stamp_eq {s t : Node N w} (h : Step s t) : stamp t = stamp s + 1 := by
  simp [stamp, h.1, h.2, Nat.add_assoc]

theorem Join.stamp_eq {s t : Node N w} (h : Join s t) : stamp s = stamp t := by
  simp [stamp, h.1, h.2.1, h.2.2, offset_succ]


theorem join_of_stamp_eq {s t : Node N w} (h : stamp s = stamp t) (hlt : edge s < edge t) :
    Join s t := by
  have hb := (stamp_range t).1
  rw [← h] at hb
  have he : edge t = edge s + 1 :=
    le_antisymm ((offset_strictMono w).le_iff_le.mp (hb.trans (stamp_range s).2)) hlt
  have hh := index_le s
  rw [stamp, stamp, he, offset_succ] at h
  exact ⟨he, by omega, by omega⟩

theorem stamp_cases {s t : Node N w} (h : stamp s = stamp t) :
    s = t ∨ Join s t ∨ Join t s := by
  rcases lt_trichotomy (edge s) (edge t) with hl | he | hl
  · exact Or.inr (Or.inl (join_of_stamp_eq h hl))
  · rw [stamp, stamp, he] at h
    exact Or.inl (node_ext he (Nat.add_left_cancel h))
  · exact Or.inr (Or.inr (join_of_stamp_eq h.symm hl))

theorem step_at {r : ℕ} (hr : r < offset w (4*N)) :
    ∃ s t : Node N w, Step s t ∧ stamp s = r := by
  have h : ∃ n, r < offset w n := ⟨_, hr⟩
  have hlt := Nat.find_spec h
  have hle := Nat.find_min' h hr
  obtain ⟨m, hm⟩ : ∃ m, Nat.find h = m+1 := by
    cases he : Nat.find h with
    | zero => rw [he, offset_zero] at hlt; omega
    | succ n => exact ⟨n, rfl⟩
  have hlo : offset w m ≤ r := le_of_not_gt (Nat.find_min h (by omega : m < Nat.find h))
  rw [hm, offset_succ] at hlt
  have hk : r - offset w m < length w m := by omega
  have hed : m < 4*N := by omega
  refine ⟨node hed hk.le, node hed hk, ⟨rfl, rfl⟩, ?_⟩
  exact Nat.add_sub_of_le hlo


open scoped Classical in
/-- Use either local copy at a middle. Outside the stored time interval this
function is zero. The equality on the two copies guarantees well-definition. -/
def descend [Zero E] (x : Node N w → E) (r : ℕ) : E :=
  if h : ∃ s : Node N w, stamp s = r then x h.choose else 0

theorem descend_apply [Zero E] {x : Node N w → E}
    (hj : ∀ s t, Join s t → x s = x t) (s : Node N w) : descend x (stamp s) = x s := by
  have h : ∃ t : Node N w, stamp t = stamp s := ⟨s, rfl⟩
  rw [descend, dite_eq_left h]
  rcases stamp_cases h.choose_spec with he | hl | hr
  · rw [he]
  · exact hj _ _ hl
  · exact (hj _ _ hr).symm

theorem descend_continuous [Zero E] [TopologicalSpace E] (r : ℕ) :
    Continuous (fun x : Node N w → E => descend x r) := by
  by_cases h : ∃ s : Node N w, stamp s = r
  · simp only [descend, dite_eq_left h]
    exact continuous_apply _
  · simp only [descend, dite_eq_right h]
    exact continuous_const

theorem Data.descend_eq [NormedAddCommGroup E] {D : Data N w E} {x : Table N w E}
    (hx : x ∈ D.box) (s : Node N w) : descend x (stamp s) = x s :=
  descend_apply hx.2.2.2 s

theorem step_unique {s t u v : Node N w} (h : Step s t) (g : Step u v) (he : stamp s = stamp u) :
    s = u ∧ t = v := by
  have hs : s = u := by
    rcases stamp_cases he with hs | hj | hj
    · exact hs
    · have hb := index_le t
      rw [h.2, ← h.1, hj.2.1] at hb
      omega
    · have hb := index_le v
      rw [g.2, ← g.1, hj.2.1] at hb
      omega
  subst u
  exact ⟨rfl, node_ext (h.1.symm.trans g.1) (h.2.trans g.2.symm)⟩

end Kirchhoff.Cascade.Trial
