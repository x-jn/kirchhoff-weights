module

public import Kirchhoff.Certificate.Step
public import Kirchhoff.Certificate.Roots
public import Kirchhoff.Certificate.EventDiff
public import Kirchhoff.Dynamics.Passive
public import Kirchhoff.Certificate.TableMem

@[expose] public section

/-!
# Return-time enclosures for the real Taylor method

The endpoint columns are evaluated at the first positive zero of the low
velocity. The two runs start from the centre and the full box, respectively.
Their event times need not coincide. High-mode signs and the change to the
receiving frame are applied after these enclosures.
-/

namespace Kirchhoff.Certificate.EventBox

open Taylor Set

/-- Stiffness in second-order coordinates. -/
noncomputable def stiff (u : State ℝ) : ℝ := 1 / 2000 + u.q 0 ^ 2 + u.q 1 ^ 2

/-- Physical doubled energy, with high velocity expressed as `d₁/g`. -/
noncomputable def energy (u : State ℝ) : ℝ :=
  u.d 0 ^ 2 + (u.d 1 / (18 / 5)) ^ 2 +
    1 / 2000 * (u.q 0 ^ 2 + u.q 1 ^ 2) + (u.q 0 ^ 2 + u.q 1 ^ 2) ^ 2 / 2

/-- The base solution alone controls the event location. -/
structure BaseOrbit (u : ℝ → State ℝ) : Prop where
  dx : ∀ t, HasDerivAt (fun s => (u s).q 0) ((u t).d 0) t
  dy : ∀ t, HasDerivAt (fun s => (u s).q 1) ((u t).d 1) t
  dp : ∀ t, HasDerivAt (fun s => (u s).d 0) (-stiff (u t) * (u t).q 0) t
  dq : ∀ t, HasDerivAt (fun s => (u s).d 1) (-((18/5)^2) * stiff (u t) * (u t).q 1) t
  initial : energy (u 0) = 1001 / 2000
  x0 : 0 < (u 0).q 0
  p0 : (u 0).d 0 = 0

theorem base_bounds {u : State ℝ} (hu : energy u = 1001 / 2000) :
    |u.d 0| ≤ 1 ∧ |u.d 1| ≤ 4 ∧ 0 < stiff u ∧ stiff u ≤ 2001 / 2000 := by
  unfold energy at hu
  obtain ⟨_, hc, hx, hy⟩ := FirstReturn.energy_bounds hu
  rw [show (18 / 5 : ℝ) * (u.d 1 / (18 / 5)) = u.d 1 by ring] at hy
  exact ⟨hx, hy, hc⟩

/-- Half-width of the event window, in fixed-point ticks. -/
def width (a : State B) : ℤ := 4 * (a.d 0).size + 2

noncomputable def radius (a : State B) : ℝ := width a / (unit : ℝ)

def windowX (a : State B) : B := (a.q 0).inflate (width a)

def windowY (a : State B) : B := (a.q 1).inflate (4 * width a)

def slope (a : State B) : B :=
  let x := windowX a
  let y := windowY a
  (-x) * (betaBall + x * x + y * y)

/-- Interval for the correction about the nominal time. -/
def correction (a : State B) : B := -(a.d 0) * (slope a).recip

/-- The last test is the Taylor step-length test on the correction itself. -/
def WindowValid (a : State B) : Prop :=
  width a * 128 < unit ∧ unit < 2 * (slope a).lo ∧
  (windowX a).hi < 0 ∧ 64 * (correction a).size ≤ unit

instance (a : State B) : Decidable (WindowValid a) := by
  unfold WindowValid
  infer_instance

variable {a : State B} {u : ℝ → State ℝ} {τ t : ℝ} {full : Bool}

theorem radius_lt (h : WindowValid a) : radius a < 1 / 128 := by
  rw [radius, div_lt_iff₀ unit_pos_real]
  have hh : (width a : ℝ) * 128 < unit := by exact_mod_cast h.1
  linarith

theorem speed_lt (ha : a.Mem (u τ) full) :
    |(u τ).d 0| < radius a / 2 := by
  rw [radius, lt_div_iff₀ (by norm_num : (0 : ℝ) < 2), lt_div_iff₀ unit_pos_real]
  unfold width
  push_cast
  have hs := (ha.d 0 (Or.inr (by decide))).size_le
  have hp := mul_nonneg (abs_nonneg ((u τ).d 0)) unit_pos_real.le
  linarith

theorem BaseOrbit.conserved (ho : BaseOrbit u) (s : ℝ) : energy (u s) = 1001 / 2000 :=
  FirstReturn.energy_conserved (x := fun t => (u t).q 0) (y := fun t => (u t).q 1)
    (p := fun t => (u t).d 0) (q := fun t => (u t).d 1) ho.dx ho.dy ho.dp ho.dq ho.initial s

theorem positions_mem (ho : BaseOrbit u) (ha : a.Mem (u τ) full)
    (ht : t ∈ Icc (τ - radius a) (τ + radius a)) :
    (windowX a).Mem ((u t).q 0) ∧ (windowY a).Mem ((u t).q 1) := by
  have hd : |t - τ| ≤ radius a := by
    rcases ht with ⟨hl, hr⟩
    rw [abs_le]
    constructor <;> linarith
  have hτ : τ ∈ Icc (τ - radius a) (τ + radius a) := by
    have hw := (abs_nonneg _).trans hd
    constructor <;> linarith
  obtain ⟨s, _, hx⟩ := FirstReturn.increment (d := fun r => (u r).d 0) ho.dx hτ ht
  obtain ⟨r, _, hy⟩ := FirstReturn.increment (d := fun r => (u r).d 1) ho.dy hτ ht
  have hdt := (le_div_iff₀ unit_pos_real).mp hd
  constructor
  · apply (ha.q 0 (Or.inr (by decide))).inflate
    rw [hx, abs_mul]
    have hb := mul_le_mul_of_nonneg_left (base_bounds (ho.conserved s)).1 (abs_nonneg (t - τ))
    rw [mul_one] at hb
    exact (mul_le_mul_of_nonneg_right hb unit_pos_real.le).trans hdt
  · apply (ha.q 1 (Or.inr (by decide))).inflate
    rw [hy, abs_mul, Int.cast_mul, Int.cast_ofNat]
    have hb := mul_le_mul_of_nonneg_left (base_bounds (ho.conserved r)).2.1 (abs_nonneg (t - τ))
    apply (mul_le_mul_of_nonneg_right hb unit_pos_real.le).trans
    linarith only [hdt]

theorem slope_mem (ho : BaseOrbit u) (ha : a.Mem (u τ) full)
    (ht : t ∈ Icc (τ - radius a) (τ + radius a)) :
    (slope a).Mem (-stiff (u t) * (u t).q 0) := by
  obtain ⟨hx, hy⟩ := positions_mem ho ha ht
  rw [neg_mul, mul_comm, ← neg_mul, stiff, sq, sq]
  exact hx.neg.mul ((mem_betaBall.add (hx.mul hx)).add (hy.mul hy))

theorem slope_gt (ho : BaseOrbit u) (ha : a.Mem (u τ) full) (h : WindowValid a)
    (ht : t ∈ Icc (τ - radius a) (τ + radius a)) :
    1 / 2 < -stiff (u t) * (u t).q 0 := by
  apply (mul_lt_mul_iff_left₀ unit_pos_real).mp
  have hl : (unit : ℝ) < 2 * (slope a).lo := by exact_mod_cast h.2.1
  linarith only [hl, (slope_mem ho ha ht).bounds.1]

/-- A first stop of the low mode, on the opposite half-section. -/
structure IsReturn (u : ℝ → State ℝ) (T : ℝ) : Prop where
  positive : 0 < T
  stop : (u T).d 0 = 0
  negative : (u T).q 0 < 0
  first : ∀ t ∈ Ioo 0 T, (u t).d 0 ≠ 0

theorem IsReturn.unique {s : ℝ} (ht : IsReturn u t) (hs : IsReturn u s) : t = s := by
  rcases lt_trichotomy t s with h | h | h
  · exact (hs.first t ⟨ht.positive, h⟩ ht.stop).elim
  · exact h
  · exact (ht.first s ⟨hs.positive, h⟩ hs.stop).elim

/-- The event window contains the first stop. The signed offset from the
nominal time is enclosed by interval division by the low acceleration. -/
theorem locate (ho : BaseOrbit u) (hτ : τ ∈ Ioo 3 4) (ha : a.Mem (u τ) full)
    (h : WindowValid a) :
    ∃ T ∈ Ioo (τ - radius a) (τ + radius a), IsReturn u T ∧
      (correction a).Mem (T - τ) := by
  have hr := radius_lt h
  have hc := fun s => (base_bounds (ho.conserved s)).2.2
  obtain ⟨T, hT, hpT, hxT, hfirst, _, s, hs, he⟩ :=
    FirstReturn.event (x := fun t => (u t).q 0) (p := fun t => (u t).d 0)
      (c := fun t => stiff (u t)) ho.dx ho.dp hc ho.x0 ho.p0 hτ
      (show radius a ≤ 1 / 100 by linarith) (speed_lt ha) (fun _ => slope_gt ho ha h)
  have hpos : 0 < T := by linarith only [hr, hτ.1, hT.1]
  refine ⟨T, hT, ⟨hpos, hpT, hxT, hfirst⟩, ?_⟩
  rw [he]
  have hlo : 0 < (slope a).lo := by linarith only [unit_pos, h.2.1]
  exact (ha.d 0 (Or.inr (by decide))).neg.div (slope_mem ho ha hs) (Or.inl hlo)

/-! ## Endpoint arithmetic

The order of products and reciprocals matters. Each reciprocal requires
a ball separated from zero. In the real formulas, velocities are obtained
by dividing physical derivatives by the frequency.
-/

def stiffBall (a : State B) : B := betaBall + a.q 0 * a.q 0 + a.q 1 * a.q 1

def timeDen (a : State B) : B := a.q 0 * stiffBall a

def timeVarBall (a : State B) (j : Fin 2) : B :=
  a.d (left j) * (timeDen a).recip

def columnBall (a : State B) (j : Fin 2) : B × B :=
  let dt := timeVarBall a j
  (a.q (right j) + a.d 1 * dt,
   a.d (right j) * gBall.recip - gBall * stiffBall a * a.q 1 * dt)

/-- Index of the passive column driven by the indicated base row. -/
def passive (i : Fin 2) : Fin 8 := ⟨6 + i.val, by omega⟩

def speedBall (a : State B) (i : Fin 2) : B :=
  a.d (base i) * (hBall i).recip

def normBall (a : State B) (i : Fin 2) : B :=
  let x := a.q (base i)
  let v := speedBall a i
  x * x + v * v

def projectionBall (a : State B) (i : Fin 2) : B :=
  let x := a.q (base i)
  let v := speedBall a i
  (x * a.q (passive i) + v * a.d (passive i) * (hBall i).recip) * (normBall a i).recip

def detBall (o : State B) (i : Fin 2) : B :=
  (o.q (base i) * o.d (passive i) - o.d (base i) * o.q (passive i)) * (hBall i).recip

def shearBall (o a : State B) (i : Fin 2) : B :=
  (projectionBall a i - projectionBall o i) * (detBall o i).recip

def actionBall (o a : State B) (i : Fin 2) : B :=
  2 * hBall i * a.integ i +
    (a.q (base i) * a.d (base i) - o.q (base i) * o.d (base i)) * (hBall i).recip

def endpoints (b : B) : Table.I := ⟨b.lo, b.hi⟩

/-- All ten output intervals. `o` is the full initial box, `b` is the
centre return, and `a` is the return computed with the full box. -/
def output (o b a : State B) : Table.Output :=
  ⟨endpoints (b.q 1), endpoints (b.d 1 * gBall.recip),
   endpoints (columnBall a 0).1, endpoints (columnBall a 0).2,
   endpoints (columnBall a 1).1, endpoints (columnBall a 1).2,
   endpoints (shearBall o a 0), endpoints (actionBall o a 0),
   endpoints (shearBall o a 1), endpoints (actionBall o a 1)⟩

abbrev Separated (x : B) : Prop := 0 < x.lo ∨ x.hi < 0

abbrev ContainsZero (x : B) : Prop := x.lo ≤ 0 ∧ 0 ≤ x.hi

/-- Endpoint checks include both low-velocity tests and the nonconstant
denominators used in all reciprocal operations. -/
def OutputValid (o b a : State B) : Prop :=
  ContainsZero (b.d 0) ∧ ContainsZero (a.d 0) ∧ Separated (timeDen a) ∧
  ∀ i : Fin 2, Separated (normBall o i) ∧ Separated (normBall a i) ∧ Separated (detBall o i)

instance (o b a : State B) : Decidable (OutputValid o b a) := by
  unfold OutputValid
  infer_instance

theorem g_separated : Separated gBall := by decide

theorem h_separated (i : Fin 2) : Separated (hBall i) := by
  fin_cases i <;> decide

theorem mem_two : (2 : B).Mem 2 := by
  change (B.ofInt 2).Mem 2
  simpa only [Int.cast_ofNat] using B.mem_ofInt 2

variable {b o : State B} {v z w : State ℝ}

/-- A final low velocity equal to zero verifies the independent endpoint check. -/
theorem contains_zero (ha : a.Mem z full) (h : z.d 0 = 0) : ContainsZero (a.d 0) := by
  have hh := (ha.d 0 (Or.inr (by decide))).bounds
  rw [h, zero_mul] at hh
  unfold ContainsZero
  exact_mod_cast hh

theorem stiff_mem (ha : a.Mem z full) : (stiffBall a).Mem (stiff z) := by
  have hx := ha.q 0 (Or.inr (by decide))
  have hy := ha.q 1 (Or.inr (by decide))
  rw [stiff, sq, sq]
  exact (mem_betaBall.add (hx.mul hx)).add (hy.mul hy)

theorem timeVar_mem (ha : a.Mem z true) (hd : Separated (timeDen a)) (j : Fin 2) :
    (timeVarBall a j).Mem (z.d (left j) / (z.q 0 * stiff z)) :=
  (ha.d (left j) (.inl rfl)).div ((ha.q 0 (.inl rfl)).mul (stiff_mem ha)) hd

/-- The unsigned pair in the section derivative formula, evaluated on one
of the two input frame columns. -/
noncomputable def rawColumn (z : State ℝ) (j : Fin 2) : ℝ × ℝ :=
  Event.raw_column (18 / 5) (z.q 0) (stiff z) (z.q 1) (z.d 1 / (18 / 5))
    (z.d (left j)) (z.q (right j)) (z.d (right j) / (18 / 5))

theorem column_mem (ha : a.Mem z true) (hd : Separated (timeDen a)) (j : Fin 2) :
    (columnBall a j).1.Mem (rawColumn z j).1 ∧
    (columnBall a j).2.Mem (rawColumn z j).2 := by
  have ht := timeVar_mem ha hd j
  have hdv := (ha.d (right j) (.inl rfl)).div mem_gBall g_separated
  have hdy := ha.q (right j) (.inl rfl)
  have hm := (mem_gBall.mul (stiff_mem ha)).mul (ha.q 1 (.inl rfl))
  have he (v : ℝ) : v = (18 / 5 : ℝ) * (v / (18 / 5)) := by ring
  rw [rawColumn, Event.raw_column_secondOrder (by norm_num : (18 / 5 : ℝ) ≠ 0)
    (he (z.d 1)) (he (z.d (right j)))]
  exact ⟨hdy.add ((ha.d 1 (.inl rfl)).mul ht), hdv.sub (hm.mul ht)⟩

/-- A single signed step integrates from the nominal time to the stop. -/
def endState (a : State B) (full : Bool) : State B := advance a (correction a) full

/-- This statement also applies to a final state computed by a different
coefficient representation, provided it encloses the real step. -/
theorem event_with {final : State B}
    (ho : BaseOrbit u) (hτ : τ ∈ Ioo 3 4) (ha : a.Mem (u τ) full)
    (h : WindowValid a)
    (hStep : ∀ H, (correction a).Mem H → 64 * (correction a).size ≤ unit →
      final.Mem (u (τ + H)) full) :
    ∃ T ∈ Ioo (τ - radius a) (τ + radius a), IsReturn u T ∧
      final.Mem (u T) full ∧ ContainsZero (final.d 0) := by
  obtain ⟨T, hT, hR, hd⟩ := locate ho hτ ha h
  have hb := hStep (T - τ) hd h.2.2.2
  rw [add_sub_cancel] at hb
  exact ⟨T, hT, hR, hb, contains_zero hb hR.stop⟩

theorem event (ho : BaseOrbit u) (hτ : τ ∈ Ioo 3 4) (ha : a.Mem (u τ) full)
    (h : WindowValid a)
    (hStep : ∀ H, (correction a).Mem H → 64 * (correction a).size ≤ unit →
      (endState a full).Mem (u (τ + H)) full) :
    ∃ T ∈ Ioo (τ - radius a) (τ + radius a), IsReturn u T ∧
      (endState a full).Mem (u T) full ∧ ContainsZero ((endState a full).d 0) :=
  event_with (final := endState a full) ho hτ ha h hStep

/-! ## Determinant, projection, and action -/

noncomputable def det (z : State ℝ) (i : Fin 2) : ℝ :=
  (z.q (base i) * z.d (passive i) - z.d (base i) * z.q (passive i)) / h i

noncomputable def projection (z : State ℝ) (i : Fin 2) : ℝ :=
  let x := z.q (base i)
  let v := z.d (base i) / h i
  (x * z.q (passive i) + v * z.d (passive i) / h i) / (x ^ 2 + v ^ 2)

/-- Difference of parallel projections divided by the initial determinant. -/
noncomputable def shear (v z : State ℝ) (i : Fin 2) : ℝ :=
  (projection z i - projection v i) / det v i

/-- Primitive of the squared position times stiffness, with endpoint correction. -/
noncomputable def action (v z : State ℝ) (i : Fin 2) : ℝ :=
  2 * h i * z.integ i +
    (z.q (base i) * z.d (base i) - v.q (base i) * v.d (base i)) / h i

theorem det_mem (ho : o.Mem v true) (i : Fin 2) :
    (detBall o i).Mem (det v i) := by
  have ht := (ho.q (base i) (.inl rfl)).mul (ho.d (passive i) (.inl rfl))
  have hu := (ho.d (base i) (.inl rfl)).mul (ho.q (passive i) (.inl rfl))
  exact (ht.sub hu).div (mem_hBall i) (h_separated i)

theorem projection_mem (ha : a.Mem z true) (i : Fin 2) (hn : Separated (normBall a i)) :
    (projectionBall a i).Mem (projection z i) := by
  have hx := ha.q (base i) (.inl rfl)
  have hv := (ha.d (base i) (.inl rfl)).div (mem_hBall i) (h_separated i)
  have hq := hx.mul (ha.q (passive i) (.inl rfl))
  have hd := (hv.mul (ha.d (passive i) (.inl rfl))).div (mem_hBall i) (h_separated i)
  dsimp only [projection]
  rw [sq, sq]
  exact (hq.add hd).div ((hx.mul hx).add (hv.mul hv)) hn

theorem shear_mem (ho : o.Mem v true) (ha : a.Mem z true) (i : Fin 2)
    (h₀ : Separated (normBall o i)) (h₁ : Separated (normBall a i))
    (hΔ : Separated (detBall o i)) : (shearBall o a i).Mem (shear v z i) :=
  ((projection_mem ha i h₁).sub (projection_mem ho i h₀)).div (det_mem ho i) hΔ

theorem action_mem (ho : o.Mem v true) (ha : a.Mem z true) (i : Fin 2) :
    (actionBall o a i).Mem (action v z i) := by
  have ht := (ha.q (base i) (.inl rfl)).mul (ha.d (base i) (.inl rfl))
  have hu := (ho.q (base i) (.inl rfl)).mul (ho.d (base i) (.inl rfl))
  exact ((mem_two.mul (mem_hBall i)).mul (ha.integ rfl i)).add
    ((ht.sub hu).div (mem_hBall i) (h_separated i))

/-- Semantic content of one raw endpoint row. The state `w` comes from
the centre computation. The states `v` and `z` are the two ends of the
arc starting at an arbitrary point of the full box. -/
structure OutputMem (d : Table.Output) (v w z : State ℝ) : Prop where
  y : d.y.Mem (w.q 1)
  vvel : d.v.Mem (w.d 1 / (18 / 5))
  yu : d.yu.Mem (rawColumn z 0).1
  vu : d.vu.Mem (rawColumn z 0).2
  ys : d.ys.Mem (rawColumn z 1).1
  vs : d.vs.Mem (rawColumn z 1).2
  Cf : d.Cf.Mem (shear v z 0)
  Df : d.Df.Mem (action v z 0)
  Cg : d.Cg.Mem (shear v z 1)
  Dg : d.Dg.Mem (action v z 1)
  nonzero : ∀ i, det v i ≠ 0

theorem output_mem (ho : o.Mem v true) (hb : b.Mem w false) (ha : a.Mem z true)
    (hOK : OutputValid o b a) : OutputMem (output o b a) v w z := by
  obtain ⟨_, _, hd, hs⟩ := hOK
  have hc := column_mem ha hd
  have hC (i : Fin 2) := shear_mem ho ha i (hs i).1 (hs i).2.1 (hs i).2.2
  exact ⟨Table.I.of_ball (hb.q 1 (.inr (by decide))),
    Table.I.of_ball ((hb.d 1 (.inr (by decide))).div mem_gBall g_separated),
    Table.I.of_ball (hc 0).1, Table.I.of_ball (hc 0).2,
    Table.I.of_ball (hc 1).1, Table.I.of_ball (hc 1).2,
    Table.I.of_ball (hC 0), Table.I.of_ball (action_mem ho ha 0),
    Table.I.of_ball (hC 1), Table.I.of_ball (action_mem ho ha 1),
    fun i => (det_mem ho i).ne_of_separated (hs i).2.2⟩

/-! ## Interpretation as integrals along the real orbit -/

variable {q : Fin 8 → ℝ → ℝ} {T : ℝ}

private theorem frequency_ne (i : Fin 2) : h i ≠ 0 := by
  unfold h
  split <;> norm_num

private theorem continuous_c (e : Equations q true) : Continuous (c q) := by
  have hx := (e.smooth 0 (.inl rfl)).continuous
  have hy := (e.smooth 1 (.inl rfl)).continuous
  exact ((hx.mul hx).add (hy.mul hy)).add continuous_const

theorem base_solves (e : Equations q true) (i : Fin 2) :
    Passive.Solves (h i) (c q) (q (base i)) (fun t => deriv (q (base i)) t / h i) 0 T := by
  apply Passive.solves_of_second_order (frequency_ne i)
  · exact fun s _ => (e.smooth _ (.inl rfl)).differentiable (by simp) s
  · intro s _
    fin_cases i
    · exact e.eqn 0 (.inl rfl) s
    · exact e.eqn 1 (.inl rfl) s

theorem passive_solves (e : Equations q true) (i : Fin 2) :
    Passive.Solves (h i) (c q) (q (passive i))
      (fun t => deriv (q (passive i)) t / h i) 0 T := by
  apply Passive.solves_of_second_order (frequency_ne i)
  · exact fun s _ => (e.smooth _ (.inl rfl)).differentiable (by simp) s
  · intro s _
    fin_cases i
    · exact e.eqn 6 (.inl rfl) s
    · exact e.eqn 7 (.inl rfl) s

noncomputable def arcC (q : Fin 8 → ℝ → ℝ) (T : ℝ) (i : Fin 2) : ℝ :=
  Passive.C (h i) (c q) (q (base i)) (fun t => deriv (q (base i)) t / h i) 0 T

noncomputable def arcD (q : Fin 8 → ℝ → ℝ) (T : ℝ) (i : Fin 2) : ℝ :=
  Passive.D (h i) (c q) (q (base i)) (fun t => deriv (q (base i)) t / h i) 0 T

theorem arcC_eq (e : Equations q true) (i : Fin 2) (hd : det (state q 0) i ≠ 0) :
    arcC q T i = shear (state q 0) (state q T) i :=
  Passive.C_eq_second_order (a := 0) (b := T) (continuous_c e).continuousOn
    (base_solves e i) (passive_solves e i) hd

theorem arcD_eq (e : Equations q true) (i : Fin 2) :
    arcD q T i = action (state q 0) (state q T) i := by
  rw [arcD, Passive.D_eq_direct (continuous_c e).continuousOn (base_solves e i)]
  simp only [action, state, density, sq]
  ring

/-- The last four entries enclose the actual integrals, with the same
orientation and the same initial instant as the base return. -/
theorem OutputMem.integrals {d : Table.Output}
    (hm : OutputMem d (state q 0) w (state q T)) (e : Equations q true) :
    d.Cf.Mem (arcC q T 0) ∧ d.Df.Mem (arcD q T 0) ∧
    d.Cg.Mem (arcC q T 1) ∧ d.Dg.Mem (arcD q T 1) := by
  rw [arcC_eq e 0 (hm.nonzero 0), arcD_eq e 0, arcC_eq e 1 (hm.nonzero 1), arcD_eq e 1]
  exact ⟨hm.Cf, hm.Df, hm.Cg, hm.Dg⟩

end Kirchhoff.Certificate.EventBox
