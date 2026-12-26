module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Sequences
public import Mathlib.Data.Int.Interval
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Uniform inverse on a finite network of truncated connections

Each edge has a fixed sequence of linearized maps indexed by the integers,
with the central flight from zero to one. In adapted and weighted coordinates
each slot is a pair (unstable, stable). A planar edge has one slot, a
switch has two. The space may vary with the edge.

Only a fixed window of each full connection requires compactness. On either
tail a small residual propagates a stable bound forward and an unstable
bound backward. This gives the outgoing bounds at the middle nodes first.
The joins and end projections then give the incoming bounds, so a second
pass controls every coordinate. In particular the constants are independent
of the number of edges, the two truncation lengths and the chosen lines
within a fixed neighborhood.
-/

noncomputable section

namespace Kirchhoff.Cascade.UniformInverse

open Filter Set
open scoped Topology

section Compactness

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- No nonzero bounded full variation along the connection. -/
def TrivialKernel (A : ℤ → V →L[ℝ] V) : Prop :=
  ∀ x : ℤ → V, (∃ M : ℝ, ∀ i, ‖x i‖ ≤ M) →
    (∀ i, x (i+1) = A i (x i)) → ∀ i, x i = 0

/-- Tolerance used for all local estimates on a window of radius `n`. -/
def tol (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

theorem tol_pos (n : ℕ) : 0 < tol n := by
  unfold tol
  positivity

theorem tol_anti : Antitone tol := by
  intro n m h
  exact one_div_le_one_div_of_le (by positivity) (by gcongr)

theorem small_tol {t : ℝ} (ht : 0 < t) : ∀ᶠ n in atTop, tol n ≤ t := by
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt ht
  exact eventually_atTop.2 ⟨n, fun _ hm => (tol_anti hm).trans hn.le⟩


/-- In a fixed central window, a nonzero limit would produce a bounded
variation on the whole connection. The product topology and a directed
open cover give a single window size and tolerance for all unit sequences. -/
theorem cut_estimate [FiniteDimensional ℝ V]
    {A : ℤ → V →L[ℝ] V} (h : TrivialKernel A)
    (R : ℕ) {T : ℝ} (hT : 0 < T) :
    ∀ᶠ n : ℕ in atTop, ∀ x : ℤ → V, (∀ i, ‖x i‖ ≤ 1) →
      (∀ i ∈ Icc (-(n:ℤ)) n, ‖x (i+1) - A i (x i)‖ ≤ tol n) →
      ∀ i ∈ Icc (-(R:ℤ)) R, ‖x i‖ ≤ T := by
  let _ := FiniteDimensional.proper_real V
  let X : Set (ℤ → V) := univ.pi (fun _ => Metric.closedBall 0 1) ∩
    ⋃ i ∈ Icc (-(R:ℤ)) R, {x : ℤ → V | T ≤ ‖x i‖}
  have hX : IsCompact X := by
    apply (isCompact_univ_pi fun _ => isCompact_closedBall (0:V) 1).inter_right
    exact (finite_Icc _ _).isClosed_biUnion fun _ _ =>
      isClosed_le continuous_const (continuous_apply _).norm
  let U (n : ℕ) := ⋃ i ∈ Icc (-(n:ℤ)) n,
    {x : ℤ → V | tol n < ‖x (i+1) - A i (x i)‖}
  have hU : ∀ n, IsOpen (U n) := by
    intro n
    exact isOpen_biUnion fun i _ =>
      isOpen_lt continuous_const
        ((continuous_apply _).sub ((A i).continuous.comp (continuous_apply _))).norm
  have mono : Monotone U := by
    intro n m hnm x hx
    obtain ⟨i, ⟨hl,hr⟩, hi⟩ := mem_iUnion₂.mp hx
    exact mem_iUnion₂.mpr ⟨i, ⟨by omega, by omega⟩, lt_of_le_of_lt (tol_anti hnm) hi⟩
  have cover : X ⊆ ⋃ n, U n := by
    rintro x ⟨hx, hx'⟩
    obtain ⟨i, _, hi⟩ := mem_iUnion₂.mp hx'
    change T ≤ ‖x i‖ at hi
    have bad : ∃ j, x (j+1) ≠ A j (x j) := by
      by_contra! heq
      have hb (j : ℤ) : ‖x j‖ ≤ 1 := by
        simpa using hx j (mem_univ j)
      rw [h x ⟨1, hb⟩ heq i, norm_zero] at hi
      exact hT.not_ge hi
    obtain ⟨j, hj⟩ := bad
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt (norm_pos_iff.mpr (sub_ne_zero.mpr hj))
    refine mem_iUnion.mpr ⟨max k j.natAbs, mem_iUnion₂.mpr ⟨j,
      ⟨by omega, by omega⟩, ?_⟩⟩
    exact lt_of_le_of_lt (tol_anti (le_max_left _ _)) hk
  obtain ⟨n, hn⟩ := hX.elim_directed_cover U hU cover mono.directed_le
  refine eventually_atTop.2 ⟨n, ?_⟩
  intro m hm x hx he i hi
  by_contra! hbig
  have hxX : x ∈ X := by
    refine ⟨?_, mem_iUnion₂.mpr ⟨i, hi, hbig.le⟩⟩
    exact fun j _ => by simpa using hx j
  obtain ⟨j, hj, hbad⟩ := mem_iUnion₂.mp (mono hm (hn hxX))
  exact (he j hj).not_gt hbad

end Compactness


/-- First coordinate unstable, second stable. -/
abbrev Plane := ℝ × ℝ

abbrev Space (J : Type*) := J → Plane

abbrev Operator (J : Type*) [Fintype J] := Space J →L[ℝ] Space J

section Tails

variable {J : Type*} [Fintype J]

/-- Directed decay in the eigenbases of the common marked returns. -/
def Splits (D : Operator J) : Prop :=
  ∃ q : ℝ, 0 ≤ q ∧ q < 1 ∧ ∀ (z : Space J) (j : J),
    |(D z j).2| ≤ q * |(z j).2| ∧ |(z j).1| ≤ q * |(D z j).1|

/-- A regular profile may have different limiting matrices at the two ends. -/
structure Regular (A : ℤ → Operator J) : Prop where
  kernel : TrivialKernel A
  left : ∃ D, Tendsto A atBot (𝓝 D) ∧ Splits D
  right : ∃ D, Tendsto A atTop (𝓝 D) ∧ Splits D

/-- Stable bounds propagate forward. Unstable bounds propagate backward. -/
def Propagates (A : Operator J) (T δ : ℝ) : Prop :=
  ∀ x y : Space J, ‖x‖ ≤ 1 → ‖y - A x‖ ≤ δ → ∀ j,
    (|(x j).2| ≤ T → |(y j).2| ≤ T) ∧
    (|(y j).1| ≤ T → |(x j).1| ≤ T)

theorem Propagates.mono {A : Operator J} {T d d' : ℝ}
    (h : Propagates A T d) (hd : d' ≤ d) : Propagates A T d' :=
  fun x y hx hy => h x y hx (hy.trans hd)

theorem coord_le (x : Space J) (j : J) : |(x j).1| ≤ ‖x‖ ∧ |(x j).2| ≤ ‖x‖ := by
  simpa only [Prod.norm_def, Real.norm_eq_abs, max_le_iff] using norm_le_pi_norm x j


/-- Uniform tolerance for a neighborhood of one hyperbolic limit. -/
theorem Splits.stability {D : Operator J} (hD : Splits D)
    {T : ℝ} (hT : 0 < T) :
    ∃ d : ℝ, 0 < d ∧ ∀ᶠ A in 𝓝 D, Propagates A T d := by
  obtain ⟨q, hq, hq', hsplit⟩ := hD
  let d := (1-q)*T/2
  have hd : 0 < d := by unfold d; exact half_pos (mul_pos (sub_pos.mpr hq') hT)
  refine ⟨d, hd, ?_⟩
  filter_upwards [Metric.ball_mem_nhds D hd] with A hA
  intro x y hx hy j
  have hAD : ‖(A-D) x‖ ≤ d := calc
    _ ≤ ‖A-D‖ * ‖x‖ := (A-D).le_opNorm x
    _ ≤ ‖A-D‖ * 1 := mul_le_mul_of_nonneg_left hx (norm_nonneg _)
    _ ≤ d := by simpa [Metric.mem_ball, dist_eq_norm] using
      (show dist A D ≤ d from le_of_lt hA)
  have hres : ‖y - D x‖ ≤ 2*d := by
    calc
      _ ≤ ‖y - A x‖ + ‖A x - D x‖ := by
        simpa only [dist_eq_norm] using dist_triangle y (A x) (D x)
      _ ≤ d + d := add_le_add hy hAD
      _ = _ := (two_mul d).symm
  obtain ⟨hs, hu⟩ := hsplit x j
  obtain ⟨e₁, e₂⟩ := coord_le (y - D x) j
  change |(y j).1 - (D x j).1| ≤ _ at e₁
  change |(y j).2 - (D x j).2| ≤ _ at e₂
  constructor
  · intro hxj
    have h := hs.trans (mul_le_mul_of_nonneg_left hxj hq)
    have he := abs_sub_abs_le_abs_sub (y j).2 (D x j).2
    unfold d at hres
    linarith
  · intro hyj
    have he : |(D x j).1| ≤ T + 2*d := by
      have he' := abs_sub_abs_le_abs_sub (D x j).1 (y j).1
      rw [abs_sub_comm] at he'
      linarith
    have h := hu.trans (mul_le_mul_of_nonneg_left he hq)
    have hqd := mul_le_mul_of_nonneg_right hq'.le hd.le
    linarith [show 2*d = (1-q)*T by unfold d; ring]


theorem Regular.tails {A : ℤ → Operator J} (h : Regular A)
    {T : ℝ} (hT : 0 < T) :
    ∀ᶠ n : ℕ in atTop, ∀ i : ℤ, i ≤ -(n:ℤ) ∨ (n:ℤ) ≤ i →
      Propagates (A i) T (tol n) := by
  obtain ⟨L,hL,hL'⟩ := h.left
  obtain ⟨D,hD,hD'⟩ := h.right
  obtain ⟨d₁,h₁,h₁'⟩ := hL'.stability hT
  obtain ⟨d₂,h₂,h₂'⟩ := hD'.stability hT
  obtain ⟨l,hl⟩ := eventually_atBot.1 (hL.eventually h₁')
  obtain ⟨r,hr⟩ := eventually_atTop.1 (hD.eventually h₂')
  filter_upwards [small_tol h₁, small_tol h₂, eventually_ge_atTop l.natAbs,
    eventually_ge_atTop r.natAbs] with n hd₁ hd₂ hnl hnr
  rintro i (hi|hi)
  · exact (hl i (by omega)).mono hd₁
  · exact (hr i (by omega)).mono hd₂

private theorem forward {a b : ℤ} {p : ℤ → Prop} (ha : p a)
    (h : ∀ i, a ≤ i → i < b → p i → p (i+1)) :
    ∀ i, a ≤ i → i ≤ b → p i := by
  intro i
  induction i using Int.inductionOn' (b := a) with
  | zero => exact fun _ _ => ha
  | succ i hi ih =>
    intro _ hb
    exact h i hi (by omega) (ih hi (by omega))
  | pred i hi _ => intro h'; omega

private theorem backward {a b : ℤ} {p : ℤ → Prop} (hb : p b)
    (h : ∀ i, a ≤ i → i < b → p (i+1) → p i) :
    ∀ i, a ≤ i → i ≤ b → p i := by
  intro i
  induction i using Int.inductionOn' (b := b) with
  | zero => exact fun _ _ => hb
  | succ i hi _ => intro _ h'; omega
  | pred i hi ih =>
    intro ha _
    apply h (i-1) ha (by omega)
    simpa only [sub_add_cancel] using ih (by omega) hi


/-- A single truncation estimate. The first conjunct controls the two
outgoing components. The second turns incoming bounds into an estimate at
every node. -/
def Controls (A : ℤ → Operator J) (T : ℝ) (n : ℕ) : Prop :=
  ∀ l r : ℤ, l ≤ -(n:ℤ) → (n:ℤ)+1 ≤ r →
  ∀ x : ℤ → Space J, (∀ i, ‖x i‖ ≤ 1) →
    (∀ i, l ≤ i → i < r → ‖x (i+1) - A i (x i)‖ ≤ tol n) →
    (∀ j, |(x l j).1| ≤ T ∧ |(x r j).2| ≤ T) ∧
    ((∀ j, |(x l j).2| ≤ 1/2 ∧ |(x r j).1| ≤ 1/2) →
      ∀ i ∈ Icc l r, ‖x i‖ ≤ 1/2)

/-- Long truncations of one regular profile obey the two estimates
regardless of the ratio of the two half-lengths. -/
theorem Regular.control {A : ℤ → Operator J} (h : Regular A)
    {T : ℝ} (hT : 0 < T) (hT' : T ≤ 1/2) :
    ∀ᶠ n in atTop, Controls A T n := by
  obtain ⟨R,hR,hR'⟩ := ((h.tails hT).and (h.tails (by norm_num : (0:ℝ) < 1/2))).exists
  filter_upwards [cut_estimate h.kernel R hT, eventually_ge_atTop R] with n hn hn'
  intro l r hl hr x hx he
  have near : ∀ i ∈ Icc (-(R:ℤ)) R, ‖x i‖ ≤ T := by
    apply hn x hx
    rintro i ⟨hi,hi'⟩
    exact he i (by omega) (by omega)
  have hu (i : ℤ) (hi : l ≤ i) (hi' : i < r) (j : J) :
      (|(x (i+1) j).1| ≤ T → |(x i j).1| ≤ T) ∧
      (|(x (i+1) j).1| ≤ 1/2 → |(x i j).1| ≤ 1/2) := by
    by_cases hfar : i ≤ -(R:ℤ) ∨ (R:ℤ) ≤ i
    · have hs := (he i hi hi').trans (tol_anti hn')
      exact ⟨(hR i hfar _ _ (hx i) hs j).2, (hR' i hfar _ _ (hx i) hs j).2⟩
    · have hb := (coord_le (x i) j).1.trans (near i ⟨by omega, by omega⟩)
      exact ⟨fun _ => hb, fun _ => hb.trans hT'⟩
  have hs (i : ℤ) (hi : l ≤ i) (hi' : i < r) (j : J) :
      (|(x i j).2| ≤ T → |(x (i+1) j).2| ≤ T) ∧
      (|(x i j).2| ≤ 1/2 → |(x (i+1) j).2| ≤ 1/2) := by
    by_cases hfar : i ≤ -(R:ℤ) ∨ (R:ℤ) ≤ i
    · have hs := (he i hi hi').trans (tol_anti hn')
      exact ⟨(hR i hfar _ _ (hx i) hs j).1, (hR' i hfar _ _ (hx i) hs j).1⟩
    · have hb := (coord_le (x (i+1)) j).2.trans (near (i+1) ⟨by omega, by omega⟩)
      exact ⟨fun _ => hb, fun _ => hb.trans hT'⟩

  constructor
  · intro j
    have h₀ := near 0 ⟨by omega, by omega⟩
    exact ⟨backward (a := l) (b := 0) (p := fun i => |(x i j).1| ≤ T)
        ((coord_le _ j).1.trans h₀)
        (fun i hi _ => (hu i hi (by omega) j).1) l le_rfl (by omega),
      forward (a := 0) (b := r) (p := fun i => |(x i j).2| ≤ T)
        ((coord_le _ j).2.trans h₀)
        (fun i _ hi' => (hs i (by omega) hi' j).1) r (by omega) le_rfl⟩
  · rintro hin i ⟨hi,hi'⟩
    refine (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)).2 ?_
    intro j
    rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
    exact max_le
      (backward (a := l) (b := r) (p := fun i => |(x i j).1| ≤ 1/2)
        (hin j).2 (fun k hk hk' => (hu k hk hk' j).2) i hi hi')
      (forward (a := l) (b := r) (p := fun i => |(x i j).2| ≤ 1/2)
        (hin j).1 (fun k hk hk' => (hs k hk hk' j).2) i hi hi')

end Tails


/-- The two cuts are indexed by zero and one. -/
abbrev Slice (l r : ℕ) := ↥(Icc (-(l:ℤ)) ((r:ℤ)+1))

def first (l r : ℕ) : Slice l r := ⟨-(l:ℤ), le_rfl, by omega⟩

def last (l r : ℕ) : Slice l r := ⟨(r:ℤ)+1, by omega, le_rfl⟩

/-- Conversion to chronological coordinates of the finite trial. -/
def sliceEquiv (l r : ℕ) : Slice l r ≃ Fin (l+1+r+1) where
  toFun i := ⟨(i.val + l).toNat, by
    obtain ⟨h,h'⟩ := i.property
    omega⟩
  invFun i := ⟨(i.val:ℤ) - l, by omega, by omega⟩
  left_inv i := by
    obtain ⟨h,h'⟩ := i.property
    apply Subtype.ext
    change (((i.val + l).toNat:ℤ) - l) = i.val
    omega
  right_inv i := by
    apply Fin.ext
    change ((i.val:ℤ) - l + l).toNat = i.val
    omega

/-- The truncation lengths and profile of each edge in a finite itinerary. -/
structure Layout (K E : Type*) where
  kind : E → K
  left : E → ℕ
  right : E → ℕ

namespace Layout

variable {K E : Type*} (L : Layout K E)

/-- One copy of each active correction at each node of each edge. -/
abbrev States (J : K → Type*) :=
  ∀ e : E, Slice (L.left e) (L.right e) → Space (J (L.kind e))

/-- One pair per slot for all conditions at the middles and global ends. -/
abbrev Ends (J : K → Type*) := ∀ e : E, Space (J (L.kind e))

variable (J : K → Type*)

/-- Components estimated by propagating outward from the cuts. -/
def outgoing : L.States J →ₗ[ℝ] L.Ends J where
  toFun x e j := ((x e (first _ _) j).1, (x e (last _ _) j).2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Components determined by the joins and boundary conditions. -/
def incoming : L.States J →ₗ[ℝ] L.Ends J where
  toFun x e j := ((x e (last _ _) j).1, (x e (first _ _) j).2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl


/-- Extension by zero serves only to compare a finite edge with its full
profile. The recurrence is imposed exclusively between retained nodes. -/
def sample (e : E) (i : ℤ) : L.States J →ₗ[ℝ] Space (J (L.kind e)) :=
  if h : i ∈ Icc (-(L.left e:ℤ)) ((L.right e:ℤ)+1) then
    { toFun := fun x => x e ⟨i,h⟩, map_add':= fun _ _ => rfl, map_smul':= fun _ _ => rfl }
  else 0

theorem sample_eq (x : L.States J) (e : E) {i : ℤ}
    (hi : i ∈ Icc (-(L.left e:ℤ)) ((L.right e:ℤ)+1)) :
    L.sample J e i x = x e ⟨i,hi⟩ := by
  rw [sample, dite_eq_left hi]
  rfl

variable [Fintype E] [∀ k, Fintype (J k)]

theorem sample_bound (x : L.States J) (e : E) (i : ℤ) :
    ‖L.sample J e i x‖ ≤ ‖x‖ := by
  by_cases hi : i ∈ Icc (-(L.left e:ℤ)) ((L.right e:ℤ)+1)
  · rw [sample_eq L J x e hi]
    exact (norm_le_pi_norm (x e) _).trans (norm_le_pi_norm x e)
  · rw [sample, dite_eq_right hi]
    simp

theorem outgoing_bound (x : L.States J) : ‖L.outgoing J x‖ ≤ ‖x‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2
  intro e
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2
  intro j
  rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
  refine max_le ?_ ?_
  · exact (coord_le (x e (first _ _)) j).1.trans
      ((norm_le_pi_norm _ _).trans (norm_le_pi_norm x e))
  · exact (coord_le (x e (last _ _)) j).2.trans
      ((norm_le_pi_norm _ _).trans (norm_le_pi_norm x e))

variable (A : ∀ k, ℤ → Operator (J k))

/-- The corner row at the first node contains the pair of boundary
equations for the entire edge. Every other row is a recurrence, in
the receiving coordinates. This is square by construction. -/
def matrix (P : L.Ends J →L[ℝ] L.Ends J) : L.States J →ₗ[ℝ] L.States J :=
  LinearMap.pi fun e => LinearMap.pi fun i =>
    if i.val = -(L.left e:ℤ) then
      (LinearMap.proj e).comp (L.incoming J - P.toLinearMap.comp (L.outgoing J))
    else L.sample J e i.val -
      (A (L.kind e) (i.val-1)).toLinearMap.comp (L.sample J e (i.val-1))


variable (P : L.Ends J →L[ℝ] L.Ends J) (x : L.States J)

omit [Fintype E] in
theorem matrix_first (e : E) :
    L.matrix J A P x e (first _ _) = (L.incoming J x - P (L.outgoing J x)) e := by
  simp [matrix, first]

omit [Fintype E] in
theorem matrix_step (e : E) (i : ℤ)
    (hi : -(L.left e:ℤ) ≤ i) (hi' : i < (L.right e:ℤ)+1) :
    L.matrix J A P x e ⟨i+1, by omega, by omega⟩ =
    L.sample J e (i+1) x - A (L.kind e) i (L.sample J e i x) := by
  simp [matrix, show i+1 ≠ -(L.left e:ℤ) by omega]

theorem boundary_bound :
    ‖L.incoming J x - P (L.outgoing J x)‖ ≤ ‖L.matrix J A P x‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2
  intro e
  rw [← L.matrix_first J A P x e]
  exact (norm_le_pi_norm _ _).trans (norm_le_pi_norm _ e)

theorem recurrence_bound (e : E) (i : ℤ)
    (hi : -(L.left e:ℤ) ≤ i) (hi' : i < (L.right e:ℤ)+1) :
    ‖L.sample J e (i+1) x - A (L.kind e) i (L.sample J e i x)‖ ≤
      ‖L.matrix J A P x‖ := by
  rw [← L.matrix_step J A P x e i hi hi']
  exact (norm_le_pi_norm _ _).trans (norm_le_pi_norm _ e)


/-- Both half-stays at every edge have at least the indicated length. -/
def Long (n : ℕ) : Prop := ∀ e, n ≤ L.left e ∧ n ≤ L.right e

theorem two_pass {T : ℝ} (hT : 0 < T) {n : ℕ} (hlong : L.Long n)
    (hc : ∀ k, Controls (A k) T n)
    (hx : ‖x‖ ≤ 1) (he : ‖L.matrix J A P x‖ ≤ tol n) :
    ‖L.outgoing J x‖ ≤ T ∧ (‖L.incoming J x‖ ≤ 1/2 → ‖x‖ ≤ 1/2) := by
  have edge (e : E) :=
    (hc (L.kind e)) (-(L.left e:ℤ)) ((L.right e:ℤ)+1)
      (by have := (hlong e).1; omega) (by have := (hlong e).2; omega)
      (fun i => L.sample J e i x)
      (fun i => (L.sample_bound J x e i).trans hx)
      (fun i hi hi' => (L.recurrence_bound J A P x e i hi hi').trans he)
  have hleft (e : E) : L.sample J e (-(L.left e:ℤ)) x = x e (first _ _) :=
    L.sample_eq J x e (first _ _).property
  have hright (e : E) : L.sample J e ((L.right e:ℤ)+1) x = x e (last _ _) :=
    L.sample_eq J x e (last _ _).property
  constructor
  · apply (pi_norm_le_iff_of_nonneg hT.le).2
    intro e
    apply (pi_norm_le_iff_of_nonneg hT.le).2
    intro j
    rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, max_le_iff]
    have h := (edge e).1 j
    rw [hleft, hright] at h
    exact h
  · intro hin
    have hhalf : (0:ℝ) ≤ 1/2 := by norm_num
    apply (pi_norm_le_iff_of_nonneg hhalf).2
    intro e
    apply (pi_norm_le_iff_of_nonneg hhalf).2
    intro i
    rw [← L.sample_eq J x e i.property]
    refine (edge e).2 (fun j => ?_) i.val i.property
    rw [hleft, hright]
    obtain ⟨h₁,h₂⟩ := coord_le (L.incoming J x e) j
    have hb := (norm_le_pi_norm _ e).trans hin
    exact ⟨h₂.trans hb, h₁.trans hb⟩


/-- A bound on the transmission map alone suffices, without any small
coupling assumption at common internal marks. -/
theorem unit_lower {T : ℝ} (hT : 0 < T) {n : ℕ} (hlong : L.Long n)
    (hc : ∀ k, Controls (A k) T n)
    (hsmall : tol n + ‖P‖ * T ≤ 1/2) (hx : ‖x‖ = 1) :
    tol n < ‖L.matrix J A P x‖ := by
  by_contra! he
  obtain ⟨hout, hfull⟩ := L.two_pass J A P x hT hlong hc hx.le he
  have hin : ‖L.incoming J x‖ ≤ 1/2 := by
    calc
      _ ≤ ‖L.incoming J x - P (L.outgoing J x)‖ + ‖P (L.outgoing J x)‖ :=
        norm_le_norm_sub_add _ _
      _ ≤ tol n + ‖P‖ * T := add_le_add ((L.boundary_bound J A P x).trans he)
        ((P.le_opNorm _).trans (mul_le_mul_of_nonneg_left hout (norm_nonneg _)))
      _ ≤ _ := hsmall
  linarith [hfull hin]

/-- Coercivity on the whole finite system, in the weighted sup norm. -/
theorem lower {T : ℝ} (hT : 0 < T) {n : ℕ} (hlong : L.Long n)
    (hc : ∀ k, Controls (A k) T n)
    (hsmall : tol n + ‖P‖ * T ≤ 1/2) :
    tol n * ‖x‖ ≤ ‖L.matrix J A P x‖ := by
  by_cases hz : x = 0
  · simp [hz]
  have hxp := norm_pos_iff.mpr hz
  have hx : ‖‖x‖⁻¹ • x‖ = 1 := by
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hxp.le, inv_mul_cancel₀ hxp.ne']
  have h := L.unit_lower J A P _ hT hlong hc hsmall hx
  rw [map_smul, norm_smul, norm_inv, Real.norm_of_nonneg hxp.le,
    ← div_eq_inv_mul] at h
  exact (lt_div_iff₀ hxp).mp h |>.le

end Layout


/-- Compactness and tail hyperbolicity are used only for the fixed finite
list of profiles. The threshold is chosen before any length or network. -/
theorem common_threshold {K : Type*} [Finite K] {J : K → Type*}
    [∀ k, Fintype (J k)] {A : ∀ k, ℤ → Operator (J k)}
    (hA : ∀ k, Regular (A k)) {B : ℝ} (hB : 0 ≤ B) :
    ∃ n : ℕ, ∃ T : ℝ, 0 < T ∧ tol n + B * T ≤ 1/2 ∧ ∀ k, Controls (A k) T n := by
  let T := 1 / (4 * (B+1))
  have hT : 0 < T := by unfold T; positivity
  have hT' : T ≤ 1/2 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hT'' : B * T ≤ 1/4 := by
    have h₁ : 0 < 4 * (B+1) := by positivity
    unfold T
    rw [← mul_div_assoc, div_le_iff₀ h₁]
    linarith
  have hgood : ∀ᶠ n : ℕ in atTop, ∀ k, Controls (A k) T n :=
    eventually_all.mpr fun k => (hA k).control hT hT'
  obtain ⟨n, hn, hn'⟩ := (hgood.and (small_tol (by norm_num : (0:ℝ) < 1/4))).exists
  exact ⟨n, T, hT, by linarith, hn⟩

/-- Lower estimates on a square finite system yield an actual bounded
linear inverse with the reciprocal norm bound. -/
theorem inverse_of_lower {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (M : V →ₗ[ℝ] V) {c : ℝ} (hc : 0 < c)
    (hl : ∀ x, c * ‖x‖ ≤ ‖M x‖) :
    ∃ F : V ≃L[ℝ] V, (∀ x, F x = M x) ∧ ‖F.symm.toContinuousLinearMap‖ ≤ c⁻¹ := by
  have hinj : Function.Injective M := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro x hx
    by_contra hne
    have h := (mul_pos hc (norm_pos_iff.mpr hne)).trans_le (hl x)
    rw [hx, norm_zero] at h
    exact lt_irrefl _ h
  let F := (LinearEquiv.ofBijective M
    ⟨hinj, LinearMap.surjective_of_injective hinj⟩).toContinuousLinearEquiv
  refine ⟨F, fun _ => rfl, ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hc.le) ?_⟩
  intro y
  have h : c * ‖F.symm y‖ ≤ ‖F (F.symm y)‖ := hl (F.symm y)
  rw [F.apply_symm_apply] at h
  exact (le_inv_mul_iff₀ hc).mpr h

universe u

/-- The matching inverse is uniform over arbitrary finite networks. At the
global ends and for every external component, a line near the prescribed
axis is a scalar graph over its outgoing component. At a middle the two
opposite rows of the transmission map carry reciprocal changes of scale. -/
theorem uniform_inverse {K : Type*} [Finite K] {J : K → Type*}
    [∀ k, Fintype (J k)] {A : ∀ k, ℤ → Operator (J k)}
    (hA : ∀ k, Regular (A k)) {B : ℝ} (hB : 0 ≤ B) :
    ∃ n : ℕ, ∃ C : ℝ, 0 < C ∧
      ∀ (E : Type u) [Fintype E] (L : Layout K E), L.Long n →
      ∀ P : L.Ends J →L[ℝ] L.Ends J, ‖P‖ ≤ B →
      ∃ F : L.States J ≃L[ℝ] L.States J,
        (∀ x, F x = L.matrix J A P x) ∧ ‖F.symm.toContinuousLinearMap‖ ≤ C := by
  obtain ⟨n, T, hT, hb, hc⟩ := common_threshold hA hB
  refine ⟨n, (tol n)⁻¹, inv_pos.mpr (tol_pos _), ?_⟩
  intro E _ L hL P hP
  have hP' := add_le_add (le_refl (tol n)) (mul_le_mul_of_nonneg_right hP hT.le)
  exact inverse_of_lower (L.matrix J A P) (tol_pos n)
    (fun x => L.lower J A P x hT hL hc (hP'.trans hb))


namespace Layout

variable {K E : Type*} [Fintype E] (L : Layout K E)
    (J : K → Type*) [∀ k, Fintype (J k)]
    (A : ∀ k, ℤ → Operator (J k))

/-- Varying the lines changes only the boundary rows. -/
theorem matrix_difference (P Q : L.Ends J →L[ℝ] L.Ends J) (x : L.States J) :
    ‖L.matrix J A P x - L.matrix J A Q x‖ ≤ ‖Q-P‖ * ‖x‖ := by
  have hn : 0 ≤ ‖Q-P‖ * ‖x‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  apply (pi_norm_le_iff_of_nonneg hn).2
  intro e
  apply (pi_norm_le_iff_of_nonneg hn).2
  intro i
  rw [Pi.sub_apply, Pi.sub_apply]
  by_cases h : i.val = -(L.left e:ℤ)
  · have hi : i = first _ _ := Subtype.ext h
    rw [hi, matrix_first, matrix_first, ← Pi.sub_apply, sub_sub_sub_cancel_left]
    exact (norm_le_pi_norm ((Q-P) (L.outgoing J x)) e).trans
      (((Q-P).le_opNorm _).trans
        (mul_le_mul_of_nonneg_left (L.outgoing_bound J x) (norm_nonneg _)))
  · simpa [matrix, h] using hn

theorem solution_difference {T : ℝ} (hT : 0 < T) {n : ℕ} (hL : L.Long n)
    (hc : ∀ k, Controls (A k) T n)
    {P Q : L.Ends J →L[ℝ] L.Ends J} (hp : tol n + ‖P‖ * T ≤ 1/2)
    {x x' y y' : L.States J}
    (hx : L.matrix J A P x = y) (hx' : L.matrix J A Q x' = y') :
    ‖x-x'‖ ≤ (tol n)⁻¹ * (‖y-y'‖ + ‖Q-P‖ * ‖x'‖) := by
  apply (le_inv_mul_iff₀ (tol_pos n)).2
  have h := L.lower J A P (x-x') hT hL hc hp
  rw [map_sub, hx] at h
  apply h.trans
  calc
    _ ≤ ‖y-y'‖ + ‖y'-L.matrix J A P x'‖ := by
      simpa only [dist_eq_norm] using dist_triangle y y' (L.matrix J A P x')
    _ ≤ _ := by
      rw [← hx', norm_sub_rev (L.matrix J A Q x') (L.matrix J A P x')]
      exact add_le_add le_rfl (L.matrix_difference J A P Q x')

/-- Continuous boundary and forcing data give continuous solutions even
when all the boundary lines vary with the trial point. -/
theorem solution_continuous {T : ℝ} (hT : 0 < T) {n : ℕ} (hL : L.Long n)
    (hc : ∀ k, Controls (A k) T n) {W : Type*} [TopologicalSpace W]
    {P : W → L.Ends J →L[ℝ] L.Ends J} {x y : W → L.States J}
    (hp : ∀ t, tol n + ‖P t‖ * T ≤ 1/2)
    (hP : Continuous P) (hy : Continuous y)
    (hxy : ∀ t, L.matrix J A (P t) (x t) = y t) : Continuous x := by
  rw [continuous_iff_continuousAt]
  intro t
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have hm : Continuous (fun u =>
      (tol n)⁻¹ * (‖y u-y t‖ + ‖P t-P u‖ * ‖x t‖)) :=
    continuous_const.mul ((hy.sub continuous_const).norm.add
      ((continuous_const.sub hP).norm.mul continuous_const))
  have hz : Tendsto (fun u => (tol n)⁻¹ * (‖y u-y t‖ + ‖P t-P u‖ * ‖x t‖))
      (𝓝 t) (𝓝 0) := by
    simpa using hm.tendsto t
  exact squeeze_zero (fun _ => norm_nonneg _) (fun u =>
    L.solution_difference J A hT hL hc (hp u) (hxy u) (hxy t)) hz

end Layout


/-- Version directly applied to the finite continuous update. -/
theorem uniform_solve {K : Type*} [Finite K] {J : K → Type*}
    [∀ k, Fintype (J k)] {A : ∀ k, ℤ → Operator (J k)}
    (hA : ∀ k, Regular (A k)) {B : ℝ} (hB : 0 ≤ B) :
    ∃ n : ℕ, ∃ C : ℝ, 0 < C ∧
      ∀ (E : Type u) [Fintype E] (L : Layout K E), L.Long n →
      ∀ (W : Type*) [TopologicalSpace W] (P : W → L.Ends J →L[ℝ] L.Ends J)
        (y : W → L.States J), (∀ t, ‖P t‖ ≤ B) → Continuous P → Continuous y →
      ∃ x : W → L.States J, Continuous x ∧
        ∀ t, L.matrix J A (P t) (x t) = y t ∧ ‖x t‖ ≤ C * ‖y t‖ ∧
          ∀ z, L.matrix J A (P t) z = y t → z = x t := by
  obtain ⟨n, T, hT, hb, hc⟩ := common_threshold hA hB
  refine ⟨n, (tol n)⁻¹, inv_pos.mpr (tol_pos _), ?_⟩
  intro E _ L hL W _ P y hbound hP hy
  have hp (t : W) : tol n + ‖P t‖ * T ≤ 1/2 :=
    (add_le_add (le_refl _) (mul_le_mul_of_nonneg_right (hbound t) hT.le)).trans hb
  choose F hF hnorm using fun t => inverse_of_lower (L.matrix J A (P t)) (tol_pos n)
    (fun x => L.lower J A (P t) x hT hL hc (hp t))
  let x (t : W) := (F t).symm (y t)
  have hx (t : W) : L.matrix J A (P t) (x t) = y t := by
    rw [← hF t]
    exact (F t).apply_symm_apply (y t)
  refine ⟨x, L.solution_continuous J A hT hL hc hp hP hy hx, fun t => ⟨hx t, ?_, ?_⟩⟩
  · exact ((F t).symm.toContinuousLinearMap.le_opNorm (y t)).trans
      (mul_le_mul_of_nonneg_right (hnorm t) (norm_nonneg _))
  · intro z hz
    apply (F t).injective
    rw [hF t, hF t, hz, hx]


namespace Layout

variable {K E : Type*} [Fintype E] (L : Layout K E)
    (J : K → Type*) [∀ k, Fintype (J k)]

/-- One outgoing scalar. The unstable endpoint is the left end and the
stable endpoint the right. -/
structure Port where
  edge : E
  slot : J (L.kind edge)
  unstable : Bool

def read (p : L.Port J) (z : L.Ends J) : ℝ :=
  if p.unstable then (z p.edge p.slot).1 else (z p.edge p.slot).2

theorem read_bound (p : L.Port J) (z : L.Ends J) :
    |L.read J p z| ≤ ‖z‖ := by
  have h := coord_le (z p.edge) p.slot
  have hb := norm_le_pi_norm z p.edge
  unfold read
  split
  · exact h.1.trans hb
  · exact h.2.trans hb

/-- Two scalar rows per slot. For the right end one reads the next
left unstable or, for a line condition, the same right stable. For
the left end one reads the preceding right stable or the same left
unstable. -/
abbrev Wiring :=
  ∀ (e : E), J (L.kind e) → L.Port J × L.Port J

def route (w : L.Wiring J) (c : L.Ends J) : L.Ends J →L[ℝ] L.Ends J :=
  LinearMap.toContinuousLinearMap {
    toFun := fun z e j =>
      ((c e j).1 * L.read J (w e j).1 z, (c e j).2 * L.read J (w e j).2 z)
    map_add' := by
      intro z z'
      funext e j
      simp only [Pi.add_apply, Prod.fst_add, Prod.snd_add, Prod.mk_add_mk, read]
      split_ifs <;> simp [mul_add]
    map_smul' := by
      intro a z
      funext e j
      simp only [RingHom.id_apply, Pi.smul_apply, Prod.smul_mk, read]
      split_ifs <;> simp [mul_left_comm] }

@[simp] theorem route_apply (w : L.Wiring J) (c z : L.Ends J)
    (e : E) (j : J (L.kind e)) :
    L.route J w c z e j =
      ((c e j).1 * L.read J (w e j).1 z, (c e j).2 * L.read J (w e j).2 z) := rfl

theorem route_bound (w : L.Wiring J) (c : L.Ends J) :
    ‖L.route J w c‖ ≤ ‖c‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro z
  have h := mul_nonneg (norm_nonneg c) (norm_nonneg z)
  apply (pi_norm_le_iff_of_nonneg h).2
  intro e
  apply (pi_norm_le_iff_of_nonneg h).2
  intro j
  rw [route_apply, Prod.norm_def]
  simp only [Real.norm_eq_abs, abs_mul]
  have h₁ := coord_le (c e) j
  have h₂ := norm_le_pi_norm c e
  exact max_le
    (mul_le_mul (h₁.1.trans h₂) (L.read_bound J _ z) (abs_nonneg _) (norm_nonneg _))
    (mul_le_mul (h₁.2.trans h₂) (L.read_bound J _ z) (abs_nonneg _) (norm_nonneg _))

theorem route_continuous (w : L.Wiring J) : Continuous (L.route J w) := by
  let F : L.Ends J →ₗ[ℝ] (L.Ends J →L[ℝ] L.Ends J) := {
    toFun := L.route J w
    map_add' := by
      intro a b
      apply ContinuousLinearMap.ext
      intro z
      funext e j
      simp [add_mul, Prod.mk_add_mk]
    map_smul' := by
      intro a b
      apply ContinuousLinearMap.ext
      intro z
      funext e j
      simp [mul_assoc, Prod.smul_mk] }
  exact F.continuous_of_finiteDimensional

end Layout


/-- Exact rows for the two incident edges at a shared internal mark.
Here `a` and `b` are the two positive internal weights. -/
theorem join_rows {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (x y d : Plane) :
    a • x - b • y = d ↔
      x.1 - (b/a) * y.1 = d.1 / a ∧ y.2 - (a/b) * x.2 = -d.2 / b := by
  simp only [Prod.ext_iff, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul]
  apply and_congr
  · field_simp
  · field_simp
    constructor <;> intro h <;> linarith

theorem join_data {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (d : Plane) :
    |d.1 / a| ≤ ‖d‖ / min a b ∧ |-d.2 / b| ≤ ‖d‖ / min a b := by
  rw [abs_div, abs_div, abs_neg, abs_of_pos ha, abs_of_pos hb]
  have hmin := lt_min ha hb
  exact ⟨div_le_div₀ (norm_nonneg _) (by simpa using norm_fst_le d)
      hmin (min_le_left a b),
    div_le_div₀ (norm_nonneg _) (by simpa using norm_snd_le d)
      hmin (min_le_right a b)⟩

/-- A perpendicular projection in an adapted frame is a linear form
`b u + c s`. The left end is close to the unstable axis, so `c` is
nonzero. At the right end the roles of the two components are exchanged. -/
theorem line_row {a b c : ℝ} (ha : 0 < a) (hc : c ≠ 0) (u s d : ℝ) :
    a * (b*u + c*s) = d ↔ s - (-b/c) * u = d / (a*c) := by
  field_simp
  constructor <;> intro h <;> linarith

theorem line_row_limit {ι : Type*} {l : Filter ι} {b c : ι → ℝ}
    {d : ℝ} (hb : Tendsto b l (𝓝 0)) (hc : Tendsto c l (𝓝 d)) (hd : d ≠ 0) :
    Tendsto (fun i => -b i / c i) l (𝓝 0) ∧
      ∀ᶠ i in l, |d|/2 ≤ |c i| := by
  have h := hb.neg.div hc hd
  rw [neg_zero, zero_div] at h
  refine ⟨h, ?_⟩
  exact hc.abs.eventually (le_mem_nhds (half_lt_self (abs_pos.mpr hd)))


end Kirchhoff.Cascade.UniformInverse
