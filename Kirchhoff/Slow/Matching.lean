module

public import Kirchhoff.Dynamics.LinearInverse
public import Kirchhoff.Slow.Discretize
public import Kirchhoff.Slow.Increments
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Mathlib.Topology.MetricSpace.Contracting
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Order.Int.LeastGreatest
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# Block matching for the slow passage

The fast variable is measured in units of ε. The estimates below allow a
fast-to-slow derivative of order one before the change of scale.
-/

noncomputable section

open Filter Set
open scoped NNReal Topology

namespace Kirchhoff.Slow.Matching

variable {Z V : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup V]
variable {ε M C C₀ : ℝ}

/-- The two radii for the unscaled deviations. -/
def Box (ε M : ℝ) (x : Z × V) : Prop :=
  ‖x.1‖ ≤ M * ε ^ 2 ∧ ‖x.2‖ ≤ M * ε

/-- Bounds on an output difference `y` in terms of the input difference `x`. -/
def Rows (ε C : ℝ) (x y : Z × V) : Prop :=
  ‖y.1‖ ≤ C * ε ^ 2 * (‖x.1‖ + ‖x.2‖) ∧
  ‖y.2‖ ≤ C * (‖x.1‖ + ε * ‖x.2‖)

/-- The same numerical conditions work for any of the three codes. -/
structure Small (ε C : ℝ) : Prop where
  pos : 0 < ε
  le_one : ε ≤ 1
  nonneg : 0 ≤ C
  bound : 4 * C * ε ≤ 1

/-- Choose the detuning after the uniform constants have been fixed. -/
theorem small_eventually (hC : 0 ≤ C) : ∀ᶠ ε in 𝓝[>] (0 : ℝ), Small ε C := by
  have h : Tendsto (fun ε : ℝ => 4 * C * ε) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := 4 * C)).mul
      (tendsto_id.mono_left (nhdsWithin_le_nhds (a := (0 : ℝ)) (s := Ioi 0)))
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (zero_lt_one' ℝ)), h.eventually (gt_mem_nhds zero_lt_one)]
    with ε hε hε' he
  exact ⟨hε, le_of_lt hε', hC, le_of_lt he⟩

def scale (ε : ℝ) (x : Z × V) : Z × V := (ε⁻¹ • x.1, x.2)
def unscale (ε : ℝ) (x : Z × V) : Z × V := (ε • x.1, x.2)

omit [NormedAddCommGroup V] in
theorem scale_unscale (hε : 0 < ε) (x : Z × V) : scale ε (unscale ε x) = x := by
  simp [scale, unscale, inv_smul_smul₀ hε.ne']

omit [NormedAddCommGroup V] in
theorem unscale_scale (hε : 0 < ε) (x : Z × V) : unscale ε (scale ε x) = x := by
  simp [scale, unscale, smul_inv_smul₀ hε.ne']

theorem scale_sub (ε : ℝ) (x y : Z × V) :
    scale ε (x - y) = scale ε x - scale ε y := by
  simp [scale, smul_sub]

theorem scale_le_iff (hε : 0 < ε) (x : Z × V) (r : ℝ) :
    ‖scale ε x‖ ≤ r ↔ ‖x.1‖ ≤ ε * r ∧ ‖x.2‖ ≤ r := by
  rw [norm_prod_le_iff]
  simp only [scale, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hε,
    inv_mul_le_iff₀ hε]

theorem box_iff (hε : 0 < ε) (x : Z × V) :
    Box ε M x ↔ ‖scale ε x‖ ≤ M * ε := by
  rw [scale_le_iff hε, show ε * (M * ε) = M * ε ^ 2 by ring]
  rfl

theorem Rows.scaled {x y : Z × V} (h : Rows ε C x y)
    (hε : 0 < ε) (hε' : ε ≤ 1) (hC : 0 ≤ C) :
    ‖scale ε y‖ ≤ (2 * C * ε) * ‖scale ε x‖ := by
  obtain ⟨hz, hv⟩ := (scale_le_iff hε x _).mp le_rfl
  have hzn := hz.trans (mul_le_of_le_one_left (norm_nonneg _) hε')
  apply (scale_le_iff hε y _).mpr
  constructor
  · calc
      ‖y.1‖ ≤ C * ε ^ 2 * (‖x.1‖ + ‖x.2‖) := h.1
      _ ≤ C * ε ^ 2 * (‖scale ε x‖ + ‖scale ε x‖) := by gcongr
      _ = _ := by ring
  · calc
      ‖y.2‖ ≤ C * (‖x.1‖ + ε * ‖x.2‖) := h.2
      _ ≤ C * (ε * ‖scale ε x‖ + ε * ‖scale ε x‖) := by
        exact mul_le_mul_of_nonneg_left (add_le_add hz (mul_le_mul_of_nonneg_left hv hε.le)) hC
      _ = _ := by ring

theorem Rows.half {x y : Z × V} (h : Rows ε C x y) (hs : Small ε C) :
    ‖scale ε y‖ ≤ 1 / 2 * ‖scale ε x‖ :=
  (h.scaled hs.pos hs.le_one hs.nonneg).trans
    (mul_le_mul_of_nonneg_right (by linarith [hs.bound]) (norm_nonneg _))

/-- No bounded linearized solution survives the change of scale. -/
theorem Rows.zero {x : Z × V} (h : Rows ε C x x) (hs : Small ε C) : x = 0 := by
  have hx : scale ε x = 0 := norm_le_zero_iff.mp (by linarith [h.half hs])
  rw [← unscale_scale hs.pos x, hx]
  simp [unscale]

variable {F : Z × V → Z × V}

/-- The coefficient at zero is uniform before choosing the radius M. The
difference bound may depend on M. -/
structure Estimates (F : Z × V → Z × V) (ε M C₀ C : ℝ) : Prop where
  origin : Box ε C₀ (F 0)
  diff : ∀ x y, Box ε M x → Box ε M y → Rows ε C (x - y) (F x - F y)

omit [NormedSpace ℝ Z] in
theorem Estimates.origin_nonneg (h : Estimates F ε M C₀ C) (hε : 0 < ε) : 0 ≤ C₀ :=
  nonneg_of_mul_nonneg_left ((norm_nonneg _).trans h.origin.2) hε

omit [NormedSpace ℝ Z] in
theorem box_zero (hM : 0 ≤ M) (hε : 0 ≤ ε) : Box ε M (0 : Z × V) := by
  simp only [Box, Prod.fst_zero, Prod.snd_zero, norm_zero]
  exact ⟨by positivity, by positivity⟩

/-- Strict inclusion is useful for taking directional derivatives at the solution. -/
theorem Estimates.interior (h : Estimates F ε M C₀ C)
    (hs : Small ε C) (hM : 2 * C₀ < M) {x : Z × V} (hx : Box ε M x) :
    ‖scale ε (F x)‖ < M * ε := by
  have hM' : 0 ≤ M := by linarith [h.origin_nonneg hs.pos]
  have hdiff := (h.diff x 0 hx (box_zero hM' hs.pos.le)).half hs
  rw [sub_zero, scale_sub] at hdiff
  have h₀ := (box_iff hs.pos _).mp h.origin
  have hx' := (box_iff hs.pos _).mp hx
  calc
    ‖scale ε (F x)‖ ≤ ‖scale ε (F x) - scale ε (F 0)‖ + ‖scale ε (F 0)‖ :=
      norm_le_norm_sub_add _ _
    _ ≤ 1 / 2 * ‖scale ε x‖ + C₀ * ε := add_le_add hdiff h₀
    _ < M * ε := by linarith [mul_lt_mul_of_pos_right hM hs.pos]

theorem Estimates.unique (h : Estimates F ε M C₀ C) (hs : Small ε C)
    {x y : Z × V} (hx : Box ε M x) (hy : Box ε M y)
    (hfx : F x = x) (hfy : F y = y) : x = y := by
  have hd := h.diff x y hx hy
  rw [hfx, hfy] at hd
  exact sub_eq_zero.mp (hd.zero hs)

/-- Existence in the original variables, together with convergence from zero.
The latter transports closed invariant conditions to the matched orbit. -/
theorem Estimates.fixedPoint_and_tendsto [CompleteSpace Z] [CompleteSpace V]
    (h : Estimates F ε M C₀ C) (hs : Small ε C) (hM : 2 * C₀ < M) :
    ∃ x, Box ε M x ∧ F x = x ∧ Tendsto (fun n : ℕ => F^[n] 0) atTop (𝓝 x) := by
  let s := Metric.closedBall (0 : Z × V) (M * ε)
  let g : Z × V → Z × V := fun z => scale ε (F (unscale ε z))
  have hm : ∀ z, z ∈ s ↔ ‖z‖ ≤ M * ε := fun z => by
    rw [Metric.mem_closedBall, dist_zero_right]
  have hu : ∀ z ∈ s, Box ε M (unscale ε z) := by
    intro z hz
    rw [box_iff hs.pos, scale_unscale hs.pos]
    exact (hm z).mp hz
  have hg : MapsTo g s s := fun z hz => (hm _).mpr (h.interior hs hM (hu z hz)).le
  have hc : ContractingWith (1 / 2 : ℝ≥0) (hg.restrict g s s) := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul ?_⟩
    intro x y
    change dist (g x.val) (g y.val) ≤ ((1 / 2 : ℝ≥0) : ℝ) * dist x.val y.val
    have hd := (h.diff _ _ (hu x.val x.property) (hu y.val y.property)).half hs
    rw [scale_sub, scale_sub, scale_unscale hs.pos, scale_unscale hs.pos] at hd
    rw [dist_eq_norm, dist_eq_norm]
    norm_num
    exact hd
  have hM' : 0 ≤ M := by linarith [h.origin_nonneg hs.pos]
  have hz : (0 : Z × V) ∈ s := (hm _).mpr (by rw [norm_zero]; exact mul_nonneg hM' hs.pos.le)
  obtain ⟨z, hzs, hgz, htz, _⟩ := ContractingWith.exists_fixedPoint'
    Metric.isClosed_closedBall.isComplete hg hc hz (edist_ne_top _ _)
  refine ⟨unscale ε z, hu z hzs, ?_, ?_⟩
  · have hh := congrArg (unscale ε) hgz.eq
    simpa only [g, unscale_scale hs.pos] using hh
  · have hu' : Continuous (unscale ε : Z × V → Z × V) :=
      (continuous_const.smul continuous_fst).prodMk continuous_snd
    have iter (n : ℕ) : unscale ε (g^[n] 0) = F^[n] 0 := by
      induction n with
      | zero => simp [unscale]
      | succ n ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
        change unscale ε (scale ε (F (unscale ε (g^[n] 0)))) = _
        rw [unscale_scale hs.pos, ih]
    exact ((hu'.tendsto _).comp htz).congr iter

theorem Estimates.existsUnique_fixedPoint [CompleteSpace Z] [CompleteSpace V]
    (h : Estimates F ε M C₀ C) (hs : Small ε C) (hM : 2 * C₀ < M) :
    ∃! x, Box ε M x ∧ F x = x := by
  obtain ⟨x, hx, hf, _⟩ := h.fixedPoint_and_tendsto hs hM
  exact ⟨x, ⟨hx, hf⟩, fun _ hy => h.unique hs hy.1 hx hy.2 hf⟩

section Variations

variable [NormedSpace ℝ V]

theorem Rows.smul {x y : Z × V} (h : Rows ε C x y) (t : ℝ) :
    Rows ε C (t • x) (t • y) := by
  have hf := mul_le_mul_of_nonneg_left h.1 (norm_nonneg t)
  have hs := mul_le_mul_of_nonneg_left h.2 (norm_nonneg t)
  simp only [Rows, Prod.smul_fst, Prod.smul_snd, norm_smul]
  constructor <;> linarith

/-- Obtain the tangent estimate from the two rows using only differentiability
along one curve. No global differentiability of a substitution on sequences is needed. -/
theorem Estimates.variation (h : Estimates F ε M C₀ C)
    {g : ℝ → Z × V} {a b : Z × V} (hg : HasDerivAt g a 0)
    (hFg : HasDerivAt (fun t => F (g t)) b 0)
    (hball : ∀ᶠ t in 𝓝 (0 : ℝ), Box ε M (g t)) :
    Rows ε C a b := by
  have hrow : ∀ᶠ t : ℝ in 𝓝[≠] (0 : ℝ),
      Rows ε C (t⁻¹ • (g (0 + t) - g 0)) (t⁻¹ • (F (g (0 + t)) - F (g 0))) := by
    filter_upwards [hball.filter_mono nhdsWithin_le_nhds] with t ht
    simp only [zero_add]
    exact (h.diff _ _ ht hball.self_of_nhds).smul t⁻¹
  have h₁ := hg.tendsto_slope_zero
  have h₂ := hFg.tendsto_slope_zero
  constructor
  · exact le_of_tendsto_of_tendsto h₂.fst_nhds.norm
      (tendsto_const_nhds.mul (h₁.fst_nhds.norm.add h₁.snd_nhds.norm)) (hrow.mono fun _ hr => hr.1)
  · exact le_of_tendsto_of_tendsto h₂.snd_nhds.norm
      (tendsto_const_nhds.mul (h₁.fst_nhds.norm.add (tendsto_const_nhds.mul h₁.snd_nhds.norm)))
      (hrow.mono fun _ hr => hr.2)

/-- The tested full variation has no nonzero retained coordinates. -/
theorem Estimates.tangent_zero (h : Estimates F ε M C₀ C)
    (hs : Small ε C) (hM : 2 * C₀ < M) {g : ℝ → Z × V} {a : Z × V}
    (hx : Box ε M (g 0)) (hfix : F (g 0) = g 0)
    (hg : HasDerivAt g a 0) (hFg : HasDerivAt (fun t => F (g t)) a 0) :
    a = 0 := by
  apply Rows.zero _ hs
  apply h.variation hg hFg
  have hi := h.interior hs hM hx
  rw [hfix] at hi
  have hc : Continuous (scale ε : Z × V → Z × V) :=
    (continuous_const.smul continuous_fst).prodMk continuous_snd
  have hl := ((hc.tendsto _).comp hg.continuousAt).norm
  exact (hl.eventually (gt_mem_nhds hi)).mono fun t ht => (box_iff hs.pos _).mpr (le_of_lt ht)

end Variations

/-! ## The elementary hits inside each block -/

/-- A strictly increasing sequence of signed hit indices on the whole line.
There is no endpoint at which a partial block is silently discarded. -/
structure Partition where
  start : ℤ → ℤ
  strict : StrictMono start

namespace Partition

variable (s : Partition)

theorem next (k : ℤ) : s.start k < s.start (k + 1) := s.strict (by omega)

theorem grows (k : ℤ) (n : ℕ) : s.start k + n ≤ s.start (k + n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have := s.next (k + n)
    rw [Nat.cast_succ, ← add_assoc k]
    omega

/-- The half-open blocks partition all hits, including negative hits. -/
theorem cover (i : ℤ) : ∃ k : ℤ, s.start k ≤ i ∧ i < s.start (k + 1) := by
  have hbound : ∃ b : ℤ, ∀ k, s.start k ≤ i → k ≤ b := by
    let n := (i - s.start 0 + 1).toNat
    have h := s.grows 0 n
    rw [zero_add] at h
    refine ⟨n, fun k hk => s.strict.le_iff_le.mp ?_⟩
    have hn : i - s.start 0 + 1 ≤ (n : ℤ) := Int.self_le_toNat _
    omega
  have hsome : ∃ k : ℤ, s.start k ≤ i := by
    let n := (s.start 0 - i).toNat
    have h := s.grows (-n) n
    rw [neg_add_cancel] at h
    have hn : s.start 0 - i ≤ (n : ℤ) := Int.self_le_toNat _
    exact ⟨-n, by omega⟩
  obtain ⟨k, hk, hk'⟩ := Int.exists_greatest_of_bdd hbound hsome
  refine ⟨k, hk, lt_of_not_ge fun h => ?_⟩
  have := hk' (k + 1) h
  omega

def block (i : ℤ) : ℤ := (s.cover i).choose
def length (k : ℤ) : ℕ := (s.start (k + 1) - s.start k).toNat
def offset (i : ℤ) : ℕ := (i - s.start (s.block i)).toNat

theorem bounds (i : ℤ) :
    s.start (s.block i) ≤ i ∧ i < s.start (s.block i + 1) :=
  (s.cover i).choose_spec

theorem block_of_mem {i k : ℤ} (h₁ : s.start k ≤ i) (h₂ : i < s.start (k + 1)) :
    s.block i = k := by
  have h := s.bounds i
  have hl := s.strict.lt_iff_lt.mp (h₁.trans_lt h.2)
  have hr := s.strict.lt_iff_lt.mp (h.1.trans_lt h₂)
  omega

theorem length_pos (k : ℤ) : 0 < s.length k := by
  have := s.next k
  unfold length
  omega

theorem at_end (k : ℤ) : s.start k + s.length k = s.start (k + 1) := by
  have := s.next k
  unfold length
  omega

theorem at_offset (i : ℤ) : s.start (s.block i) + s.offset i = i := by
  have := s.bounds i
  unfold offset
  omega

theorem offset_lt (i : ℤ) : s.offset i < s.length (s.block i) := by
  have := s.bounds i
  unfold offset length
  omega

theorem position (k : ℤ) {n : ℕ} (hn : n < s.length k) :
    s.block (s.start k + n) = k ∧ s.offset (s.start k + n) = n := by
  have he := s.at_end k
  have hb : s.block (s.start k + n) = k := s.block_of_mem (by omega) (by omega)
  exact ⟨hb, by unfold offset; rw [hb]; omega⟩

end Partition

/-! ## The two equations in the physical sequence norms -/

open BoundedContinuousFunction

abbrev Path (E : Type*) [NormedAddCommGroup E] := ℤ →ᵇ E
abbrev Pair (Z V : Type*) [NormedAddCommGroup Z] [NormedAddCommGroup V] :=
  Path Z × Path V

/-- Data of the elementary recurrences and the reference at block starts.
`A` acts on individual hits and `D` acts on whole blocks. -/
structure System (Z V : Type*) [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup V] [NormedSpace ℝ V] where
  blocks : Partition
  p : ℤ → V
  A : ℤ → Z →L[ℝ] Z
  D : ℤ → V →L[ℝ] V
  Q : ℤ → Z → V → Z
  B : ℤ → Z × V → V

namespace System

variable [NormedSpace ℝ V] (S : System Z V)

def step (ε : ℝ) (i : ℤ) (z : Z) (η : V) : V :=
  η + ε • S.B i (z, η)

def pull (k : ℤ) (j : ℕ) (x : Path Z × V) : V :=
  S.B (S.blocks.start k + j) (x.1 (S.blocks.start k + j), x.2)

/-- Actual forward iteration with the prescribed sequence of fast inputs. -/
def advance (ε : ℝ) (k : ℤ) (n : ℕ) : Path Z × V → V :=
  Discretize.slow ε (S.pull k) n

def visit (ε : ℝ) (x : Pair Z V) (k : ℤ) (n : ℕ) : V :=
  S.advance ε k n (x.1, S.p k + x.2 k)

def slowAt (ε : ℝ) (x : Pair Z V) (i : ℤ) : V :=
  S.visit ε x (S.blocks.block i) (S.blocks.offset i)

def fastRHS (ε : ℝ) (x : Pair Z V) (i : ℤ) : Z :=
  S.Q i (x.1 i) (S.slowAt ε x i)

def slowRHS (ε : ℝ) (x : Pair Z V) (k : ℤ) : V :=
  S.visit ε x k (S.blocks.length k) - S.p (k + 1) - S.D k (x.2 k)

/-- Full recurrences, with no mismatch allowed between blocks. -/
def Solves (ε : ℝ) (x : Pair Z V) : Prop :=
  (∀ i, x.1 (i + 1) = S.A i (x.1 i) + S.Q i (x.1 i) (S.slowAt ε x i)) ∧
  (∀ i, S.slowAt ε x (i + 1) = S.step ε i (x.1 i) (S.slowAt ε x i))

theorem visit_zero (ε : ℝ) (x : Pair Z V) (k : ℤ) :
    S.visit ε x k 0 = S.p k + x.2 k := rfl

theorem visit_succ (ε : ℝ) (x : Pair Z V) (k : ℤ) (n : ℕ) :
    S.visit ε x k (n + 1) = S.step ε (S.blocks.start k + n)
      (x.1 (S.blocks.start k + n)) (S.visit ε x k n) := by
  unfold visit advance
  rw [Discretize.slow_succ]
  rfl

theorem within_block (ε : ℝ) (x : Pair Z V) (k : ℤ) {n : ℕ}
    (hn : n < S.blocks.length k) :
    S.slowAt ε x (S.blocks.start k + n) = S.visit ε x k n := by
  obtain ⟨hb, ho⟩ := S.blocks.position k hn
  rw [slowAt, hb, ho]

theorem at_start (ε : ℝ) (x : Pair Z V) (k : ℤ) :
    S.slowAt ε x (S.blocks.start k) = S.p k + x.2 k := by
  simpa [visit_zero] using S.within_block ε x k (S.blocks.length_pos k)

variable {S} {x : Pair Z V}

/-- The slow recurrence determines intermediate values even before one invokes
the equation at the right endpoint. -/
theorem along {η : ℤ → V} (hz : ∀ k, η (S.blocks.start k) = S.p k + x.2 k)
    (hη : ∀ i, η (i + 1) = S.step ε i (x.1 i) (η i)) (k : ℤ) (n : ℕ) :
    η (S.blocks.start k + n) = S.visit ε x k n := by
  induction n with
  | zero => simpa only [Nat.cast_zero, add_zero, visit_zero] using hz k
  | succ n ih =>
    rw [Nat.cast_succ, ← add_assoc, hη, ih, S.visit_succ]

theorem recover {η : ℤ → V} (hz : ∀ k, η (S.blocks.start k) = S.p k + x.2 k)
    (hη : ∀ i, η (i + 1) = S.step ε i (x.1 i) (η i)) :
    η = S.slowAt ε x := by
  funext i
  have ha := along hz hη (S.blocks.block i) (S.blocks.offset i)
  rw [S.blocks.at_offset] at ha
  exact ha

theorem matches_iff :
    (∀ k, S.visit ε x k (S.blocks.length k) = S.p (k + 1) + x.2 (k + 1)) ↔
    (∀ i, S.slowAt ε x (i + 1) = S.step ε i (x.1 i) (S.slowAt ε x i)) := by
  constructor
  · intro h i
    have hs (k : ℤ) (n : ℕ) (hn : n < S.blocks.length k) :
        S.slowAt ε x (S.blocks.start k + n + 1) =
          S.step ε (S.blocks.start k + n) (x.1 (S.blocks.start k + n))
            (S.slowAt ε x (S.blocks.start k + n)) := by
      rw [S.within_block ε x k hn, ← S.visit_succ, add_assoc, ← Nat.cast_succ]
      rcases lt_or_eq_of_le (Nat.succ_le_of_lt hn) with hl | he
      · exact S.within_block ε x k hl
      · change n + 1 = S.blocks.length k at he
        rw [he, Nat.succ_eq_add_one, he, S.blocks.at_end, S.at_start, h]
    simpa only [S.blocks.at_offset] using hs (S.blocks.block i) _ (S.blocks.offset_lt i)
  · intro h k
    have ha := along (S.at_start ε x) h k (S.blocks.length k)
    rw [S.blocks.at_end, S.at_start] at ha
    exact ha.symm

/-- The signed residuals are inserted at the *destination* indices. -/
theorem solves_iff :
    S.Solves ε x ↔
    (∀ i, x.1 (i + 1) = S.A i (x.1 i) + S.fastRHS ε x i) ∧
    (∀ k, x.2 (k + 1) = S.D k (x.2 k) + S.slowRHS ε x k) := by
  rw [Solves, ← matches_iff]
  refine and_congr_right fun _ => forall_congr' fun k => ?_
  rw [slowRHS, show S.D k (x.2 k) +
      (S.visit ε x k (S.blocks.length k) - S.p (k + 1) - S.D k (x.2 k)) =
      S.visit ε x k (S.blocks.length k) - S.p (k + 1) by abel]
  rw [eq_sub_iff_add_eq, add_comm (x.2 (k + 1)), eq_comm]

end System

/-- A solver for one of the two bilateral difference equations. -/
structure SolutionOperator {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : ℤ → E →L[ℝ] E) where
  op : Path E →L[ℝ] Path E
  right : ∀ (b : Path E) (i : ℤ), op b (i + 1) = A i (op b i) + b (i + 1)
  kernel : ∀ x : Path E, (∀ i, x (i + 1) = A i (x i)) → x = 0

namespace SolutionOperator

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {A : ℤ → E →L[ℝ] E}

theorem op_eq_iff (L : SolutionOperator A) {b x : Path E} :
    L.op b = x ↔ ∀ i, x (i + 1) = A i (x i) + b (i + 1) := by
  constructor
  · rintro rfl
    exact L.right b
  · intro hx
    apply sub_eq_zero.mp
    apply L.kernel
    intro i
    rw [sub_apply, sub_apply, L.right, hx, map_sub]
    abel

/-- Convert the unweighted fast inverse of the rectangle construction. -/
theorem of_unweighted {K : ℝ} (h : Bilateral.HasInverse A (fun _ => 1) K) :
    ∃ L : SolutionOperator A, ‖L.op‖ ≤ K := by
  obtain ⟨L, hL, hr⟩ := h.operator
  exact ⟨⟨L, hr, h.kernel_bounded⟩, hL⟩

/-- A continuous linear equivalence satisfying the right-inverse equations
already has the required kernel property, by surjectivity. -/
def of_equiv (G : Path E ≃L[ℝ] Path E)
    (hg : ∀ (b : Path E) (k : ℤ), G b (k + 1) = A k (G b k) + b (k + 1)) :
    SolutionOperator A where
  op := G.toContinuousLinearMap
  right := hg
  kernel := by
    intro x hx
    obtain ⟨b, rfl⟩ := G.surjective x
    have hb : b = 0 := by
      ext i
      have h := hg b (i - 1)
      rw [hx, sub_add_cancel] at h
      exact (add_left_cancel (by simpa only [add_zero] using h.symm :
        A (i - 1) (G b (i - 1)) + b i = A (i - 1) (G b (i - 1)) + 0))
    rw [hb, map_zero]

theorem control (L : SolutionOperator A) {K : ℝ} (hk : ‖L.op‖ ≤ K) (b : Path E) :
    ‖L.op b‖ ≤ K * ‖b‖ :=
  (L.op.le_opNorm b).trans (mul_le_mul_of_nonneg_right hk (norm_nonneg _))

end SolutionOperator

namespace System

variable [NormedSpace ℝ V] {S : System Z V} {K : ℝ}

/-- Pointwise residual estimates before applying the inverse operators.
The index refers to an elementary hit in the first row and a block in the second. -/
structure ResidualBounds (S : System Z V) (ε M C₀ C : ℝ) : Prop where
  fast_zero : ∀ i, ‖S.fastRHS ε 0 i‖ ≤ C₀ * ε ^ 2
  slow_zero : ∀ k, ‖S.slowRHS ε 0 k‖ ≤ C₀ * ε
  fast_diff : ∀ x y, Box ε M x → Box ε M y → ∀ i,
    ‖S.fastRHS ε x i - S.fastRHS ε y i‖ ≤
      C * ε ^ 2 * (‖x.1 - y.1‖ + ‖x.2 - y.2‖)
  slow_diff : ∀ x y, Box ε M x → Box ε M y → ∀ k,
    ‖S.slowRHS ε x k - S.slowRHS ε y k‖ ≤
      C * (‖x.1 - y.1‖ + ε * ‖x.2 - y.2‖)

namespace ResidualBounds

variable (h : S.ResidualBounds ε M C₀ C)

/-- Assemble the two bounded right sides, shifted by one in their respective
indices. Boundedness is proved from the estimates on the given box. -/
def rhs (h : S.ResidualBounds ε M C₀ C)
    (hz : Box ε M (0 : Pair Z V)) (x : Pair Z V) (hx : Box ε M x) : Pair Z V :=
  (ofNormedAddCommGroupDiscrete (fun i => S.fastRHS ε x (i - 1))
      (C * ε ^ 2 * (‖x.1 - (0 : Pair Z V).1‖ + ‖x.2 - (0 : Pair Z V).2‖) + C₀ * ε ^ 2)
      (fun i => (norm_le_norm_sub_add _ (S.fastRHS ε 0 (i - 1))).trans
        (add_le_add (h.fast_diff x 0 hx hz _) (h.fast_zero _))),
   ofNormedAddCommGroupDiscrete (fun k => S.slowRHS ε x (k - 1))
      (C * (‖x.1 - (0 : Pair Z V).1‖ + ε * ‖x.2 - (0 : Pair Z V).2‖) + C₀ * ε)
      (fun k => (norm_le_norm_sub_add _ (S.slowRHS ε 0 (k - 1))).trans
        (add_le_add (h.slow_diff x 0 hx hz _) (h.slow_zero _))))

theorem rhs_origin (h : S.ResidualBounds ε M C₀ C)
    (hz : Box ε M (0 : Pair Z V)) : Box ε C₀ (h.rhs hz 0 hz) :=
  ⟨norm_le_of_nonempty.mpr (fun i => h.fast_zero (i - 1)),
   norm_le_of_nonempty.mpr (fun k => h.slow_zero (k - 1))⟩

theorem rhs_diff (h : S.ResidualBounds ε M C₀ C) (hz : Box ε M (0 : Pair Z V))
    {x y : Pair Z V} (hx : Box ε M x) (hy : Box ε M y) :
    Rows ε C (x - y) (h.rhs hz x hx - h.rhs hz y hy) :=
  ⟨norm_le_of_nonempty.mpr (fun i => h.fast_diff x y hx hy (i - 1)),
   norm_le_of_nonempty.mpr (fun k => h.slow_diff x y hx hy (k - 1))⟩

variable (L : SolutionOperator S.A) (G : SolutionOperator S.D)

/-- Simultaneous update. The arbitrary extension off the box is never used in the
estimates or the fixed-point characterization. -/
def update (h : S.ResidualBounds ε M C₀ C) (L : SolutionOperator S.A)
    (G : SolutionOperator S.D) (hz : Box ε M (0 : Pair Z V)) (x : Pair Z V) : Pair Z V := by
  classical
  exact if hx : Box ε M x then (L.op (h.rhs hz x hx).1, G.op (h.rhs hz x hx).2) else 0

theorem update_eq (h : S.ResidualBounds ε M C₀ C) (hz : Box ε M (0 : Pair Z V))
    {x : Pair Z V} (hx : Box ε M x) :
    h.update L G hz x = (L.op (h.rhs hz x hx).1, G.op (h.rhs hz x hx).2) := by
  simp only [update, dite_eq_left hx]

theorem fixed_iff (h : S.ResidualBounds ε M C₀ C) (hz : Box ε M (0 : Pair Z V))
    {x : Pair Z V} (hx : Box ε M x) :
    h.update L G hz x = x ↔ S.Solves ε x := by
  rw [h.update_eq L G hz hx, System.solves_iff, Prod.ext_iff]
  change (L.op _ = x.1 ∧ G.op _ = x.2) ↔ _
  rw [L.op_eq_iff, G.op_eq_iff]
  constructor
  · intro hh
    exact ⟨fun i => by simpa [rhs] using hh.1 i, fun k => by simpa [rhs] using hh.2 k⟩
  · intro hh
    exact ⟨fun i => by simpa [rhs] using hh.1 i, fun k => by simpa [rhs] using hh.2 k⟩

theorem origin_after_inverse {b : Pair Z V} (hb : Box ε C₀ b)
    (hL : ‖L.op‖ ≤ K) (hG : ‖G.op‖ ≤ K) :
    Box ε (K * C₀) (L.op b.1, G.op b.2) := by
  have hk := (norm_nonneg _).trans hL
  constructor
  · exact ((L.control hL _).trans (mul_le_mul_of_nonneg_left hb.1 hk)).trans_eq
      (mul_assoc K C₀ _).symm
  · exact ((G.control hG _).trans (mul_le_mul_of_nonneg_left hb.2 hk)).trans_eq
      (mul_assoc K C₀ _).symm

theorem rows_after_inverse {x b : Pair Z V} (hb : Rows ε C x b)
    (hL : ‖L.op‖ ≤ K) (hG : ‖G.op‖ ≤ K) :
    Rows ε (K * C) x (L.op b.1, G.op b.2) := by
  have hk := (norm_nonneg _).trans hL
  constructor
  · refine ((L.control hL _).trans (mul_le_mul_of_nonneg_left hb.1 hk)).trans_eq ?_
    ring
  · exact ((G.control hG _).trans (mul_le_mul_of_nonneg_left hb.2 hk)).trans_eq
      (mul_assoc K C _).symm

theorem estimates (h : S.ResidualBounds ε M C₀ C) (hz : Box ε M (0 : Pair Z V))
    (hL : ‖L.op‖ ≤ K) (hG : ‖G.op‖ ≤ K) :
    Estimates (h.update L G hz) ε M (K * C₀) (K * C) where
  origin := by
    rw [h.update_eq L G hz hz]
    exact origin_after_inverse L G (h.rhs_origin hz) hL hG
  diff := by
    intro x y hx hy
    rw [h.update_eq L G hz hx, h.update_eq L G hz hy]
    simpa only [Prod.fst_sub, Prod.snd_sub, map_sub, Prod.mk_sub_mk] using
      rows_after_inverse L G (h.rhs_diff hz hx hy) hL hG

/-- Matching on both sides of every integer hit and every block boundary. -/
theorem solve [CompleteSpace Z] [CompleteSpace V]
    (h : S.ResidualBounds ε M C₀ C)
    (hL : ‖L.op‖ ≤ K) (hG : ‖G.op‖ ≤ K)
    (hs : Small ε (K * C)) (hM : 2 * (K * C₀) < M) :
    ∃! x, Box ε M x ∧ S.Solves ε x := by
  have h₀ := nonneg_of_mul_nonneg_left
    ((norm_nonneg _).trans (h.slow_zero 0)) hs.pos
  have hK := (norm_nonneg _).trans hL
  have hz : Box ε M (0 : Pair Z V) :=
    box_zero ((show 0 ≤ 2 * (K * C₀) by positivity).trans hM.le) hs.pos.le
  have hf := (h.estimates L G hz hL hG).existsUnique_fixedPoint hs hM
  obtain ⟨x, ⟨hx, hfix⟩, hu⟩ := hf
  refine ⟨x, ⟨hx, (h.fixed_iff L G hz hx).mp hfix⟩, fun y hy => ?_⟩
  exact hu y ⟨hy.1, (h.fixed_iff L G hz hy.1).mpr hy.2⟩

theorem interior (h : S.ResidualBounds ε M C₀ C)
    (hL : ‖L.op‖ ≤ K) (hG : ‖G.op‖ ≤ K)
    (hs : Small ε (K * C)) (hM : 2 * (K * C₀) < M)
    {x : Pair Z V} (hx : Box ε M x) (hsol : S.Solves ε x) :
    ‖scale ε x‖ < M * ε := by
  have h₀ := nonneg_of_mul_nonneg_left
    ((norm_nonneg _).trans (h.slow_zero 0)) hs.pos
  have hK := (norm_nonneg _).trans hL
  have hz : Box ε M (0 : Pair Z V) :=
    box_zero ((show 0 ≤ 2 * (K * C₀) by positivity).trans hM.le) hs.pos.le
  have hi := (h.estimates L G hz hL hG).interior hs hM hx
  rwa [(h.fixed_iff L G hz hx).mpr hsol] at hi

end ResidualBounds

/-! ## From the elementary estimates to the two rows -/

/-- The only endpoint comparisons needed here are at the centre of the block.
`pull` retains a single common sequence of fast inputs through the block.
The estimates apply to the maps with their cutoffs. -/
structure LocalBounds (S : System Z V) (ε M C₀ L H T : ℝ) : Prop where
  radius : 0 ≤ M
  constant : 0 ≤ C₀
  first : 0 ≤ L
  second : 0 ≤ H
  time : 0 ≤ T
  duration : ∀ k, (S.blocks.length k : ℝ) * ε ≤ T
  increment : ∀ k, ∀ j < S.blocks.length k, Discretize.Bounds (S.pull k j) L H
  fast_origin : ∀ i η, ‖S.Q i 0 η‖ ≤ C₀ * ε ^ 2
  fast_smooth : ∀ i z, ‖z‖ ≤ M * ε ^ 2 → ∀ η,
    DifferentiableAt ℝ (fun p : Z × V => S.Q i p.1 p.2) (z,η)
  fast_z : ∀ i z, ‖z‖ ≤ M * ε ^ 2 → ∀ η,
    ‖fderiv ℝ (fun a => S.Q i a η) z‖ ≤ C₀ * (‖z‖ + ε ^ 2)
  fast_η : ∀ i z, ‖z‖ ≤ M * ε ^ 2 → ∀ η,
    ‖fderiv ℝ (S.Q i z) η‖ ≤ C₀ * ε ^ 2
  error : ∀ k,
    ‖S.advance ε k (S.blocks.length k) (0, S.p k) - S.p (k + 1)‖ ≤ C₀ * ε
  derivative : ∀ k,
    ‖fderiv ℝ (fun u => S.advance ε k (S.blocks.length k) (0,u)) (S.p k) - S.D k‖ ≤ C₀ * ε

/-- A single coefficient for both residual rows. The factor involving M
appears only in the difference estimates. -/
def rowConstant (M C₀ L H T : ℝ) : ℝ :=
  max (C₀ * (M + 2) * (1 + Real.exp (L * T)))
    (max (Real.exp (L * T)) (C₀ + T * H * Real.exp (L * T) ^ 2 * M))

theorem rowConstant_pos (M C₀ L H T : ℝ) : 0 < rowConstant M C₀ L H T :=
  lt_of_lt_of_le (Real.exp_pos _) ((le_max_left _ _).trans (le_max_right _ _))

namespace LocalBounds

variable {L H T : ℝ} (h : S.LocalBounds ε M C₀ L H T)
include h

theorem intermediate (he : 0 ≤ ε) (x y : Pair Z V) (k : ℤ) {n : ℕ}
    (hn : n ≤ S.blocks.length k) :
    ‖S.visit ε x k n - S.visit ε y k n‖ ≤
      Real.exp (L * T) * (‖x.1 - y.1‖ + ‖x.2 - y.2‖) := by
  have hc := Discretize.slow_stability h.first h.second he (h.duration k)
    (h.increment k) hn x.1 y.1 (S.p k + x.2 k) (S.p k + y.2 k)
  rw [add_sub_add_left_eq_sub] at hc
  exact hc.trans (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl ((x.2 - y.2).norm_coe_le_norm k)) (Real.exp_pos _).le)

theorem elementary (he : 0 ≤ ε) (x y : Pair Z V) (i : ℤ) :
    ‖S.slowAt ε x i - S.slowAt ε y i‖ ≤
      Real.exp (L * T) * (‖x.1 - y.1‖ + ‖x.2 - y.2‖) :=
  h.intermediate he x y _ (S.blocks.offset_lt i).le

theorem fast_diff (he : 0 ≤ ε) {x y : Pair Z V}
    (hx : Box ε M x) (hy : Box ε M y) (i : ℤ) :
    ‖S.fastRHS ε x i - S.fastRHS ε y i‖ ≤
      rowConstant M C₀ L H T * ε ^ 2 * (‖x.1 - y.1‖ + ‖x.2 - y.2‖) := by
  have hx' := (x.1.norm_coe_le_norm i).trans hx.1
  have hy' := (y.1.norm_coe_le_norm i).trans hy.1
  have hf := Increments.fast_lipschitz (Q := S.Q i)
    (η := S.slowAt ε x i) (θ := S.slowAt ε y i) h.constant h.radius hx' hy'
    (fun a ha => (h.fast_smooth i a ha _).comp (f := fun z => (z, S.slowAt ε x i))
      a (differentiableAt_id.prodMk (differentiableAt_const _)))
    (fun a ha => h.fast_z i a ha _)
    (fun u => (h.fast_smooth i _ hy' u).comp (f := fun v => (y.1 i, v))
      u ((differentiableAt_const _).prodMk differentiableAt_id))
    (h.fast_η i _ hy')
  have h₁ : ‖x.1 i - y.1 i‖ ≤ ‖x.1 - y.1‖ + ‖x.2 - y.2‖ :=
    ((x.1 - y.1).norm_coe_le_norm i).trans (le_add_of_nonneg_right (norm_nonneg _))
  have hC := h.constant
  have hM := h.radius
  refine hf.trans ((mul_le_mul_of_nonneg_left
    (add_le_add h₁ (h.elementary he x y i)) (by positivity)).trans ?_)
  trans C₀ * (M + 2) * (1 + Real.exp (L * T)) * ε ^ 2 * (‖x.1 - y.1‖ + ‖x.2 - y.2‖)
  · exact le_of_eq (by ring)
  · exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)) (by positivity)

theorem slow_diff (he : 0 ≤ ε) (he' : ε ≤ 1) {x y : Pair Z V}
    (hx : Box ε M x) (hy : Box ε M y) (k : ℤ) :
    ‖S.slowRHS ε x k - S.slowRHS ε y k‖ ≤
      rowConstant M C₀ L H T * (‖x.1 - y.1‖ + ε * ‖x.2 - y.2‖) := by
  have hd := Discretize.slow_bounds h.first h.second he (h.duration k) (h.increment k)
  have hH := h.second
  have hT := h.time
  have hu : ‖S.p k + x.2 k - S.p k‖ ≤ M * ε := by
    rw [add_sub_cancel_left]
    exact (x.2.norm_coe_le_norm k).trans hx.2
  have hv : ‖S.p k + y.2 k - S.p k‖ ≤ M * ε := by
    rw [add_sub_cancel_left]
    exact (y.2.norm_coe_le_norm k).trans hy.2
  have hf := Discretize.matching_lip (z := x.1) hd (by positivity) h.radius
    he he' (h.derivative k) hy.1 hu hv
  rw [add_sub_add_left_eq_sub] at hf
  have heq : S.slowRHS ε x k - S.slowRHS ε y k =
      S.visit ε x k (S.blocks.length k) - S.visit ε y k (S.blocks.length k)
        - S.D k (x.2 k - y.2 k) := by
    rw [slowRHS, slowRHS, map_sub]
    abel
  rw [heq]
  exact hf.trans (mul_le_mul (le_max_right _ _)
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left ((x.2 - y.2).norm_coe_le_norm k) he))
    (by positivity) (rowConstant_pos _ _ _ _ _).le)

theorem residuals (he : 0 ≤ ε) (he' : ε ≤ 1) :
    S.ResidualBounds ε M C₀ (rowConstant M C₀ L H T) where
  fast_zero i := h.fast_origin i _
  slow_zero k := by
    simpa only [slowRHS, visit, Prod.fst_zero, Prod.snd_zero,
      FunLike.coe_zero, Pi.zero_apply, add_zero, map_zero, sub_zero] using h.error k
  fast_diff _ _ hx hy i := h.fast_diff he hx hy i
  slow_diff _ _ hx hy k := h.slow_diff he he' hx hy k

/-- The cutoff is inactive if the unperturbed slow reference has this much
room at every intermediate hit. -/
theorem displacement (he : 0 ≤ ε) (he' : ε ≤ 1) {x : Pair Z V}
    (hx : Box ε M x) (i : ℤ) :
    ‖S.slowAt ε x i - S.slowAt ε 0 i‖ ≤ (2 * M * Real.exp (L * T)) * ε := by
  have ha := h.elementary he x 0 i
  rw [Prod.fst_zero, Prod.snd_zero, sub_zero, sub_zero] at ha
  refine ha.trans ?_
  have hz := hx.1.trans (mul_le_mul_of_nonneg_left (by nlinarith : ε ^ 2 ≤ ε) h.radius)
  exact (mul_le_mul_of_nonneg_left (add_le_add hz hx.2) (Real.exp_pos _).le).trans_eq (by ring)

theorem solve [CompleteSpace Z] [CompleteSpace V]
    (U : SolutionOperator S.A) (G : SolutionOperator S.D)
    (hU : ‖U.op‖ ≤ K) (hG : ‖G.op‖ ≤ K)
    (hs : Small ε (K * rowConstant M C₀ L H T)) (hM : 2 * (K * C₀) < M) :
    ∃! x, Box ε M x ∧ S.Solves ε x :=
  (h.residuals hs.pos.le hs.le_one).solve U G hU hG hs hM

end LocalBounds

/-! ## Periodic ends -/

/-- A distinguished slow point is fixed on the entire block, even away from
the planar reference. -/
theorem constant_visit {q : V} (hp : ∀ k, S.p k = q)
    (hB : ∀ i z, S.B i (z,q) = 0)
    {x : Pair Z V} (hv : x.2 = 0) (ε : ℝ) (k : ℤ) (n : ℕ) :
    S.visit ε x k n = q := by
  induction n with
  | zero => simp [visit_zero, hp, hv]
  | succ n ih => rw [visit_succ, ih, step, hB, smul_zero, add_zero]

theorem constant_point {q : V} (hp : ∀ k, S.p k = q)
    (hB : ∀ i z, S.B i (z,q) = 0)
    {x : Pair Z V} (hv : x.2 = 0) (ε : ℝ) (i : ℤ) :
    S.slowAt ε x i = q :=
  constant_visit hp hB hv ε _ _

theorem ResidualBounds.update_preserves {q : V} (hp : ∀ k, S.p k = q)
    (hB : ∀ i z, S.B i (z,q) = 0)
    (h : S.ResidualBounds ε M C₀ C) (U : SolutionOperator S.A)
    (G : SolutionOperator S.D) (hz : Box ε M (0 : Pair Z V)) {x : Pair Z V} (hv : x.2 = 0) :
    (h.update U G hz x).2 = 0 := by
  by_cases hx : Box ε M x
  · rw [h.update_eq U G hz hx]
    have he : (h.rhs hz x hx).2 = 0 := by
      ext k
      change S.slowRHS ε x (k - 1) = 0
      rw [slowRHS, constant_visit hp hB hv, hp, hv]
      simp
    exact congrArg G.op he |>.trans (map_zero G.op)
  · simp [ResidualBounds.update, hx]

theorem ResidualBounds.distinguished [CompleteSpace Z] [CompleteSpace V]
    {q : V} (hp : ∀ k, S.p k = q) (hB : ∀ i z, S.B i (z,q) = 0)
    (h : S.ResidualBounds ε M C₀ C) (U : SolutionOperator S.A) (G : SolutionOperator S.D)
    (hU : ‖U.op‖ ≤ K) (hG : ‖G.op‖ ≤ K)
    (hs : Small ε (K * C)) (hM : 2 * (K * C₀) < M)
    {x : Pair Z V} (hx : Box ε M x) (hsol : S.Solves ε x) :
    x.2 = 0 ∧ ∀ i, S.slowAt ε x i = q := by
  have h₀ := nonneg_of_mul_nonneg_left
    ((norm_nonneg _).trans (h.slow_zero 0)) hs.pos
  have hK := (norm_nonneg _).trans hU
  have hz : Box ε M (0 : Pair Z V) :=
    box_zero ((show 0 ≤ 2 * (K * C₀) by positivity).trans hM.le) hs.pos.le
  have he := h.estimates U G hz hU hG
  obtain ⟨y, hy, hfy, hty⟩ := he.fixedPoint_and_tendsto hs hM
  have hxy := he.unique hs hx hy ((h.fixed_iff U G hz hx).mpr hsol) hfy
  have hi (n : ℕ) : ((h.update U G hz)^[n] 0).2 = 0 := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact h.update_preserves hp hB U G hz ih
  have hv : x.2 = 0 := by
    rw [hxy]
    exact tendsto_nhds_unique hty.snd_nhds (tendsto_const_nhds.congr fun n => (hi n).symm)
  exact ⟨hv, constant_point hp hB hv ε⟩

/-- If the fast reference repeats after N elementary hits, the fast correction
on a distinguished plane has this period even when the chosen blocks are longer. -/
theorem period_of_unique {q : V} (hp : ∀ k, S.p k = q) (hB : ∀ i z, S.B i (z,q) = 0)
    (N : ℤ) (hA : ∀ i, S.A (i + N) = S.A i)
    (hQ : ∀ i z, S.Q (i + N) z q = S.Q i z q)
    (hu : ∃! x, Box ε M x ∧ S.Solves ε x) {x : Pair Z V}
    (hx : Box ε M x) (hsol : S.Solves ε x) (hv : x.2 = 0) :
    ∀ i, x.1 (i + N) = x.1 i := by
  let z : Path Z := ofNormedAddCommGroupDiscrete (fun i => x.1 (i + N)) ‖x.1‖
    (fun i => x.1.norm_coe_le_norm (i + N))
  let y : Pair Z V := (z,x.2)
  have hy : Box ε M y :=
    ⟨norm_le_of_nonempty.mpr (fun i => (x.1.norm_coe_le_norm (i + N)).trans hx.1), hx.2⟩
  have hηx := constant_point hp hB hv ε
  have hηy := constant_point hp hB (show y.2 = 0 from hv) ε
  have hsy : S.Solves ε y := by
    constructor
    · intro i
      rw [hηy]
      change x.1 (i + 1 + N) = S.A i (x.1 (i + N)) + S.Q i (x.1 (i + N)) q
      rw [show i + 1 + N = i + N + 1 by omega, hsol.1, hηx, hA, hQ]
    · intro i
      rw [hηy, hηy, step, hB, smul_zero, add_zero]
  have he : y = x := hu.unique ⟨hy,hsy⟩ ⟨hx,hsol⟩
  exact fun i => congrArg (fun u : Pair Z V => u.1 i) he

/-- Choose one radius and one detuning range for the connecting code and both
end codes. All three may change with ε. Uniformity in the index is imposed on
the local estimates and inverse norms, never on an unknown matched orbit. -/
theorem simultaneous [CompleteSpace Z] [CompleteSpace V] {ι : Type*}
    (family : ι → ℝ → System Z V) {L H T : ℝ}
    (hK : 0 ≤ K) (h₀ : 0 ≤ C₀)
    (hlocal : ∀ M > 0, ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ i,
      (family i ε).LocalBounds ε M C₀ L H T ∧
      ∃ (U : SolutionOperator (family i ε).A) (G : SolutionOperator (family i ε).D),
        ‖U.op‖ ≤ K ∧ ‖G.op‖ ≤ K) :
    ∃ M > 2 * (K * C₀), ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ i,
      ∃! x, Box ε M x ∧ (family i ε).Solves ε x := by
  let m := 2 * (K * C₀) + 1
  have hm : 2 * (K * C₀) < m := lt_add_one _
  have hm' : 0 < m := (show 0 ≤ 2 * (K * C₀) by positivity).trans_lt hm
  refine ⟨m, hm, ?_⟩
  filter_upwards [hlocal m hm', small_eventually
    (mul_nonneg hK (rowConstant_pos m C₀ L H T).le)] with ε hε hs i
  obtain ⟨h, U, G, hU, hG⟩ := hε i
  exact h.solve U G hU hG hs hm

end System

end Kirchhoff.Slow.Matching
