module

public import Kirchhoff.Analysis.Duration
public import Kirchhoff.PDE.Series
public import Kirchhoff.PDE.Escape
public import Mathlib.Analysis.Calculus.MeanValue

@[expose] public section

/-!
# Finite trajectories and the terminal compactness problem

The truncation with index `N` contains `N` generations of the itinerary and
both labels in slots 0 through `N`. All other integer frequencies carry zero.
We use the global finite-dimensional flow for the coordinate functions.
Passive estimates apply only to the constructed portion of that flow.
-/

noncomputable section

namespace Kirchhoff.Terminal

open Set Filter
open scoped Topology NNReal

/-- The last slot is excluded from both offsets. -/
def endSet (slot : ℕ → Finset ℕ) (N : ℕ) : Finset ℕ :=
  (Finset.range N).biUnion slot

/-- Full frequency packet of one generation, including the two adjacent marks. -/
def packet (slot : ℕ → Finset ℕ) (j : ℕ) : Finset ℕ :=
  slot j ∪ slot (j + 1)

/-- Finite-system data with uniform estimates before passage to any subsequence.
`A` is the common bound on the absolute value of either passive coordinate.
The frequency indexing agrees with the positive Dirichlet spectrum. -/
structure Approximation (β E : ℝ) where
  hβ : β ∈ Ioc 0 (1/2)
  hE : E ∈ Ioc 0 1
  slot : ℕ → Finset ℕ
  disjoint : Pairwise (Function.onFun Disjoint slot)
  X : ℕ → ℝ → ℕ → ℝ
  V : ℕ → ℝ → ℕ → ℝ
  B : ℕ → ℝ
  G : ℕ → ℝ
  cap : ℝ
  B_bound : ∀ N, B N ∈ Icc 0 (β/2)
  G_bound : ∀ N, G N ∈ Icc 0 cap
  d : ℕ → ℕ → ℝ
  lo : ℕ → ℝ
  hi : ℕ → ℝ
  lo_pos : ∀ j, 0 < lo j
  hi_sum : Summable hi
  duration : ∀ N j, j < N → d N j ∈ Icc (lo j) (hi j)
  stopped : ∀ N j, N ≤ j → d N j = 0
  support : ∀ N t n, n ∉ endSet slot (N+1) → X N t n = 0 ∧ V N t n = 0
  dx : ∀ N t n, HasDerivAt (fun s => X N s n) (freq n * V N t n) t
  dv : ∀ N t n, HasDerivAt (fun s => V N s n)
    (-freq n * (β - B N + modalStrain (X N) t) * X N t n) t
  energy : ∀ N t, modalEnergy (β - B N) (X N) (V N) t =
    E + G N + β * B N - B N ^ 2 / 2
  terminal_B : ∀ N, B N = ∑ n ∈ endSet slot N, X N (Duration.start (d N) N) n ^ 2
  terminal_G : ∀ N, G N = ∑ n ∈ endSet slot N, V N (Duration.start (d N) N) n ^ 2
  A : ℕ → ℝ
  nonneg : ∀ n, 0 ≤ A n
  rapid : ∀ k : ℕ, Summable (fun n => freq n ^ k * A n)
  small : 2 * (∑' n, A n ^ 2) ≤ E / 2
  passive : ∀ N j, j < N →
    ∀ t ∈ Icc (Duration.start (d N) j) (Duration.start (d N) (j+1)),
      ∀ n ∉ packet slot j, |X N t n| ≤ A n ∧ |V N t n| ≤ A n
  terminal : ∀ N n, n ∈ endSet slot N →
    |X N (Duration.start (d N) N) n| ≤ A n ∧
    |V N (Duration.start (d N) N) n| ≤ A n

namespace Approximation

variable {β E : ℝ} (P : Approximation β E)

/-- Global bound obtained from the finite-system energy identity. -/
def bound : ℝ := E + P.cap + β ^ 2 + 1

/-- A single subsequence carries the offsets, all durations, both coordinates
and every compact-interval convergence statement. -/
structure Extraction (P : Approximation β E) where
  φ : ℕ → ℕ
  strict : StrictMono φ
  B : ℝ
  G : ℝ
  d : ℕ → ℝ
  x : ℝ → ℕ → ℝ
  v : ℝ → ℕ → ℝ
  B_bound : B ∈ Icc 0 (β/2)
  G_bound : G ∈ Icc 0 P.cap
  duration : ∀ j, d j ∈ Icc (P.lo j) (P.hi j)
  sum : Summable d
  lim_B : Tendsto (P.B ∘ φ) atTop (𝓝 B)
  lim_G : Tendsto (P.G ∘ φ) atTop (𝓝 G)
  lim_d : ∀ j, Tendsto (fun N => P.d (φ N) j) atTop (𝓝 (d j))
  lim_end : Tendsto (fun N => Duration.start (P.d (φ N)) (φ N)) atTop (𝓝 (∑' j, d j))
  lim_x : ∀ τ ≥ 0, ∀ n, TendstoUniformlyOn (fun N t => P.X (φ N) t n)
    (fun t => x t n) atTop (Icc 0 τ)
  lim_v : ∀ τ ≥ 0, ∀ n, TendstoUniformlyOn (fun N t => P.V (φ N) t n)
    (fun t => v t n) atTop (Icc 0 τ)

variable {P}

/-- Time of accumulation of the limiting generations. -/
def Extraction.T (w : P.Extraction) : ℝ := ∑' j, w.d j

/-- Properties of the limit in physical time, before the constant rescaling. -/
structure Witness (w : P.Extraction) : Prop where
  pos : 0 < w.T
  coeff_pos : 0 < β - w.B
  solution : ModalSolution (β - w.B) w.T w.x w.v
  energy : ∀ t ∈ Ico 0 w.T, modalEnergy (β - w.B) w.x w.v t =
    E + w.G + β * w.B - w.B ^ 2 / 2
  active : ∀ t ∈ Ico 0 w.T, let j := Duration.generation w.d t
    E / 2 ≤ ∑ n ∈ packet P.slot j, (w.x t n ^ 2 + w.v t n ^ 2) ∧
      (∑ n ∈ packet P.slot j, (w.x t n ^ 2 + w.v t n ^ 2)) ≤ 2 * P.bound
  passive : ∀ t ∈ Ico 0 w.T, ∀ n ∉ packet P.slot (Duration.generation w.d t),
    |w.x t n| ≤ P.A n ∧ |w.v t n| ≤ P.A n
  escapes : Escape.Escapes (𝓝[<] w.T) w.x w.v (E / 2)

theorem Extraction.lim_X_at (w : P.Extraction) {t : ℝ} (ht : 0 ≤ t) (n : ℕ) :
    Tendsto (fun N => P.X (w.φ N) t n) atTop (𝓝 (w.x t n)) :=
  (w.lim_x t ht n).tendsto_at (right_mem_Icc.mpr ht)

theorem Extraction.lim_V_at (w : P.Extraction) {t : ℝ} (ht : 0 ≤ t) (n : ℕ) :
    Tendsto (fun N => P.V (w.φ N) t n) atTop (𝓝 (w.v t n)) :=
  (w.lim_v t ht n).tendsto_at (right_mem_Icc.mpr ht)

variable (P)

theorem cap_nonneg : 0 ≤ P.cap :=
  (P.G_bound 0).1.trans (P.G_bound 0).2

theorem bound_pos : 0 < P.bound := by
  unfold bound
  have := P.hE.1
  have := P.cap_nonneg
  positivity

theorem rapid_square (k : ℕ) : Summable (fun n => freq n ^ k * P.A n ^ 2) := by
  have hA : Summable P.A := by simpa using P.rapid 0
  apply Summable.of_nonneg_of_le _ _ ((P.rapid k).mul_right (∑' n, P.A n))
  · intro n
    unfold freq
    positivity
  · intro n
    have hn := hA.le_tsum n (fun j _ => P.nonneg j)
    have hw : 0 ≤ freq n ^ k := by unfold freq; positivity
    rw [sq, ← mul_assoc]
    exact mul_le_mul_of_nonneg_left hn (mul_nonneg hw (P.nonneg n))

theorem square : Summable (fun n => P.A n ^ 2) := by simpa using P.rapid_square 0

theorem X_sq (N : ℕ) (t : ℝ) : Summable (fun n => P.X N t n ^ 2) := by
  apply summable_of_ne_finset_zero (s := endSet P.slot (N+1))
  intro n hn
  simp [(P.support N t n hn).1]

theorem V_sq (N : ℕ) (t : ℝ) : Summable (fun n => P.V N t n ^ 2) := by
  apply summable_of_ne_finset_zero (s := endSet P.slot (N+1))
  intro n hn
  simp [(P.support N t n hn).2]

theorem strain_nonneg (Y : ℝ → ℕ → ℝ) (t : ℝ) : 0 ≤ modalStrain Y t :=
  tsum_nonneg (fun _ => sq_nonneg _)

/-- The conserved double energy controls both squared-coordinate sums.
This estimate is independent of the size of the truncation. -/
theorem strain_bounds (N : ℕ) (t : ℝ) :
    modalStrain (P.X N) t + 1/2 ≤ P.bound ∧
    modalStrain (P.V N) t + 1/2 ≤ P.bound := by
  have hx := strain_nonneg (P.X N) t
  have hv := strain_nonneg (P.V N) t
  have he := P.energy N t
  unfold modalEnergy at he
  have hcoeff : 0 ≤ β - P.B N := by linarith [P.hβ.1, (P.B_bound N).2]
  have hprod := mul_nonneg hcoeff hx
  have hB : β * P.B N ≤ β ^ 2 :=
    by nlinarith [P.hβ.1, (P.B_bound N).2]
  unfold bound
  constructor <;>
    nlinarith [(P.G_bound N).2, sq_nonneg (P.B N), sq_nonneg (modalStrain (P.X N) t - 1)]

theorem component_bounds (N : ℕ) (t : ℝ) (n : ℕ) :
    |P.X N t n| ≤ P.bound ∧ |P.V N t n| ≤ P.bound := by
  have aux {Y : ℝ → ℕ → ℝ} (h : Summable (fun i => Y t i ^ 2))
      (hb : modalStrain Y t + 1/2 ≤ P.bound) : |Y t n| ≤ P.bound := by
    have hn : Y t n ^ 2 ≤ modalStrain Y t := h.le_tsum n (fun _ _ => sq_nonneg _)
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (Y t n + 1), sq_nonneg (Y t n - 1)]
  exact ⟨aux (P.X_sq N t) (P.strain_bounds N t).1, aux (P.V_sq N t) (P.strain_bounds N t).2⟩

/-- The Lipschitz constant may depend on one fixed frequency, but is uniform
over all truncations and all physical times. -/
theorem lipschitz_X (n : ℕ) :
    ∃ L : ℝ≥0, ∀ N, LipschitzWith L (fun t => P.X N t n) := by
  have hf : 0 ≤ freq n := by unfold freq; positivity
  refine ⟨⟨freq n * P.bound, mul_nonneg hf P.bound_pos.le⟩, fun N =>
    lipschitzWith_of_nnNorm_deriv_le (fun t => (P.dx N t n).differentiableAt) ?_⟩
  intro t
  change ‖deriv (fun t => P.X N t n) t‖ ≤ freq n * P.bound
  rw [(P.dx N t n).deriv, Real.norm_eq_abs, abs_mul, abs_of_nonneg hf]
  exact mul_le_mul_of_nonneg_left (P.component_bounds N t n).2 hf

theorem lipschitz_V (n : ℕ) :
    ∃ L : ℝ≥0, ∀ N, LipschitzWith L (fun t => P.V N t n) := by
  have hf : 0 ≤ freq n := by unfold freq; positivity
  have hb := P.bound_pos
  have hβ := P.hβ.1
  refine ⟨⟨freq n * (β + P.bound) * P.bound, by positivity⟩, fun N =>
    lipschitzWith_of_nnNorm_deriv_le (fun t => (P.dv N t n).differentiableAt) ?_⟩
  intro t
  have hc : 0 ≤ β - P.B N + modalStrain (P.X N) t :=
    by linarith [strain_nonneg (P.X N) t, (P.B_bound N).2]
  change ‖deriv (fun t => P.V N t n) t‖ ≤ freq n * (β + P.bound) * P.bound
  rw [(P.dv N t n).deriv, Real.norm_eq_abs, abs_mul, abs_mul, abs_neg, abs_of_nonneg hf,
    abs_of_nonneg hc]
  exact mul_le_mul (mul_le_mul_of_nonneg_left
    (by linarith [(P.B_bound N).1, (P.strain_bounds N t).1]) hf)
    (P.component_bounds N t n).1 (abs_nonneg _) (by positivity)

/-- Distinct generation slots already force the packets past every fixed
spectral cutoff. No quantitative lower bound on the frequencies is needed. -/
theorem packet_above (R : ℝ) :
    ∀ᶠ j in atTop, ∀ n ∈ packet P.slot j, R ≤ freq n := by
  have avoid (n : ℕ) : ∀ᶠ j in atTop, n ∉ packet P.slot j := by
    by_cases h : ∃ k, n ∈ P.slot k
    · obtain ⟨k, hk⟩ := h
      filter_upwards [eventually_gt_atTop k] with j hj hn
      rcases Finset.mem_union.mp hn with hn | hn
      · exact Finset.disjoint_left.mp (P.disjoint hj.ne) hk hn
      · exact Finset.disjoint_left.mp (P.disjoint (hj.trans (Nat.lt_succ_self _)).ne) hk hn
    · push Not at h
      exact Eventually.of_forall fun j hn => (Finset.mem_union.mp hn).elim (h j) (h (j+1))
  obtain ⟨r, hr⟩ := exists_nat_gt R
  have he : ∀ᶠ j in atTop, ∀ n ∈ Finset.range r, n ∉ packet P.slot j :=
    (eventually_all_finset _).2 fun n _ => avoid n
  filter_upwards [he] with j hj n hn
  have hge : r ≤ n := le_of_not_gt fun hlt => hj n (Finset.mem_range.mpr hlt) hn
  unfold freq
  linarith [show (r : ℝ) ≤ n from Nat.cast_le.mpr hge]

/-- Energy and a passive envelope suffice for a lower bound on the
complementary packet, independently of its cardinality. -/
theorem mass_bounds {N : ℕ} {t : ℝ} {F : Finset ℕ}
    (hpass : ∀ n ∉ F, |P.X N t n| ≤ P.A n ∧ |P.V N t n| ≤ P.A n) :
    E / 2 ≤ ∑ n ∈ F, (P.X N t n ^ 2 + P.V N t n ^ 2) ∧
      (∑ n ∈ F, (P.X N t n ^ 2 + P.V N t n ^ 2)) ≤ 2 * P.bound := by
  constructor
  · have h := Escape.active_of_passive P.hβ P.hE (P.B_bound N) (P.G_bound N).1
      (P.X_sq N t) (P.V_sq N t) (P.energy N t) P.square P.small hpass
    linarith only [h]
  · rw [Finset.sum_add_distrib, two_mul]
    have hl := P.strain_bounds N t
    exact add_le_add
      (((P.X_sq N t).sum_le_tsum _ (fun _ _ => sq_nonneg _)).trans
        (show modalStrain (P.X N) t ≤ P.bound by linarith [hl.1]))
      (((P.V_sq N t).sum_le_tsum _ (fun _ _ => sq_nonneg _)).trans
        (show modalStrain (P.V N) t ≤ P.bound by linarith [hl.2]))

/-- Uniform packet energy at every point of each retained closed time interval. -/
theorem packet_bounds {N j : ℕ} (hj : j < N) {t : ℝ}
    (ht : t ∈ Icc (Duration.start (P.d N) j) (Duration.start (P.d N) (j+1))) :
    E / 2 ≤ ∑ n ∈ packet P.slot j, (P.X N t n ^ 2 + P.V N t n ^ 2) ∧
      (∑ n ∈ packet P.slot j, (P.X N t n ^ 2 + P.V N t n ^ 2)) ≤ 2 * P.bound := by
  exact P.mass_bounds (P.passive N j hj t ht)

/-- Time of entry to one edge, in physical time, relative to the start of
the entire evolution. -/
def edgeStart {L : ℕ} (d : ℕ → ℝ) (e : ℕ → Fin L → ℝ) (j : ℕ) (r : Fin L) : ℝ :=
  Duration.start d j + ∑ i ∈ Finset.univ.filter (· < r), e j i

end Approximation
end Kirchhoff.Terminal
