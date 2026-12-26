module

public import Kirchhoff.Analysis.GevreyTrace

@[expose] public section

/-!
# Compactness at fixed baseline and energy

The finite trajectories have the same parameters β and E for every cutoff. The
terminal envelope is an inequality. Neither coordinate sum at the last section
is prescribed. Compactness uses an arbitrary summable upper bound on durations.

The finite-flow estimates adapt Jianuo Xu's `Analysis/TerminalData` and
`Analysis/Terminal` at 4b330a2d82b80b1d2d35148af923ff28271aed96 (CC BY 4.0).
-/

noncomputable section

namespace Kirchhoff.FixedTerminal

open Set Filter Duration Analysis.Limit
open Terminal (packet endSet)
open scoped Topology NNReal

/-- Finite-system data with uniform estimates before passage to any subsequence.
`A` is the common bound on the absolute value of either passive coordinate.
The frequency indexing agrees with the positive Dirichlet spectrum. -/
structure Approximation (β E : ℝ) where
  hβ : β ∈ Ioc 0 (1/2)
  hE : E ∈ Ioc 0 1
  slot : ℕ → Finset ℕ
  X : ℕ → ℝ → ℕ → ℝ
  V : ℕ → ℝ → ℕ → ℝ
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
    (-freq n * (β + modalStrain (X N) t) * X N t n) t
  energy : ∀ N t, modalEnergy β (X N) (V N) t = E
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

theorem square : Summable (fun n => P.A n ^ 2) :=
  summable_sq (show Summable P.A by simpa using P.rapid 0)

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

private theorem bounds (N : ℕ) (t : ℝ) :
    modalStrain (P.X N) t ≤ 2 ∧ modalStrain (P.V N) t ≤ 2 := by
  have hx := strain_nonneg (P.X N) t
  have hv := strain_nonneg (P.V N) t
  have he := P.energy N t
  unfold modalEnergy at he
  have hprod := mul_nonneg P.hβ.1.le hx
  constructor <;> nlinarith [P.hE.2, sq_nonneg (modalStrain (P.X N) t - 1)]

theorem component_bounds (N : ℕ) (t : ℝ) (n : ℕ) :
    |P.X N t n| ≤ 2 ∧ |P.V N t n| ≤ 2 := by
  have aux {Y : ℝ → ℕ → ℝ} (h : Summable (fun i => Y t i ^ 2))
      (hb : modalStrain Y t ≤ 2) : |Y t n| ≤ 2 := by
    have hn : Y t n ^ 2 ≤ modalStrain Y t := h.le_tsum n (fun _ _ => sq_nonneg _)
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (Y t n + 1), sq_nonneg (Y t n - 1)]
  exact ⟨aux (P.X_sq N t) (P.bounds N t).1, aux (P.V_sq N t) (P.bounds N t).2⟩

/-- The Lipschitz constant may depend on one fixed frequency, but is uniform
over all truncations and all physical times. -/
theorem lipschitz_X (n : ℕ) :
    ∃ L : ℝ≥0, ∀ N, LipschitzWith L (fun t => P.X N t n) := by
  have hf : 0 ≤ freq n := by unfold freq; positivity
  refine ⟨⟨freq n * 2, mul_nonneg hf (by norm_num)⟩, fun N =>
    lipschitzWith_of_nnNorm_deriv_le (fun t => (P.dx N t n).differentiableAt) ?_⟩
  intro t
  change ‖deriv (fun t => P.X N t n) t‖ ≤ freq n * 2
  rw [(P.dx N t n).deriv, Real.norm_eq_abs, abs_mul, abs_of_nonneg hf]
  exact mul_le_mul_of_nonneg_left (P.component_bounds N t n).2 hf

theorem lipschitz_V (n : ℕ) :
    ∃ L : ℝ≥0, ∀ N, LipschitzWith L (fun t => P.V N t n) := by
  have hf : 0 ≤ freq n := by unfold freq; positivity
  have hβ := P.hβ.1
  refine ⟨⟨freq n * (β + 2) * 2, by positivity⟩, fun N =>
    lipschitzWith_of_nnNorm_deriv_le (fun t => (P.dv N t n).differentiableAt) ?_⟩
  intro t
  have hc : 0 ≤ β + modalStrain (P.X N) t :=
    add_nonneg hβ.le (strain_nonneg (P.X N) t)
  change ‖deriv (fun t => P.V N t n) t‖ ≤ freq n * (β + 2) * 2
  rw [(P.dv N t n).deriv, Real.norm_eq_abs, abs_mul, abs_mul, abs_neg, abs_of_nonneg hf,
    abs_of_nonneg hc]
  exact mul_le_mul (mul_le_mul_of_nonneg_left
    (add_le_add_right (P.bounds N t).1 β) hf)
    (P.component_bounds N t n).1 (abs_nonneg _) (by positivity)

/-- Compact convergence and the terminal limits need only cofinite estimates.
In particular, no convergence in the energy topology at time T is assumed. -/
structure Trajectory (P : Approximation β E) where
  T : ℝ
  x : ℝ → ℕ → ℝ
  v : ℝ → ℕ → ℝ
  p : ℕ → ℝ
  q : ℕ → ℝ
  pos : 0 < T
  solution : ModalSolution β T x v
  energy : ∀ t ∈ Ico 0 T, modalEnergy β x v t = E
  passive : ∀ τ ∈ Ico 0 T, ∃ F : Finset ℕ, ∀ t ∈ Icc 0 τ, ∀ n ∉ F,
    |x t n| ≤ P.A n ∧ |v t n| ≤ P.A n
  lim_x : ∀ n, Tendsto (fun t => x t n) (𝓝[<] T) (𝓝 (p n))
  lim_v : ∀ n, Tendsto (fun t => v t n) (𝓝[<] T) (𝓝 (q n))
  terminal : ∀ n, |p n| ≤ P.A n ∧ |q n| ≤ P.A n

private theorem locate {N j : ℕ} {t : ℝ} (ht : t ∈ Ico 0 (start (P.d N) j)) :
    ∃ i < j, t ∈ Icc (start (P.d N) i) (start (P.d N) (i+1)) := by
  induction j with
  | zero => simp at ht
  | succ j ih =>
    rcases lt_or_ge t (start (P.d N) j) with h | h
    · obtain ⟨i, hi, hi'⟩ := ih ⟨ht.1, h⟩
      exact ⟨i, Nat.lt_succ_of_lt hi, hi'⟩
    · exact ⟨j, Nat.lt_succ_self j, h, ht.2.le⟩

/-- Outside a finite union of slots, the entire compact interval is passive. -/
private theorem compact_passive {φ : ℕ → ℕ} {d : ℕ → ℝ} (hφ : StrictMono φ)
    (hd : ∀ j, Tendsto (fun N => P.d (φ N) j) atTop (𝓝 (d j)))
    (hs : Summable d) {τ : ℝ} (hτ : τ ∈ Ico 0 (∑' j, d j)) :
    ∃ F : Finset ℕ, ∀ᶠ N in atTop, ∀ t ∈ Icc 0 τ, ∀ n ∉ F,
      |P.X (φ N) t n| ≤ P.A n ∧ |P.V (φ N) t n| ≤ P.A n := by
  obtain ⟨j, _, hj⟩ := Duration.eventually_mem_Icc (D := P.d ∘ φ) hd hτ hs
  refine ⟨endSet P.slot (j+1), ?_⟩
  filter_upwards [hj, hφ.tendsto_atTop.eventually (eventually_ge_atTop j)]
    with N hN hNj t ht n hn
  obtain ⟨i, hi, hi'⟩ := P.locate (N := φ N) (hN ht)
  apply P.passive _ _ (hi.trans_le hNj) _ hi' n
  intro h
  apply hn
  rw [endSet, Finset.mem_biUnion]
  rcases Finset.mem_union.mp h with h | h
  · exact ⟨i, Finset.mem_range.mpr (Nat.lt_succ_of_lt hi), h⟩
  · exact ⟨i+1, Finset.mem_range.mpr (Nat.succ_lt_succ hi), h⟩

private theorem majorant {T : ℝ} {Y : ℕ → ℝ → ℕ → ℝ}
    (hb : ∀ N t n, |Y N t n| ≤ 2)
    (hp : ∀ τ ∈ Ico 0 T, ∃ F : Finset ℕ, ∀ᶠ N in atTop, ∀ t ∈ Icc 0 τ,
      ∀ n ∉ F, |Y N t n| ≤ P.A n) : Majorant T Y := by
  intro τ hτ k
  obtain ⟨F, hF⟩ := hp τ hτ
  refine ⟨fun n => freq n ^ k * (if n ∈ F then 2 else P.A n), ?_, ?_⟩
  · apply Summable.of_norm_bounded_eventually (P.rapid k)
    filter_upwards [F.eventually_cofinite_notMem] with n hn
    have h := P.nonneg n
    rw [ite_eq_right hn, Real.norm_eq_abs, abs_of_nonneg (by unfold freq; positivity)]
  · filter_upwards [hF] with N hN t ht n
    apply mul_le_mul_of_nonneg_left _ (by unfold freq; positivity)
    split
    · exact hb N t n
    · exact hN t ht n (by assumption)

/-- The last slot may be large. Each fixed mode is eventually covered by
the terminal bound, either through an earlier slot or the support condition. -/
private theorem terminal_eventually {φ : ℕ → ℕ} (hφ : StrictMono φ) (n : ℕ) :
    ∀ᶠ N in atTop, |P.X (φ N) (start (P.d (φ N)) (φ N)) n| ≤ P.A n ∧
      |P.V (φ N) (start (P.d (φ N)) (φ N)) n| ≤ P.A n := by
  by_cases hn : ∃ j, n ∈ P.slot j
  · obtain ⟨j, hj⟩ := hn
    filter_upwards [hφ.tendsto_atTop.eventually (eventually_gt_atTop j)] with N hN
    exact P.terminal (φ N) n (Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr hN, hj⟩)
  · filter_upwards with N
    have hoff : n ∉ endSet P.slot (φ N + 1) := by
      intro h
      obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp h
      exact hn ⟨j, hj⟩
    have h := P.support (φ N) (start (P.d (φ N)) (φ N)) n hoff
    rw [h.1, h.2, abs_zero]
    exact ⟨P.nonneg n, P.nonneg n⟩

/-- A single diagonal gives the time, both coordinate paths, both left limits,
the full preterminal energy and the small terminal envelope. -/
theorem extract : Nonempty P.Trajectory := by
  have h₀ : ∀ _ : ℕ, (0 : ℝ) ∈ Icc 0 0 := fun _ => ⟨le_rfl, le_rfl⟩
  obtain ⟨φ, _, _, d, hφ, _, _, _, _, hd, hb, hs, he⟩ :=
    Duration.extract (B := fun _ => 0) (G := fun _ => 0)
      h₀ h₀ P.lo_pos P.hi_sum P.duration P.stopped
  let T := ∑' j, d j
  have hT : 0 < T := Duration.tsum_pos (fun j => (P.lo_pos j).trans_le (hb j).1) hs
  choose Lx hLx using P.lipschitz_X
  choose Lv hLv using P.lipschitz_V
  let A (N : ℕ) (t : ℝ) := Sum.elim (P.X (φ N) t) (P.V (φ N) t)
  have hL : ∀ i N, LipschitzWith (Sum.elim Lx Lv i) (fun t => A N t i) := by
    rintro (n | n) N
    · exact hLx n _
    · exact hLv n _
  have hA : ∀ N t i, |A N t i| ≤ 2 := by
    rintro N t (n | n)
    · exact (P.component_bounds _ t n).1
    · exact (P.component_bounds _ t n).2
  obtain ⟨ψ, hψ, a, _, _, ha⟩ :=
    diagonal_compact_lipschitz (a := A) (B := fun _ => 2) hL hA
  let ϕ := φ ∘ ψ
  have hϕ : StrictMono ϕ := hφ.comp hψ
  have hd' : ∀ j, Tendsto (fun N => P.d (ϕ N) j) atTop (𝓝 (d j)) :=
    fun j => (hd j).comp hψ.tendsto_atTop
  have he' : Tendsto (fun N => start (P.d (ϕ N)) (ϕ N)) atTop (𝓝 T) :=
    he.comp hψ.tendsto_atTop
  let x (t : ℝ) (n : ℕ) := a t (.inl n)
  let v (t : ℝ) (n : ℕ) := a t (.inr n)
  have hx : Converges T (P.X ∘ ϕ) x := fun _ _ n => ha _ isCompact_Icc (.inl n)
  have hv : Converges T (P.V ∘ ϕ) v := fun _ _ n => ha _ isCompact_Icc (.inr n)
  have hX : Majorant T (P.X ∘ ϕ) := by
    apply P.majorant (fun _ _ _ => (P.component_bounds _ _ _).1)
    intro τ hτ
    obtain ⟨F, hF⟩ := P.compact_passive hϕ hd' hs hτ
    exact ⟨F, hF.mono fun _ hN t ht n hn => (hN t ht n hn).1⟩
  have hV : Majorant T (P.V ∘ ϕ) := by
    apply P.majorant (fun _ _ _ => (P.component_bounds _ _ _).2)
    intro τ hτ
    obtain ⟨F, hF⟩ := P.compact_passive hϕ hd' hs hτ
    exact ⟨F, hF.mono fun _ hN t ht n hn => (hN t ht n hn).2⟩
  obtain ⟨p, hp, hxp⟩ := Trace.endpoint hT he' (Y := P.X ∘ ϕ) (y := x)
    (fun n => ⟨Lx n, fun N => hLx n (ϕ N)⟩) (fun _ ht => hx.coord ht)
  obtain ⟨q, hq, hvq⟩ := Trace.endpoint hT he' (Y := P.V ∘ ϕ) (y := v)
    (fun n => ⟨Lv n, fun N => hLv n (ϕ N)⟩) (fun _ ht => hv.coord ht)
  refine ⟨⟨T, x, v, p, q, hT, ?_, ?_, ?_, hxp, hvq, ?_⟩⟩
  · exact modalSolution (b := fun _ => β) tendsto_const_nhds
      (fun N => P.dx (ϕ N)) (fun N => P.dv (ϕ N)) hx hv hX hV
  · intro t ht
    exact tendsto_nhds_unique_of_eventuallyEq
      (energy_tendsto (b := fun _ => β) tendsto_const_nhds hx hv hX hV ht)
      tendsto_const_nhds (Eventually.of_forall fun N => P.energy (ϕ N) t)
  · intro τ hτ
    obtain ⟨F, hF⟩ := P.compact_passive hϕ hd' hs hτ
    refine ⟨F, fun t ht n hn => ?_⟩
    exact ⟨le_of_tendsto ((hx τ hτ n).tendsto_at ht).abs
        (hF.mono fun _ hN => (hN t ht n hn).1),
      le_of_tendsto ((hv τ hτ n).tendsto_at ht).abs
        (hF.mono fun _ hN => (hN t ht n hn).2)⟩
  · intro n
    have h := P.terminal_eventually hϕ n
    exact ⟨le_of_tendsto (hp n).abs (h.mono fun _ hN => hN.1),
      le_of_tendsto (hq n).abs (h.mono fun _ hN => hN.2)⟩

#print axioms extract

end Approximation

end Kirchhoff.FixedTerminal
