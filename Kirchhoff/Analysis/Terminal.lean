module

public import Kirchhoff.Analysis.TerminalData
public import Kirchhoff.Analysis.Diagonal
public import Kirchhoff.Analysis.Weighted

@[expose] public section

/-!
# The limiting trajectory at the accumulation time

A common subsequence is used throughout. The finite-dimensional flows are
defined at all times. Uniform bounds with polynomial weights are only needed
on compact subintervals strictly below the limiting endpoint. At a limiting
join we approximate each side by times in the corresponding finite interval,
so the bounds from both adjacent packets survive.
-/

noncomputable section

namespace Kirchhoff.Terminal.Approximation

open Set Filter Duration Analysis.Limit
open scoped Topology NNReal

variable {β E : ℝ} (P : Approximation β E)

/-- Extract the offsets and durations, then extract both coordinates at once
in the compact-open topology on each fixed frequency. -/
theorem extract : Nonempty P.Extraction := by
  obtain ⟨φ, B, G, d, hφ, hB, hG, hlimB, hlimG, hlimD, hd, hs, hEnd⟩ :=
    Duration.extract P.B_bound P.G_bound P.lo_pos P.hi_sum P.duration P.stopped
  choose Lx hLx using P.lipschitz_X
  choose Lv hLv using P.lipschitz_V
  let A (N : ℕ) (t : ℝ) := Sum.elim (P.X (φ N) t) (P.V (φ N) t)
  have hL : ∀ i N, LipschitzWith (Sum.elim Lx Lv i) (fun t => A N t i) := by
    rintro (n | n) N
    · exact hLx n _
    · exact hLv n _
  have hA : ∀ N t i, |A N t i| ≤ P.bound := by
    rintro N t (n | n)
    · exact (P.component_bounds _ t n).1
    · exact (P.component_bounds _ t n).2
  obtain ⟨ψ, hψ, a, _, _, ha⟩ :=
    diagonal_compact_lipschitz (a := A) (B := fun _ => P.bound) hL hA
  exact ⟨{
    φ := φ ∘ ψ
    strict := hφ.comp hψ
    B := B
    G := G
    d := d
    x := fun t n => a t (.inl n)
    v := fun t n => a t (.inr n)
    B_bound := hB
    G_bound := hG
    duration := hd
    sum := hs
    lim_B := hlimB.comp hψ.tendsto_atTop
    lim_G := hlimG.comp hψ.tendsto_atTop
    lim_d := fun j => (hlimD j).comp hψ.tendsto_atTop
    lim_end := hEnd.comp hψ.tendsto_atTop
    lim_x := fun _ _ n => ha _ isCompact_Icc (.inl n)
    lim_v := fun _ _ n => ha _ isCompact_Icc (.inr n)
  }⟩

/-- Locate any time in a finite prefix without imposing a convention at an
internal join. -/
theorem locate {N j : ℕ} {t : ℝ} (ht : t ∈ Ico 0 (start (P.d N) j)) :
    ∃ i < j, t ∈ Icc (start (P.d N) i) (start (P.d N) (i+1)) := by
  induction j with
  | zero => simp at ht
  | succ j ih =>
    rcases lt_or_ge t (start (P.d N) j) with h | h
    · obtain ⟨i, hi, hi'⟩ := ih ⟨ht.1, h⟩
      exact ⟨i, Nat.lt_succ_of_lt hi, hi'⟩
    · exact ⟨j, Nat.lt_succ_self j, h, ht.2.le⟩

theorem packet_subset {i j : ℕ} (hi : i < j) :
    packet P.slot i ⊆ endSet P.slot (j+1) := by
  intro n hn
  rw [endSet, Finset.mem_biUnion]
  rcases Finset.mem_union.mp hn with hn | hn
  · exact ⟨i, Finset.mem_range.mpr (Nat.lt_succ_of_lt hi), hn⟩
  · exact ⟨i+1, Finset.mem_range.mpr (Nat.succ_lt_succ hi), hn⟩

/-- All future modes are passive on a fixed prefix. -/
theorem passive_prefix {N j : ℕ} (hj : j ≤ N) {t : ℝ}
    (ht : t ∈ Ico 0 (start (P.d N) j)) {n : ℕ} (hn : n ∉ endSet P.slot (j+1)) :
    |P.X N t n| ≤ P.A n ∧ |P.V N t n| ≤ P.A n := by
  obtain ⟨i, hi, ht'⟩ := P.locate ht
  exact P.passive N i (hi.trans_le hj) t ht' n (fun h => hn (P.packet_subset hi h))

/-- Replace the common envelope on a finite number of modes. -/
def envelope (j k n : ℕ) : ℝ :=
  freq n ^ k * (if n ∈ endSet P.slot (j+1) then P.bound else P.A n)

theorem envelope_sum (j k : ℕ) : Summable (P.envelope j k) := by
  let error (n : ℕ) := P.envelope j k n - freq n ^ k * P.A n
  have h : Summable error := by
    apply summable_of_ne_finset_zero (s := endSet P.slot (j+1))
    intro n hn
    simp [error, envelope, hn]
  simpa only [error, sub_add_cancel] using h.add (P.rapid k)

namespace Extraction

variable {P} (w : P.Extraction)

theorem duration_pos (j : ℕ) : 0 < w.d j :=
  (P.lo_pos j).trans_le (w.duration j).1

theorem pos : 0 < w.T :=
  Duration.tsum_pos w.duration_pos w.sum

theorem coeff_pos : 0 < β - w.B := by
  linarith [P.hβ.1, w.B_bound.2]

theorem converges_x : Converges w.T (P.X ∘ w.φ) w.x :=
  fun τ hτ n => w.lim_x τ hτ.1 n

theorem converges_v : Converges w.T (P.V ∘ w.φ) w.v :=
  fun τ hτ n => w.lim_v τ hτ.1 n

/-- One eventually summable bound works simultaneously for both components. -/
theorem majorants :
    Majorant w.T (P.X ∘ w.φ) ∧ Majorant w.T (P.V ∘ w.φ) := by
  have both (τ : ℝ) (hτ : τ ∈ Ico 0 w.T) (k : ℕ) :
      ∃ M : ℕ → ℝ, Summable M ∧ ∀ᶠ N in atTop, ∀ t ∈ Icc 0 τ, ∀ n,
        freq n ^ k * |P.X (w.φ N) t n| ≤ M n ∧ freq n ^ k * |P.V (w.φ N) t n| ≤ M n := by
    obtain ⟨j, _, hj⟩ :=
      Duration.eventually_mem_Icc (D := P.d ∘ w.φ) w.lim_d hτ w.sum
    refine ⟨P.envelope j k, P.envelope_sum j k, ?_⟩
    filter_upwards [hj, w.strict.tendsto_atTop.eventually (eventually_ge_atTop j)]
      with N hN hφ t ht n
    have h : |P.X (w.φ N) t n| ≤ (if n ∈ endSet P.slot (j+1) then P.bound else P.A n) ∧
        |P.V (w.φ N) t n| ≤ (if n ∈ endSet P.slot (j+1) then P.bound else P.A n) := by
      split
      · exact P.component_bounds _ _ _
      · exact P.passive_prefix hφ (hN ht) (by assumption)
    have hf : 0 ≤ freq n ^ k := by unfold freq; positivity
    exact ⟨mul_le_mul_of_nonneg_left h.1 hf, mul_le_mul_of_nonneg_left h.2 hf⟩
  constructor
  · intro τ hτ k
    obtain ⟨M, hM, h⟩ := both τ hτ k
    exact ⟨M, hM, h.mono fun _ hN t ht n => (hN t ht n).1⟩
  · intro τ hτ k
    obtain ⟨M, hM, h⟩ := both τ hτ k
    exact ⟨M, hM, h.mono fun _ hN t ht n => (hN t ht n).2⟩

/-- Every real spectral weight converges on every compact initial interval. -/
theorem weighted {τ : ℝ} (hτ : τ ∈ Ico 0 w.T) (s : ℝ) :
    (∀ᶠ N in atTop, ∀ t ∈ Icc 0 τ,
      Summable (fun n => freq n ^ s * ((P.X (w.φ N) t n - w.x t n) ^ 2 +
        (P.V (w.φ N) t n - w.v t n) ^ 2))) ∧
    TendstoUniformlyOn
      (fun N t => ∑' n, freq n ^ s * ((P.X (w.φ N) t n - w.x t n) ^ 2 +
        (P.V (w.φ N) t n - w.v t n) ^ 2))
      (fun _ => 0) atTop (Icc 0 τ) :=
  w.converges_x.weighted_pair_real w.converges_v w.majorants.1 w.majorants.2 hτ s

theorem solution : ModalSolution (β - w.B) w.T w.x w.v :=
  modalSolution (b := fun N => β - P.B (w.φ N)) (w.lim_B.const_sub β)
    (fun N => P.dx (w.φ N)) (fun N => P.dv (w.φ N))
    w.converges_x w.converges_v w.majorants.1 w.majorants.2

theorem energy {t : ℝ} (ht : t ∈ Ico 0 w.T) :
    modalEnergy (β - w.B) w.x w.v t = E + w.G + β * w.B - w.B ^ 2 / 2 :=
  energy_eq (β := β) (E := E) w.lim_B w.lim_G w.converges_x w.converges_v
    w.majorants.1 w.majorants.2 (fun N => P.energy (w.φ N)) ht

/-- A converging sequence of times may be used for evaluation. The Lipschitz
constant here is allowed to depend on the fixed mode under consideration. -/
private theorem moving {Y : ℕ → ℝ → ℝ} {u : ℕ → ℝ} {t y : ℝ}
    (hL : ∃ L : ℝ≥0, ∀ N, LipschitzWith L (Y N))
    (hY : Tendsto (fun N => Y N t) atTop (𝓝 y))
    (hu : Tendsto u atTop (𝓝 t)) :
    Tendsto (fun N => Y N (u N)) atTop (𝓝 y) := by
  obtain ⟨L, hL⟩ := hL
  have hlim : Tendsto (fun N => (L : ℝ) * dist (u N) t + dist (Y N t) y) atTop (𝓝 0) := by
    simpa using (((tendsto_iff_dist_tendsto_zero.mp hu).const_mul (L : ℝ)).add
      (tendsto_iff_dist_tendsto_zero.mp hY))
  refine tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg) ?_ hlim)
  intro N
  exact (dist_triangle _ (Y N t) _).trans (add_le_add
    ((hL N).dist_le_mul (u N) t) le_rfl)

/-- Coordinate-wise convergence along moving times includes the initial time. -/
theorem eval {u : ℕ → ℝ} {t : ℝ} (ht : 0 ≤ t) (hu : Tendsto u atTop (𝓝 t)) (n : ℕ) :
    Tendsto (fun N => P.X (w.φ N) (u N) n) atTop (𝓝 (w.x t n)) ∧
    Tendsto (fun N => P.V (w.φ N) (u N) n) atTop (𝓝 (w.v t n)) := by
  obtain ⟨L, hL⟩ := P.lipschitz_X n
  obtain ⟨K, hK⟩ := P.lipschitz_V n
  exact ⟨moving (Y := fun N t => P.X (w.φ N) t n) ⟨L, fun N => hL (w.φ N)⟩
      (w.lim_X_at ht n) hu,
    moving (Y := fun N t => P.V (w.φ N) t n) ⟨K, fun N => hK (w.φ N)⟩
      (w.lim_V_at ht n) hu⟩

/-- A fixed packet with a uniform bound on its complement at moving
evaluation times retains a positive fraction of the energy in the limit. -/
theorem transfer {t : ℝ} {u : ℕ → ℝ} {F : Finset ℕ}
    (h0 : 0 ≤ t) (hu : Tendsto u atTop (𝓝 t))
    (hpass : ∀ᶠ N in atTop, ∀ n ∉ F,
      |P.X (w.φ N) (u N) n| ≤ P.A n ∧ |P.V (w.φ N) (u N) n| ≤ P.A n) :
    (E / 2 ≤ ∑ n ∈ F, (w.x t n ^ 2 + w.v t n ^ 2) ∧
      (∑ n ∈ F, (w.x t n ^ 2 + w.v t n ^ 2)) ≤ 2 * P.bound) ∧
    ∀ n ∉ F, |w.x t n| ≤ P.A n ∧ |w.v t n| ≤ P.A n := by
  have he := w.eval h0 hu
  constructor
  · have hlim := tendsto_finsetSum
      (f := fun n N => P.X (w.φ N) (u N) n ^ 2 + P.V (w.φ N) (u N) n ^ 2)
      (a := fun n => w.x t n ^ 2 + w.v t n ^ 2) (F)
      (fun n _ => ((he n).1.pow 2).add ((he n).2.pow 2))
    have hb := hpass.mono (fun _ h => P.mass_bounds h)
    exact ⟨ge_of_tendsto hlim (hb.mono fun _ h => h.1),
      le_of_tendsto hlim (hb.mono fun _ h => h.2)⟩
  · intro n hn
    have hb := hpass.mono (fun _ h => h n hn)
    exact ⟨le_of_tendsto (he n).1.abs (hb.mono fun _ h => h.1),
      le_of_tendsto (he n).2.abs (hb.mono fun _ h => h.2)⟩

/-- Closed generation estimates. At a join, the bounds apply both to the
packet ending at that time and the packet beginning there. -/
theorem generation_bounds {j : ℕ} {t : ℝ}
    (ht : t ∈ Icc (start w.d j) (start w.d (j+1))) :
    (E / 2 ≤ ∑ n ∈ packet P.slot j, (w.x t n ^ 2 + w.v t n ^ 2) ∧
      (∑ n ∈ packet P.slot j, (w.x t n ^ 2 + w.v t n ^ 2)) ≤ 2 * P.bound) ∧
    ∀ n ∉ packet P.slot j, |w.x t n| ≤ P.A n ∧ |w.v t n| ≤ P.A n := by
  have hnonneg : 0 ≤ start w.d j := by
    simpa only [Duration.start_zero] using
      (strictMono_start w.duration_pos).monotone (Nat.zero_le j)
  have h0 := hnonneg.trans ht.1
  have hj := w.strict.tendsto_atTop.eventually (eventually_gt_atTop j)
  have hpos : ∀ᶠ N in atTop, 0 ≤ P.d (w.φ N) j :=
    hj.mono fun N hN => (P.lo_pos j).le.trans (P.duration _ _ hN).1
  obtain ⟨u, hu, hi⟩ := approx_mem_Icc (D := P.d ∘ w.φ) w.lim_d hpos ht
  exact w.transfer h0 hu ((hj.and hi).mono fun N h => P.passive _ _ h.1 _ h.2)

/-- Escape holds for the full left filter, with no choice of distinguished
times or active oscillator. -/
theorem escapes : Escape.Escapes (𝓝[<] w.T) w.x w.v (E / 2) := by
  intro R
  apply Escape.eventually_generation (strictMono_start w.duration_pos)
    (tendsto_start_tsum w.sum)
  filter_upwards [P.packet_above R] with j hj t ht
  exact ⟨packet P.slot j, hj, (w.generation_bounds ht).1.1⟩

theorem witness : P.Witness w where
  pos := w.pos
  coeff_pos := w.coeff_pos
  solution := w.solution
  energy := fun _ ht => w.energy ht
  active := fun _ ht => (w.generation_bounds (Ico_subset_Icc_self (generation_mem w.sum ht))).1
  passive := fun _ ht => (w.generation_bounds (Ico_subset_Icc_self (generation_mem w.sum ht))).2
  escapes := w.escapes

end Extraction

/-- One limiting classical modal trajectory, obtained from the uniformly
controlled finite trajectories. -/
theorem limit : ∃ w : P.Extraction, P.Witness w :=
  let ⟨w⟩ := P.extract
  ⟨w, w.witness⟩

/-- Refining a subsequence retains all compact convergence results. -/
def Extraction.refine {P : Approximation β E} (w : P.Extraction)
    (ψ : ℕ → ℕ) (hψ : StrictMono ψ) : P.Extraction where
  φ := w.φ ∘ ψ
  strict := w.strict.comp hψ
  B := w.B
  G := w.G
  d := w.d
  x := w.x
  v := w.v
  B_bound := w.B_bound
  G_bound := w.G_bound
  duration := w.duration
  sum := w.sum
  lim_B := w.lim_B.comp hψ.tendsto_atTop
  lim_G := w.lim_G.comp hψ.tendsto_atTop
  lim_d := fun j => (w.lim_d j).comp hψ.tendsto_atTop
  lim_end := w.lim_end.comp hψ.tendsto_atTop
  lim_x := fun τ hτ n => (w.lim_x τ hτ n).seq_tendstoUniformlyOn ψ hψ.tendsto_atTop
  lim_v := fun τ hτ n => (w.lim_v τ hτ n).seq_tendstoUniformlyOn ψ hψ.tendsto_atTop

/-- Record all fixed edge durations along the same subsequence as the
coordinates, offsets and end times. The number of edges per generation can
be any fixed natural number. The application takes `L = 4`. -/
theorem limit_edges {L : ℕ} (e : ℕ → ℕ → Fin L → ℝ)
    (he : ∀ N j r, 0 ≤ e N j r)
    (hd : ∀ N j, total (e N) j = P.d N j) :
    ∃ (w : P.Extraction) (u : ℕ → Fin L → ℝ),
      P.Witness w ∧ (∀ j r, Tendsto (fun N => e (w.φ N) j r) atTop (𝓝 (u j r))) ∧
      (∀ j r, u j r ∈ Icc 0 (P.hi j)) ∧ total u = w.d := by
  obtain ⟨w⟩ := P.extract
  have hh (N j : ℕ) : total (e N) j ≤ P.hi j :=
    (hd N j).trans_le (duration_bounds P.lo_pos P.duration P.stopped N j).2
  have hl (j : ℕ) : Tendsto (fun N => total (e (w.φ N)) j) atTop (𝓝 (w.d j)) :=
    (w.lim_d j).congr' (Eventually.of_forall fun _ => (hd _ _).symm)
  obtain ⟨ψ, u, hψ, hu, hu', ht⟩ := refine_edges (φ := w.φ) he hh hl
  exact ⟨w.refine ψ hψ, u, (w.refine ψ hψ).witness, hu, hu', ht⟩

/-- Retain a lower bound for the smaller active set of each individual edge.
The edge is closed at both ends. The estimate uses the genuine passive
bounds from the finite trajectories and takes no active lower bound as input. -/
theorem limit_packets {L : ℕ} (e : ℕ → ℕ → Fin L → ℝ)
    (he : ∀ N j r, 0 ≤ e N j r)
    (hd : ∀ N j, total (e N) j = P.d N j)
    (F : ℕ → Fin L → Finset ℕ)
    (hp : ∀ N j, j < N → ∀ r : Fin L,
      ∀ t ∈ Icc (edgeStart (P.d N) (e N) j r) (edgeStart (P.d N) (e N) j r + e N j r),
        ∀ n ∉ F j r, |P.X N t n| ≤ P.A n ∧ |P.V N t n| ≤ P.A n) :
    ∃ (w : P.Extraction) (u : ℕ → Fin L → ℝ),
      P.Witness w ∧ (∀ j r, Tendsto (fun N => e (w.φ N) j r) atTop (𝓝 (u j r))) ∧
      (∀ j r, u j r ∈ Icc 0 (P.hi j)) ∧ total u = w.d ∧
      ∀ j r, ∀ t ∈ Icc (edgeStart w.d u j r) (edgeStart w.d u j r + u j r),
        (E / 2 ≤ ∑ n ∈ F j r, (w.x t n ^ 2 + w.v t n ^ 2) ∧
          (∑ n ∈ F j r, (w.x t n ^ 2 + w.v t n ^ 2)) ≤ 2 * P.bound) ∧
          ∀ n ∉ F j r, |w.x t n| ≤ P.A n ∧ |w.v t n| ≤ P.A n := by
  obtain ⟨w, u, hw, hlim, hbound, htotal⟩ := P.limit_edges e he hd
  refine ⟨w, u, hw, hlim, hbound, htotal, ?_⟩
  intro j r t ht
  let a := edgeStart w.d u j r
  let aN (N : ℕ) := edgeStart (P.d (w.φ N)) (e (w.φ N)) j r
  have ha : 0 ≤ a := by
    have h0 : 0 ≤ start w.d j := by
      simpa only [Duration.start_zero] using
        (strictMono_start w.duration_pos).monotone (Nat.zero_le j)
    exact add_nonneg h0 (Finset.sum_nonneg fun i _ => (hbound j i).1)
  have haN : Tendsto aN atTop (𝓝 a) :=
    (Duration.tendsto_start (D := P.d ∘ w.φ) w.lim_d j).add
      (tendsto_finsetSum (f := fun i N => e (w.φ N) j i) (a := u j)
        (Finset.univ.filter (· < r)) (fun i _ => hlim j i))
  let s (N : ℕ) := max (aN N) (min t (aN N + e (w.φ N) j r))
  have hs : Tendsto s atTop (𝓝 t) := by
    have hl : a ≤ t := ht.1
    have hr : t ≤ a + u j r := ht.2
    simpa only [min_eq_left hr, max_eq_right hl] using
      haN.max ((tendsto_const_nhds (x := t)).min (haN.add (hlim j r)))
  apply w.transfer (ha.trans ht.1) hs
  filter_upwards [w.strict.tendsto_atTop.eventually (eventually_gt_atTop j)] with N hN
  exact hp _ _ hN r _ ⟨le_max_left _ _,
    max_le (le_add_of_nonneg_right (he _ _ _)) (min_le_right _ _)⟩

end Kirchhoff.Terminal.Approximation
