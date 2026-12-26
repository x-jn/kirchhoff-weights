module

public import Kirchhoff.Gevrey.FixedTerminal

@[expose] public section

/-!
# Retaining the physical clock during fixed-energy extraction

The qualitative extraction keeps a finite exceptional set on each
compact subinterval. For a rate we retain the limiting durations and
the actual two-slot packet at the limiting time. At joins the argument
uses moving evaluation times in the same closed generation.

Adapted from Jianuo Xu, Analysis/Terminal and Analysis/TerminalData,
4b330a2d82b80b1d2d35148af923ff28271aed96 (CC BY 4.0), and the
fixed-energy version in Gevrey/FixedTerminalData.
-/

noncomputable section
namespace Kirchhoff.Gevrey.Scale

open Real Set Filter Duration Analysis.Limit
open Terminal (packet endSet)
open FixedTerminal (Approximation)
open scoped Topology NNReal

variable {β E : ℝ}

/-- Every passive restriction refers to the same limiting clock d. -/
structure Timed {P : Approximation β E} (w : P.Trajectory) (d : ℕ → ℝ) : Prop where
  terminal : w.T = ∑' j, d j
  bounds : ∀ j, d j ∈ Icc (P.lo j) (P.hi j)
  sum : Summable d
  passive : ∀ t ∈ Ico 0 w.T, ∀ n ∉ packet P.slot (generation d t),
    |w.x t n| ≤ P.A n ∧ |w.v t n| ≤ P.A n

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


variable (P : Approximation β E)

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
  obtain ⟨i, hi, hi'⟩ := locate P (N := φ N) (hN ht)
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
theorem extract_timed : ∃ (w : P.Trajectory) (d : ℕ → ℝ), Timed w d := by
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
    apply majorant P (fun _ _ _ => (P.component_bounds _ _ _).1)
    intro τ hτ
    obtain ⟨F, hF⟩ := compact_passive P hϕ hd' hs hτ
    exact ⟨F, hF.mono fun _ hN t ht n hn => (hN t ht n hn).1⟩
  have hV : Majorant T (P.V ∘ ϕ) := by
    apply majorant P (fun _ _ _ => (P.component_bounds _ _ _).2)
    intro τ hτ
    obtain ⟨F, hF⟩ := compact_passive P hϕ hd' hs hτ
    exact ⟨F, hF.mono fun _ hN t ht n hn => (hN t ht n hn).2⟩
  obtain ⟨p, hp, hxp⟩ := Trace.endpoint hT he' (Y := P.X ∘ ϕ) (y := x)
    (fun n => ⟨Lx n, fun N => hLx n (ϕ N)⟩) (fun _ ht => hx.coord ht)
  obtain ⟨q, hq, hvq⟩ := Trace.endpoint hT he' (Y := P.V ∘ ϕ) (y := v)
    (fun n => ⟨Lv n, fun N => hLv n (ϕ N)⟩) (fun _ ht => hv.coord ht)
  refine ⟨⟨T, x, v, p, q, hT, ?_, ?_, ?_, hxp, hvq, ?_⟩, d, rfl, hb, hs, ?_⟩
  · exact modalSolution (b := fun _ => β) tendsto_const_nhds
      (fun N => P.dx (ϕ N)) (fun N => P.dv (ϕ N)) hx hv hX hV
  · intro t ht
    exact tendsto_nhds_unique_of_eventuallyEq
      (energy_tendsto (b := fun _ => β) tendsto_const_nhds hx hv hX hV ht)
      tendsto_const_nhds (Eventually.of_forall fun N => P.energy (ϕ N) t)
  · intro τ hτ
    obtain ⟨F, hF⟩ := compact_passive P hϕ hd' hs hτ
    refine ⟨F, fun t ht n hn => ?_⟩
    exact ⟨le_of_tendsto ((hx τ hτ n).tendsto_at ht).abs
        (hF.mono fun _ hN => (hN t ht n hn).1),
      le_of_tendsto ((hv τ hτ n).tendsto_at ht).abs
        (hF.mono fun _ hN => (hN t ht n hn).2)⟩
  · intro n
    have h := terminal_eventually P hϕ n
    exact ⟨le_of_tendsto (hp n).abs (h.mono fun _ hN => hN.1),
      le_of_tendsto (hq n).abs (h.mono fun _ hN => hN.2)⟩
  · intro t ht n hn
    let j := generation d t
    have hj := hϕ.tendsto_atTop.eventually (eventually_gt_atTop j)
    have hpos : ∀ᶠ N in atTop, 0 ≤ P.d (ϕ N) j :=
      hj.mono fun N hN => (P.lo_pos j).le.trans (P.duration _ _ hN).1
    have hmem : t ∈ Icc (start d j) (start d (j+1)) :=
      Ico_subset_Icc_self (Duration.generation_mem hs ht)
    obtain ⟨u, hu, hi⟩ := approx_mem_Icc (D := P.d ∘ ϕ) hd' hpos hmem
    have hpass := (hj.and hi).mono fun N h => P.passive _ _ h.1 _ h.2 n hn
    have hm := moving (Y := fun N t => P.X (ϕ N) t n)
      ⟨Lx n, fun N => hLx n (ϕ N)⟩ (hx.coord ht n) hu
    have hk := moving (Y := fun N t => P.V (ϕ N) t n)
      ⟨Lv n, fun N => hLv n (ϕ N)⟩ (hv.coord ht n) hu
    exact ⟨le_of_tendsto hm.abs (hpass.mono fun _ h => h.1),
      le_of_tendsto hk.abs (hpass.mono fun _ h => h.2)⟩

#print axioms extract_timed

end Kirchhoff.Gevrey.Scale
