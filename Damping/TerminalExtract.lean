module

public import Damping.TerminalBounds

@[expose] public section

/-!
# Simultaneous extraction of times, displacements and velocities

One subsequence suffices for all the limits. Rapid decay of the two
sequences on compact intervals follows from the common passive envelope
and finiteness of each active packet.
Adapted from Jianuo Xu, Kirchhoff/Gevrey/FixedTerminalData.lean,
ce2beb3e420baa4b9fc26f1520cacfe27ef0c743 (CC BY 4.0).
-/

noncomputable section
namespace Damping.Terminal.Approximation

open Kirchhoff Set Filter
open Kirchhoff.Duration Kirchhoff.Analysis.Limit
open scoped Topology NNReal

variable {β E : ℝ} {γ : ℝ → ℝ} (P : Approximation β E γ)

/-- All fields record convergence or compactness estimates, before
identifying the equations or energy of the limit. -/
structure Trajectory (P : Approximation β E γ) where
  d : ℕ → ℝ
  intervals : ∀ j, d j ∈ Icc (P.lo j) (P.hi j)
  summable : Summable d
  φ : ℕ → ℕ
  strict : StrictMono φ
  durations : ∀ j, Tendsto (fun N => P.d (φ N) j) atTop (𝓝 (d j))
  ends : Tendsto (fun N => P.finish (φ N)) atTop (𝓝 (∑' j, d j))
  x : ℝ → ℕ → ℝ
  v : ℝ → ℕ → ℝ
  contX : ∀ n, Continuous (fun t => x t n)
  contV : ∀ n, Continuous (fun t => v t n)
  convX : Converges (∑' j, d j) (P.Xc ∘ φ) x
  convV : Converges (∑' j, d j) (P.Vc ∘ φ) v
  majorX : Majorant (∑' j, d j) (P.Xc ∘ φ)
  majorV : Majorant (∑' j, d j) (P.Vc ∘ φ)

private theorem locate {N j : ℕ} {t : ℝ} (ht : t ∈ Ico 0 (start (P.d N) j)) :
    ∃ i < j, t ∈ Icc (start (P.d N) i) (start (P.d N) (i+1)) := by
  induction j with
  | zero => simp at ht
  | succ j ih =>
    rcases lt_or_ge t (start (P.d N) j) with h | h
    · obtain ⟨i, hi, hi'⟩ := ih ⟨ht.1, h⟩
      exact ⟨i, Nat.lt_succ_of_lt hi, hi'⟩
    · exact ⟨j, Nat.lt_succ_self j, h, ht.2.le⟩

/-- Outside a finite union of packets, the entire compact interval is passive. -/
private theorem compact_passive {φ : ℕ → ℕ} {d : ℕ → ℝ} (hφ : StrictMono φ)
    (hd : ∀ j, Tendsto (fun N => P.d (φ N) j) atTop (𝓝 (d j)))
    (hs : Summable d) {τ : ℝ} (hτ : τ ∈ Ico 0 (∑' j, d j)) :
    ∃ F : Finset ℕ, ∀ᶠ N in atTop, ∀ t ∈ Icc 0 τ, ∀ n ∉ F,
      |P.Xc (φ N) t n| ≤ P.A n ∧ |P.Vc (φ N) t n| ≤ P.A n := by
  obtain ⟨j, _, hj⟩ := Duration.eventually_mem_Icc (D := P.d ∘ φ) hd hτ hs
  refine ⟨(Finset.range j).biUnion P.packet, ?_⟩
  filter_upwards [hj, hφ.tendsto_atTop.eventually (eventually_ge_atTop j)]
    with N hN hNj t ht n hn
  obtain ⟨i, hi, hi'⟩ := P.locate (N := φ N) (hN ht)
  have ht' := P.interval_subset _ _ (hi.trans_le hNj) hi'
  rw [P.Xc_eq ht', P.Vc_eq ht']
  apply P.passive _ _ (hi.trans_le hNj) _ hi' n
  exact fun h => hn (Finset.mem_biUnion.mpr ⟨i, Finset.mem_range.mpr hi, h⟩)

private theorem majorant {T : ℝ} {Y : ℕ → ℝ → ℕ → ℝ}
    (hb : ∀ N t n, |Y N t n| ≤ 1)
    (hp : ∀ τ ∈ Ico 0 T, ∃ F : Finset ℕ, ∀ᶠ N in atTop, ∀ t ∈ Icc 0 τ,
      ∀ n ∉ F, |Y N t n| ≤ P.A n) : Majorant T Y := by
  intro τ hτ k
  obtain ⟨F, hF⟩ := hp τ hτ
  refine ⟨fun n => freq n ^ k * (if n ∈ F then 1 else P.A n), ?_, ?_⟩
  · apply Summable.of_norm_bounded_eventually (P.rapid k)
    filter_upwards [F.eventually_cofinite_notMem] with n hn
    have h := P.nonneg n
    rw [ite_eq_right hn, Real.norm_eq_abs, abs_of_nonneg (by unfold freq; positivity)]
  · filter_upwards [hF] with N hN t ht n
    apply mul_le_mul_of_nonneg_left _ (by unfold freq; positivity)
    split
    · exact hb N t n
    · exact hN t ht n (by assumption)

/-- Extract both state components on the same subsequence as the durations. -/
theorem extract : Nonempty P.Trajectory := by
  have h₀ : ∀ _ : ℕ, (0 : ℝ) ∈ Icc 0 0 := fun _ => ⟨le_rfl, le_rfl⟩
  obtain ⟨φ, _, _, d, hφ, _, _, _, _, hd, hb, hs, he⟩ :=
    Duration.extract (B := fun _ => 0) (G := fun _ => 0)
      h₀ h₀ P.lo_pos P.hi_sum P.duration P.stopped
  let T := ∑' j, d j
  choose Lx hLx using P.lipschitz_X
  choose Lv hLv using P.lipschitz_V
  let A (N : ℕ) (t : ℝ) := Sum.elim (P.Xc (φ N) t) (P.Vc (φ N) t)
  have hL : ∀ i N, LipschitzWith (Sum.elim Lx Lv i) (fun t => A N t i) := by
    rintro (n | n) N
    · exact hLx n _
    · exact hLv n _
  have hA : ∀ N t i, |A N t i| ≤ 1 := by
    rintro N t (n | n)
    · exact (P.bounded _ t n).1
    · exact (P.bounded _ t n).2
  obtain ⟨ψ, hψ, a, hLip, _, ha⟩ :=
    diagonal_compact_lipschitz (a := A) (B := fun _ => 1) hL hA
  let ϕ := φ ∘ ψ
  have hϕ : StrictMono ϕ := hφ.comp hψ
  have hd' : ∀ j, Tendsto (fun N => P.d (ϕ N) j) atTop (𝓝 (d j)) :=
    fun j => (hd j).comp hψ.tendsto_atTop
  have he' : Tendsto (fun N => start (P.d (ϕ N)) (ϕ N)) atTop (𝓝 T) :=
    he.comp hψ.tendsto_atTop
  let x (t : ℝ) (n : ℕ) := a t (.inl n)
  let v (t : ℝ) (n : ℕ) := a t (.inr n)
  have hx : Converges T (P.Xc ∘ ϕ) x := fun _ _ n => ha _ isCompact_Icc (.inl n)
  have hv : Converges T (P.Vc ∘ ϕ) v := fun _ _ n => ha _ isCompact_Icc (.inr n)
  have hX : Majorant T (P.Xc ∘ ϕ) := by
    apply P.majorant (fun _ _ _ => (P.bounded _ _ _).1)
    intro τ hτ
    obtain ⟨F, hF⟩ := P.compact_passive hϕ hd' hs hτ
    exact ⟨F, hF.mono fun _ hN t ht n hn => (hN t ht n hn).1⟩
  have hV : Majorant T (P.Vc ∘ ϕ) := by
    apply P.majorant (fun _ _ _ => (P.bounded _ _ _).2)
    intro τ hτ
    obtain ⟨F, hF⟩ := P.compact_passive hϕ hd' hs hτ
    exact ⟨F, hF.mono fun _ hN t ht n hn => (hN t ht n hn).2⟩
  exact ⟨⟨d, hb, hs, ϕ, hϕ, hd', he', x, v, fun n => (hLip (.inl n)).continuous,
    fun n => (hLip (.inr n)).continuous, hx, hv, hX, hV⟩⟩

end Damping.Terminal.Approximation
