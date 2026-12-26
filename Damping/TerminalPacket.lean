module

public import Damping.TerminalMotion

@[expose] public section

/-!
# Energy on every active packet, including both endpoints

The open arcs first inherit the passive bounds by convergence at a fixed
time. Continuity then covers both endpoints. In particular a limiting join
may move relative to the approximating joins in either direction.
-/

noncomputable section
namespace Damping.Terminal.Approximation.Trajectory

open Kirchhoff Set Filter
open Kirchhoff.Duration Kirchhoff.Analysis.Limit
open scoped Topology

variable {β E : ℝ} {γ : ℝ → ℝ} {P : Approximation β E γ} (S : P.Trajectory)

theorem passive {j : ℕ} {t : ℝ} (ht : t ∈ Icc (start S.d j) (start S.d (j+1)))
    {n : ℕ} (hn : n ∉ P.packet j) : |S.x t n| ≤ P.A n ∧ |S.v t n| ≤ P.A n := by
  have hcl : IsClosed {s : ℝ | |S.x s n| ≤ P.A n ∧ |S.v s n| ≤ P.A n} :=
    (isClosed_le (S.contX n).abs continuous_const).inter
      (isClosed_le (S.contV n).abs continuous_const)
  rw [← closure_Ioo (strictMono_start S.d_pos (Nat.lt_succ_self j)).ne] at ht
  refine closure_minimal ?_ hcl ht
  intro s hs
  have hs' := S.interval_subset j (mem_Icc_of_Ioo hs)
  have hbound : ∀ᶠ N in atTop,
      |(P.Xc ∘ S.φ) N s n| ≤ P.A n ∧ |(P.Vc ∘ S.φ) N s n| ≤ P.A n := by
    filter_upwards [Duration.eventually_mem_Ico (D := P.d ∘ S.φ) S.durations hs,
      S.strict.tendsto_atTop.eventually (eventually_gt_atTop j)] with N hN hj
    have hm := Ico_subset_Icc_self hN
    have hu := P.interval_subset (S.φ N) j hj hm
    simp only [Function.comp_apply, P.Xc_eq hu, P.Vc_eq hu]
    exact P.passive _ _ hj s hm n hn
  exact ⟨le_of_tendsto (S.convX.coord hs' n).abs (hbound.mono fun _ h => h.1),
    le_of_tendsto (S.convV.coord hs' n).abs (hbound.mono fun _ h => h.2)⟩

/-- All fixed coordinates converge to small terminal values. -/
theorem endpoint (n : ℕ) : |S.x S.T n| ≤ P.A n ∧ |S.v S.T n| ≤ P.A n := by
  have hbound : ∀ᶠ j in atTop,
      |S.x (start S.d j) n| ≤ P.A n ∧ |S.v (start S.d j) n| ≤ P.A n := by
    filter_upwards [P.high (freq n + 1)] with j hj
    apply S.passive (j := j)
      ⟨le_rfl,(strictMono_start S.d_pos (Nat.lt_succ_self j)).le⟩
    intro hn
    linarith [hj n hn]
  have hlim : Tendsto (start S.d) atTop (𝓝 S.T) := tendsto_start_tsum S.summable
  exact ⟨le_of_tendsto (((S.contX n).tendsto S.T).comp hlim).abs
      (hbound.mono fun _ h => h.1),
    le_of_tendsto (((S.contV n).tendsto S.T).comp hlim).abs
      (hbound.mono fun _ h => h.2)⟩

/-- Retention of at least three quarters of the initial energy, together
with the passive budget, puts half the initial energy on the packet. -/
theorem packet_lower {j : ℕ} {t : ℝ} (ht : t ∈ Icc (start S.d j) (start S.d (j+1))) :
    E / 2 ≤ ∑ n ∈ P.packet j, (S.x t n ^ 2 + S.v t n ^ 2) := by
  have ht' := S.interval_subset j ht
  have he := S.energy ht'
  have hem : modalEnergy β S.x S.v t ∈ Ioc 0 1 :=
    ⟨by linarith [he.1,P.energy_pos],he.2.trans P.energy_le⟩
  refine le_trans (b := modalEnergy β S.x S.v t - E / 4) (by linarith [he.1]) ?_
  apply Escape.active_of_passive (B := 0) (G := 0) P.hβ hem ⟨le_rfl,by linarith [P.hβ.1]⟩
    le_rfl (S.modes.rapidX.square.summable ht') (S.modes.rapidV.square.summable ht') _
    P.square P.small (fun _ hn => S.passive ht hn)
  simp [modalEnergy,modalStrain]

/-- The lower bound is a full left-filter statement, not a statement
only for a sequence of chosen nodes. -/
theorem escapes : Escape.Escapes (𝓝[<] S.T) S.x S.v (E/2) := by
  intro R
  apply Escape.eventually_generation (strictMono_start S.d_pos)
    (tendsto_start_tsum S.summable)
  filter_upwards [P.high R] with j hj t ht
  exact ⟨P.packet j,hj,S.packet_lower ht⟩

end Damping.Terminal.Approximation.Trajectory
