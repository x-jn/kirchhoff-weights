module

public import Damping.TerminalExtract
public import Damping.TerminalEquations

@[expose] public section

/-!
# Dynamics and energy up to the accumulation time

Only eventual prefix equations are used. In particular the derivative at
the initial instant is taken on the closed half-line.
-/

noncomputable section
namespace Damping.Terminal.Approximation

open Kirchhoff Set Filter
open Kirchhoff.Duration Kirchhoff.Analysis.Limit
open scoped Topology NNReal

variable {β E : ℝ} {γ : ℝ → ℝ} {P : Approximation β E γ}

theorem energy_clamped {N : ℕ} {t : ℝ} (ht : t ∈ Icc 0 (P.finish N)) :
    modalEnergy β (P.Xc N) (P.Vc N) t = modalEnergy β (P.X N) (P.V N) t := by
  unfold modalEnergy modalStrain
  simp only [P.Xc_eq ht,P.Vc_eq ht]

namespace Trajectory

variable (S : P.Trajectory)

def T : ℝ := ∑' j, S.d j

theorem d_pos (j : ℕ) : 0 < S.d j := (P.lo_pos j).trans_le (S.intervals j).1

theorem pos : 0 < S.T := Duration.tsum_pos S.d_pos S.summable

theorem bounded : S.T ≤ ∑' j, P.hi j :=
  S.summable.tsum_le_tsum (fun j => (S.intervals j).2) P.hi_sum

theorem start_lt (j : ℕ) : start S.d j < S.T :=
  start_lt_tsum S.d_pos S.summable j

theorem start_nonneg (j : ℕ) : 0 ≤ start S.d j := by
  simpa using (strictMono_start S.d_pos).monotone (Nat.zero_le j)

theorem interval_subset (j : ℕ) :
    Icc (start S.d j) (start S.d (j+1)) ⊆ Ico 0 S.T :=
  fun _ ht => ⟨(S.start_nonneg j).trans ht.1,ht.2.trans_lt (S.start_lt _)⟩

theorem before {τ : ℝ} (hτ : τ ∈ Ico 0 S.T) :
    ∀ᶠ N in atTop, Icc 0 τ ⊆ Icc 0 (P.finish (S.φ N)) := by
  filter_upwards [S.ends.eventually (eventually_gt_nhds hτ.2)] with N hN
  exact Icc_subset_Icc_right hN.le

theorem prefix_X : PrefixDeriv S.T (P.Xc ∘ S.φ)
    (fun N t n => freq n * P.Vc (S.φ N) t n) := by
  intro τ hτ n
  filter_upwards [S.before hτ] with N hN t ht
  rw [P.Vc_eq (hN ht)]
  apply ((P.dx _ _ (hN ht) n).mono hN).congr
  · intro s hs
    exact congrFun (P.Xc_eq (hN hs)) n
  · exact congrFun (P.Xc_eq (hN ht)) n

theorem prefix_V : PrefixDeriv S.T (P.Vc ∘ S.φ) (fun N t n =>
    -freq n * (β + modalStrain (P.Xc (S.φ N)) t) * P.Xc (S.φ N) t n -
      2 * Real.sqrt β * γ (freq n) * P.Vc (S.φ N) t n) := by
  intro τ hτ n
  filter_upwards [S.before hτ] with N hN t ht
  have hStr : modalStrain (P.Xc (S.φ N)) t = modalStrain (P.X (S.φ N)) t := by
    unfold modalStrain
    simp only [P.Xc_eq (hN ht)]
  rw [hStr, P.Xc_eq (hN ht), P.Vc_eq (hN ht)]
  apply ((P.dv _ _ (hN ht) n).mono hN).congr
  · intro s hs
    exact congrFun (P.Vc_eq (hN hs)) n
  · exact congrFun (P.Vc_eq (hN ht)) n

/-- The limit solves the coupled nonlinear system, including at all joins. -/
theorem modes : Modes β γ S.T S.x S.v :=
  modes_of_prefix S.prefix_X S.prefix_V
    (fun N n => ((P.lipschitz_X n).choose_spec (S.φ N)).continuous)
    (fun N n => ((P.lipschitz_V n).choose_spec (S.φ N)).continuous)
    S.convX S.convV S.majorX S.majorV

theorem energy_limit {t : ℝ} (ht : t ∈ Ico 0 S.T) :
    Tendsto (fun N => modalEnergy β (P.X (S.φ N)) (P.V (S.φ N)) t) atTop
      (𝓝 (modalEnergy β S.x S.v t)) := by
  apply (energy_tendsto (b := fun _ => β) tendsto_const_nhds
    S.convX S.convV S.majorX S.majorV ht).congr'
  filter_upwards [S.before ht] with N hN
  exact energy_clamped (hN ⟨ht.1,le_rfl⟩)

theorem energy {t : ℝ} (ht : t ∈ Ico 0 S.T) :
    modalEnergy β S.x S.v t ∈ Icc (3 * E / 4) E := by
  apply isClosed_Icc.mem_of_tendsto (S.energy_limit ht)
  filter_upwards [S.before ht,S.strict.tendsto_atTop.eventually (eventually_gt_atTop 0)]
    with N hN hpos
  exact ⟨P.lower _ hpos t (hN ⟨ht.1,le_rfl⟩),P.upper _ t (hN ⟨ht.1,le_rfl⟩)⟩

theorem initial : modalEnergy β S.x S.v 0 = E := by
  apply tendsto_nhds_unique_of_eventuallyEq (S.energy_limit ⟨le_rfl,S.pos⟩)
    tendsto_const_nhds
  filter_upwards [S.strict.tendsto_atTop.eventually (eventually_gt_atTop 0)] with N hN
  exact P.initial _ hN

theorem prepared (n : ℕ) : S.x 0 n ^ 2 + S.v 0 n ^ 2 ≤ P.B n ^ 2 := by
  have h0 : (0 : ℝ) ∈ Ico 0 S.T := ⟨le_rfl,S.pos⟩
  apply le_of_tendsto (((S.convX.coord h0 n).pow 2).add ((S.convV.coord h0 n).pow 2))
  filter_upwards [S.strict.tendsto_atTop.eventually (P.prepared n)] with N hN
  have hz : (0 : ℝ) ∈ Icc 0 (P.finish (S.φ N)) := ⟨le_rfl,P.finish_nonneg _⟩
  simpa only [Function.comp_apply,P.Xc_eq hz,P.Vc_eq hz] using hN

end Trajectory
end Damping.Terminal.Approximation
