module

public import Damping.CarlemanBound
public import Damping.CarlemanPositive
public import Damping.PowersSharpData
public import Unified.JoinString

@[expose] public section

/-!
# The Denjoy–Carleman dichotomy for bounded regular damping

For a fixed damping profile, one diagonal weight gives one trajectory.
The weighted data belong to its actual initial field and velocity.
Thus all Beurling bounds, every divergent norm and the obstruction to
continuation concern precisely the same pair.
-/

noncomputable section

open Set Filter MeasureTheory Kirchhoff Kirchhoff.Weights Kirchhoff.Threshold.Zero
open scoped Topology

namespace Damping.Carleman

variable {M : ℕ → ℝ} {γ φ : ℝ → ℝ} {G τ ε : ℝ}

/-- Recover both fixed odd periodic extensions from a single weighted
estimate on the physical field. Only the moment with exponents 2 and 4
is needed here. -/
theorem beurling_of_singularity {w : ℝ → ℝ → ℝ} {T c : ℝ} (hM : DCSequence M)
    (h : String.PhysicalSingularity γ φ T c w)
    (hd : ∀ k : ℕ, 1 ≤ k → ∃ D : ℝ, ∀ x : ℝ, 1 ≤ x → psi M ((k:ℝ) * x) ≤ φ x + D) :
    Beurling M (w 0) ∧ Beurling M (velocity w 0) := by
  have hzero : 0 ∈ Ico 0 T := ⟨le_rfl,h.time_pos⟩
  have hf := continuousOn_spaceSlice h.equation.smooth.continuousOn hzero
  have hg := continuousOn_spaceSlice h.equation.smoothVelocity.continuousOn hzero
  have hs := h.data 2 4 (by norm_num) (by norm_num)
  simp only [Real.rpow_ofNat] at hs
  refine ⟨dc_beurling hM hf ?_ hd,dc_beurling hM hg ?_ hd⟩
  · refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) hs
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg _)) (by positivity)
  · refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) hs
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (sq_nonneg _)) (by positivity)

/-- The construction with its strong operator realization, terminal
weak trace and loss bound. All derivative bases use this one field. -/
theorem short_strong (hM : DCSequence M) (hγ : RegularDamping γ) (hb : ∀ x ≥ 1, γ x ≤ G)
    (hn : ¬ QuasiAnalytic M) (hτ : 0 < τ) (hε : 0 < ε) :
    ∃ φ : ℝ → ℝ, Weight φ ∧ Converges γ φ ∧
      ∃ Q : Damping.Terminal.Approximation (1/2000) (1001/2000) γ,
        ∃ S : Q.Trajectory, S.StrongConclusion φ ∧
          Beurling M (S.field 0) ∧ Beurling M (velocity S.field 0) ∧
          S.time < τ ∧ 4 * (∫ s in Ico 0 S.time, String.spatialPower γ S.field s) < ε := by
  have hs := not_not.mp (mt hM.quasiAnalytic_iff_not_summable.mpr hn)
  obtain ⟨φ,hp,hm,hi,hdom⟩ := dc_diagonal hM hs
  have hφ : Weight φ := ⟨hm,hp⟩
  have hfin := (converges_iff hγ hb hφ).mpr hi
  obtain ⟨Q,S,hS,ht,hl⟩ := short_strong_string hγ hφ hfin hτ hε
  obtain ⟨hf,hg⟩ := beurling_of_singularity hM hS.physical hdom
  exact ⟨φ,hφ,hfin,Q,S,hS,hf,hg,ht,hl⟩

/-- The physical counterexample, with arbitrarily short lifetime and
arbitrarily small total dissipation. No spectral solution starting
from these same traces can reach the terminal time. -/
theorem breakdown (hM : DCSequence M) (hγ : RegularDamping γ) (hb : ∀ x ≥ 1, γ x ≤ G)
    (hn : ¬ QuasiAnalytic M) (hτ : 0 < τ) (hε : 0 < ε) :
    ∃ (T : ℝ) (w : ℝ → ℝ → ℝ), T ∈ Ioo 0 τ ∧
      Beurling M (w 0) ∧ Beurling M (velocity w 0) ∧
      String.Classical γ w T (w 0) (velocity w 0) ∧
      (∀ t ∈ Ico 0 T, ∀ q : ℝ, InDomain q (w t) ∧ InDomain q (velocity w t)) ∧
      NoStrongTrace w T ∧
      (∀ σ : ℝ, 0 < σ →
        Tendsto (fun t => normSq (1/2+σ) (w t) + normSq σ (velocity w t)) (𝓝[<] T) atTop) ∧
      IntegrableOn (String.spatialPower γ w) (Ico 0 T) ∧
      4 * (∫ s in Ico 0 T, String.spatialPower γ w s) < ε ∧
      (∃ u v, String.Solves γ (Ico 0 T) (data (w 0)) (data (velocity w 0)) u v ∧
        w = String.wave u ∧ ∀ t ∈ Ico 0 T, ∀ n,
          coeff (w t) n = u t (n+1) ∧ coeff (velocity w t) n = v t (n+1)) ∧
      ∀ J : Set ℝ, J.OrdConnected → T ∈ J →
        ¬ ∃ u v, String.Solves γ J (data (w 0)) (data (velocity w 0)) u v := by
  obtain ⟨_,_,_,_,S,hS,hf,hg,ht,hl⟩ := short_strong hM hγ hb hn hτ hε
  have h := hS.physical
  refine ⟨S.time,S.field,⟨h.time_pos,ht⟩,hf,hg,h.equation,h.domains,h.noTrace,h.blowup,
    h.lifetime.1,hl,?_,S.no_continuation (fun n => hγ.2.1 n (Nat.cast_nonneg _))⟩
  rw [S.data_initial.1,S.data_initial.2]
  exact ⟨_,_,S.solves,rfl,fun _ ht =>
    S.solves.coefficients S.normalized.rapidX.div_freq S.normalized.rapidV ht⟩

/-- Even a single global smooth realization for each Roumieu pair
characterizes quasi-analyticity for the fixed bounded damping. -/
theorem quasiAnalytic_iff_global (hM : DCSequence M) (hγ : RegularDamping γ)
    (hb : ∀ x ≥ 1, γ x ≤ G) :
    QuasiAnalytic M ↔ ∀ f g, Roumieu M f → Roumieu M g → Powers.DirichletSolution γ f g := by
  refine ⟨fun hq _ _ => dirichletSolution hM hγ hb hq,fun hu => ?_⟩
  by_contra hn
  obtain ⟨_,_,_,_,S,_,hf,hg,_⟩ := short_strong hM hγ hb hn zero_lt_one zero_lt_one
  exact S.no_dirichlet_solution (fun n => hγ.2.1 n (Nat.cast_nonneg _))
    (hu _ _ hf.roumieu hg.roumieu)

/-- The same threshold in the spectral solution class used for
uniqueness and continuation, without presupposing a smooth wave. -/
theorem quasiAnalytic_iff_spectral (hM : DCSequence M) (hγ : RegularDamping γ)
    (hb : ∀ x ≥ 1, γ x ≤ G) :
    QuasiAnalytic M ↔ ∀ f g, Roumieu M f → Roumieu M g →
      GloballySolvable Measure.count (fun n : ℕ => (n : ℝ)) (fun n : ℕ => γ n)
        (fun s => 1+s) (data f) (data g) := by
  refine ⟨fun hq _ _ => globallySolvable hM hγ hb hq,fun hu => ?_⟩
  by_contra hn
  obtain ⟨_,_,_,_,S,_,hf,hg,_⟩ := short_strong hM hγ hb hn zero_lt_one zero_lt_one
  obtain ⟨u,v,h,_⟩ := hu _ _ hf.roumieu hg.roumieu
  exact S.no_continuation (fun n => hγ.2.1 n (Nat.cast_nonneg _)) _ ordConnected_Ici
    S.time_pos.le ⟨u,v,rfl,rfl,h⟩

/-- Constant friction, including zero. The coefficient of velocity
in the equation is twice the multiplier G. -/
theorem constant_iff (hM : DCSequence M) (hG : 0 ≤ G) :
    QuasiAnalytic M ↔ ∀ f g, Roumieu M f → Roumieu M g →
      Powers.DirichletSolution (fun _ => G) f g := by
  have hr : RegularDamping (fun _ => G) := by
    refine ⟨monotoneOn_const,fun _ _ => hG,0,zero_lt_one,?_⟩
    intro x _ y _ _
    simp
  exact quasiAnalytic_iff_global hM hr (G := G) (fun _ _ => le_rfl)

end Damping.Carleman
