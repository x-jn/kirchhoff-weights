module

public import Unified.ZeroData
public import Damping.SparseGraph

@[expose] public section

/-!
# The zero-damping graph solution on the whole half-line

This transfers the strong undamped string to the counting-measure model.
The zero slot is inserted explicitly. Local majorants for the full graph
density use just the first moment of the displacement-velocity energy.
-/

noncomputable section
namespace Kirchhoff.Threshold.Zero

open Weights Set Filter MeasureTheory
open Damping.String (Solves)
open scoped Topology

variable {φ f g : ℝ → ℝ} {u v : ℝ → ℝ → ℝ}

theorem strain_eq (he : StringEvolution u v) (t : ℝ) (ht : 0 ≤ t) :
    Damping.Local.strain Measure.count (fun n : ℕ => (n : ℝ)) (lift u t) =
      ∑' n, (freq n * coeff (u t) n) ^ 2 := by
  let F (n : ℕ) := ‖(n : ℝ) • lift u t n‖ ^ 2
  have hF (n : ℕ) : F (n+1) = (freq n * coeff (u t) n)^2 := by
    simp only [F,freq,lift_succ,smul_eq_mul,Real.norm_eq_abs,sq_abs,Nat.cast_add,Nat.cast_one]
  have hs : Summable (fun n => F (n+1)) := (he t ht).2.2.2.2.2.1.congr fun n => (hF n).symm
  exact (Damping.String.Lift.count_sum (show F 0 = 0 by simp [F]) hs).2.trans (tsum_congr hF)

/-- The same compact bound works for the displacement, the velocity and
the extra unweighted displacement term in the graph density. -/
theorem graph_bound (hs : StrongEvolution u v) (he : StringEvolution u v)
    {T : ℝ} (hT : 0 < T) :
    ∃ g : ℕ → ℝ, Summable g ∧ ∀ t ∈ Icc 0 T, ∀ n,
      Damping.Sparse.graph n (lift u t n) (lift v t n) ≤ g n := by
  have hm := hs.toGlobalModes he
  obtain ⟨M,H,_⟩ := hm.envelope_pair hm (hs.firstMoment 0 le_rfl) hT
  let g (n : ℕ) : ℝ := Nat.casesOn n (0:ℝ) (fun i => 4 * M i)
  have hg : Summable g := (summable_nat_add_iff 1).mp (H.summable.mul_left 4)
  refine ⟨g,hg,?_⟩
  intro t ht n
  cases n with
  | zero => simp [Damping.Sparse.graph,Damping.Local.density,g]
  | succ n =>
    refine (Damping.Sparse.graph_le_weight (Nat.succ_pos n) _ _).trans ?_
    simp only [lift_succ,Nat.cast_succ]
    let e := (freq n * coeff (u t) n)^2 + coeff (v t) n ^ 2
    have hl : freq n * e ≤ M n := H.le t ht n
    have he' : 0 ≤ e := by unfold e; positivity
    have hn : 1 ≤ freq n := by simp [freq]
    change 2 * ((1 + freq n) * e) ≤ 4 * M n
    linarith only [hl,le_mul_of_one_le_left he' hn]

theorem solves (hs : StrongEvolution u v) (he : StringEvolution u v) :
    Solves (fun _ => 0) (Ici 0) (data (u 0)) (data (v 0)) (lift u) (lift v) := by
  refine ⟨rfl,rfl,self_mem_Ici,?_,?_,Measure.ae_count_iff.mpr ?_⟩
  · intro t ht
    have h0 : 0 ≤ t := ht
    obtain ⟨g,hg,hb⟩ := graph_bound hs he (T := t+1) (by linarith)
    exact Damping.Sparse.domain_of_graph_bound hg (hb t ⟨ht,(lt_add_one _).le⟩)
  · intro t ht
    have h0 : 0 ≤ t := ht
    obtain ⟨g,hg,hb⟩ := graph_bound hs he (T := t+1) (by linarith)
    refine Damping.Sparse.continuous_graph_of_local_bound (u := lift u) (v := lift v)
      ht ?_ ?_ hg ?_
    · rintro (_|n)
      · exact continuousWithinAt_const
      · exact ((he t ht).2.2.2.2.2.2 n).1.continuousWithinAt
    · rintro (_|n)
      · exact continuousWithinAt_const
      · exact ((he t ht).2.2.2.2.2.2 n).2.continuousWithinAt
    · filter_upwards [self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds (lt_add_one t))] with s hs' hi
      exact hb s ⟨hs',hi⟩
  intro n
  refine ⟨rfl,rfl,?_,?_⟩
  · intro t ht
    cases n with
    | zero => exact hasDerivWithinAt_const _ _ _
    | succ n => exact ((he t ht).2.2.2.2.2.2 n).1
  · intro t ht
    cases n with
    | zero =>
      simp only [lift_zero,smul_zero,sub_zero]
      exact hasDerivWithinAt_const _ _ _
    | succ n =>
      apply ((he t ht).2.2.2.2.2.2 n).2.congr_deriv
      rw [strain_eq he t ht]
      simp only [lift_succ,Nat.cast_add,Nat.cast_one,freq,smul_eq_mul]
      ring

theorem of_global (h : GlobalString f g) :
    ∃ u v : ℝ → ℝ → ℝ, StringEvolution u v ∧ StrongEvolution u v ∧
      Solves (fun _ => 0) (Ici 0) (data f) (data g) (lift u) (lift v) := by
  obtain ⟨u,v,hu,hv,he,hs⟩ := h
  refine ⟨u,v,he,hs,?_⟩
  rw [← data_eq hu,← data_eq hv]
  exact solves hs he

theorem global_count (hw : IsWeight φ) (hd : ¬ FiniteWeight φ)
    (hfg : ∃ r > 0, InitialEnergy φ r f g) :
    ∃ a b : ℝ → ℕ → ℝ,
      Damping.Local.IsSolution Measure.count (fun n : ℕ => (n : ℝ)) (fun _ => 0)
        (fun s => 1+s) (Ici 0) 0 (data f) (data g) a b := by
  obtain ⟨u,v,_,_,h⟩ := of_global (global_of_divergent hw hd hfg)
  exact ⟨lift u,lift v,h.2.2⟩

end Kirchhoff.Threshold.Zero

