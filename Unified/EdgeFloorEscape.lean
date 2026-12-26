module

public import Unified.EdgeFloorMotion

@[expose] public section

/-!
# High-frequency tails and the energy-space obstruction

The exact active set eventually avoids every prescribed frequency
cutoff. This gives the spectral tail estimate directly, before taking
any positive moment. It also excludes every strongly convergent net of
energy data approaching the endpoint.
-/

noncomputable section
namespace Kirchhoff.Unified.Join.EdgeFloor

open Cascade Filter Set
open Damping.Terminal (Approximation)
open Damping.Waits (middle)
open scoped Topology

variable {a R c T β E L : ℝ} {γ : ℝ → ℝ}
    {S H : ℕ → ℝ} {p : ℕ → ℕ} {e : Label ↪ ℕ} {Q : Approximation β E γ}
    {Z : Q.Trajectory} {τ : ℕ → ℝ}
    (d : EdgeFloor a R c T L S H p e Z τ)
include d

theorem late_edge (r : ℝ) :
    ∀ᶠ t in 𝓝[<] Z.T, ∃ m, t ∈ closedEdge S H p τ m ∧
      ∀ n ∈ (activeAt m).map e, r < freq n := by
  obtain ⟨j,hj⟩ := eventually_atTop.mp (high_labels e (r+1))
  filter_upwards [Damping.Terminal.eventually_covered d.toEdgeClock.edge_strict
    d.toEdgeClock.edge_limit (4*j)] with t ht
  obtain ⟨m,hm,hmem⟩ := ht
  refine ⟨m,Ico_subset_Icc_self hmem,?_⟩
  intro n hn
  obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hn
  exact (lt_add_one r).trans_le (hj (m/4) (by omega) i
    (mem_labels.mpr (mem_active_generation hi)))

theorem tail (r : ℝ) : ∀ᶠ t in 𝓝[<] Z.T,
    Summable (fun n => if r < freq n then Z.x t n ^ 2 + Z.v t n ^ 2 else 0) ∧
    E/2 ≤ ∑' n, if r < freq n then Z.x t n ^ 2 + Z.v t n ^ 2 else 0 := by
  filter_upwards [d.late_edge r] with t ht
  obtain ⟨m,hmem,hhigh⟩ := ht
  have hi := d.toEdgeClock.within hmem
  have hp (n : ℕ) : 0 ≤ if r < freq n then Z.x t n ^ 2 + Z.v t n ^ 2 else 0 := by
    split <;> positivity
  have hs := Summable.of_nonneg_of_le hp
    (fun n => by split <;> first | exact le_rfl | positivity)
    ((Z.modes.rapidX.square.summable hi).add (Z.modes.rapidV.square.summable hi))
  refine ⟨hs,(d.mapped_mass hmem).trans ?_⟩
  refine (Finset.sum_le_sum ?_).trans (hs.sum_le_tsum _ (fun n _ => hp n))
  intro n hn
  rw [ite_eq_left (hhigh n hn)]

theorem physical_escape :
    Escape.Escapes (𝓝[<] Z.time) (fun t n => freq n * coeff (Z.field t) n)
      (fun t n => coeff (velocity Z.field t) n) ((E/2)/β) := by
  intro r
  have hb := Real.sqrt_pos_of_pos Q.hβ.1
  have htime := Rescale.time_tendsto Q.hβ.1 Z.T
  filter_upwards [htime.eventually (d.late_edge r),Ico_mem_nhdsLT Z.time_pos] with t ht hi
  obtain ⟨m,hmem,hhigh⟩ := ht
  have hscaled : t ∈ closedEdge S H p (fun s => √β * τ s) m :=
    ⟨(le_div_iff₀' hb).mp hmem.1,(div_le_iff₀' hb).mp hmem.2⟩
  refine ⟨(activeAt m).map e,fun n hn => (hhigh n hn).le,?_⟩
  rw [Finset.sum_map]
  refine (d.physical_mass hscaled).trans (Finset.sum_le_sum ?_)
  intro i _
  rw [(Z.coefficients hi (e i)).1,(Z.coefficients hi (e i)).2]

theorem no_strong_limit {κ : Type*} {f : κ → ℝ} {l : Filter κ} [l.NeBot]
    (hf : Tendsto f l (𝓝[<] Z.time)) (y : EnergySeq × EnergySeq) :
    ¬ Tendsto (fun i => Z.path (f i)) l (𝓝 y) :=
  Escape.no_strong_energyPath Z.time_pos (div_pos (half_pos Q.energy_pos) Q.hβ.1)
    d.physical_escape Z.domains hf y

end Kirchhoff.Unified.Join.EdgeFloor
