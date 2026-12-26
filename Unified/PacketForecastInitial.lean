module

public import Unified.PacketForecastMass
public import Unified.PacketForecastSize
public import Unified.ForecastBudget
public import Weights.ClusterForecastInitial

@[expose] public section

/-!
# Room in the parameter ball at the common middle

The initial error uses the energy deficit and the integrated
squares of the retained packets. The omitted active corrections
belong to the separate estimate of the incoming-outgoing jump.
-/

noncomputable section
namespace Kirchhoff.Unified.Forecast.Packet

open Weights.Cluster (Param Band Pair Packets)
open Finset MeasureTheory

variable {ι : Type*} {σ : ι → Param} {r : ι → ℝ}
    {b : Scale σ r} {s t : State σ r} {i : ι} {p : Orbit ι}
    {P Q : Parameter → Orbit ι} {K : Set Parameter}
    {ε F : ι → ℝ} {A B C δ M L : ℝ}


open Weights.Cluster (central oscillation)
open Weights.Old (length)
open Filter Stage Cascade
open Damping.Waits (cutoff)

theorem parameter_initial (E : ℝ)
    (hs : ∀ i ∈ b.old, ∀ q, ‖s.z i q‖ ≤ ε i ^ 2)
    (hε : ∑ i ∈ b.old, ε i ^ 4 ≤ 1) :
    ‖view b s - (b.β,E)‖ ≤ |s.energy-E| + (3 + |b.β|) * ∑ i ∈ b.old, ε i ^ 4 := by
  have hm (f : Pair → ℝ) (hf : ∀ z, |f z| ≤ ‖z‖) :
      |component b f s.z| ≤ ∑ i ∈ b.old, ε i ^ 4 := by
    rw [abs_of_nonneg (component_nonneg ..)]
    refine sum_le_sum ?_
    intro i hi
    have hh (q) : ‖f (s.z i q) ^ 2‖ ≤ ε i ^ 4 := by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      have h := pow_le_pow_left₀ (abs_nonneg _) ((hf _).trans (hs i hi q)) 2
      rw [sq_abs,← pow_mul] at h
      exact h
    refine le_trans (le_abs_self _) ?_
    rw [← Real.norm_eq_abs]
    simpa using norm_integral_le_of_norm_le_const
      (μ := b.ν i) (f := fun q => f (s.z i q)^2) (Filter.Eventually.of_forall hh)
  have h := values_change (β := b.β) (E := s.energy) (E' := E) (V := component b Prod.snd s.z)
    (W := 0) ((hm _ fst_le).trans hε) (show |(0 : ℝ)| ≤ 1 by norm_num)
  rw [show values b.β E 0 0 = (b.β,E) by simp [values, Damping.Arcs.potential],
    sub_zero, sub_zero] at h
  exact h.trans ((add_le_add (add_le_add le_rfl (hm _ snd_le))
    (mul_le_mul_of_nonneg_left (hm _ fst_le) (by positivity))).trans_eq (by ring))

theorem initial_room {E Z V η : ℝ}
    (he : |s.energy-E| ≤ η/3)
    (hm : ∑ i ∈ b.old, ε i ^ 4 ≤ 1)
    (hμ : (3 + |b.β|) * ∑ i ∈ b.old, ε i ^ 4 ≤ η/3)
    (hv : V ≤ η/3)
    (hε : ∀ i ∈ b.old, 0 < ε i ∧ ε i ≤ 1)
    (hz : ∀ i ∈ b.old, (2 * (Z+1)) * √(ε i) ≤ 1)
    (hc : ∀ i ∈ b.old, length (central s.z i) ≤ 2 * Z * √(ε i) * ε i ^ 3)
    (hh : ∀ i ∈ b.old, ‖oscillation s.z i‖ ≤ ε i ^ 4) :
    ‖view b s - (b.β,E)‖ + V ≤ η := by
  have hs (i) (hi : i ∈ b.old) (q : Band (σ i) (r i)) : ‖s.z i q‖ ≤ ε i ^ 2 := by
    obtain ⟨h₀,h₁⟩ := hε i hi
    refine (norm_le_length _).trans
      ((old_size h₀ h₁ (hc i hi) (hh i hi) q).trans
        ((mul_le_of_le_one_left (pow_nonneg h₀.le 3) (hz i hi)).trans ?_))
    rw [pow_succ]
    exact mul_le_of_le_one_right (sq_nonneg _) h₁
  exact (add_le_add ((parameter_initial E hs hm).trans (add_le_add he hμ)) hv).trans_eq
    (by ring)

theorem initial_bounds {E Z : ℝ} {I : Finset ι} (hI : b.old ⊆ I)
    {x : Slice σ r I}
    (hc : ∀ i, ∀ hi : i ∈ b.old,
      length (central x ⟨i,hI hi⟩) ≤ 2*Z*√(ε i)*ε i ^ 3)
    (hh : ∀ i, ∀ hi : i ∈ b.old, ‖oscillation x ⟨i,hI hi⟩‖ ≤ ε i ^ 4) :
    let s := initial b I x E
    (∀ i ∈ b.old, length (central s.z i) ≤ 2*Z*√(ε i)*ε i ^ 3) ∧
    (∀ i ∈ b.old, ‖oscillation s.z i‖ ≤ ε i ^ 4) := by
  intro s
  constructor
  · intro i hi
    have ha := initial_point hI hi x E
    rw [retainedPoint,ite_eq_left hi] at ha
    exact (congrArg length ha).le.trans (hc i hi)
  · intro i hi
    have ha := initial_error hI hi x E
    rw [retainedError,ite_eq_left hi] at ha
    exact (congrArg norm ha).le.trans (hh i hi)

end Kirchhoff.Unified.Forecast.Packet
