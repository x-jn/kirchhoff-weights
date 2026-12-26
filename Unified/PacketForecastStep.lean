module

public import Unified.PacketForecastMass
public import Unified.PacketForecastTrace
public import Unified.PacketForecastCharge

@[expose] public section

/-!
# Estimates at the source of a packet step

The two assumptions on the state are tested before the update.
The bounds reach the new node, and so include a possible first
violation of either assumption.
-/

noncomputable section
namespace Kirchhoff.Unified.Forecast.Packet

open Weights.Cluster (Param Band Pair Packets)
open Finset MeasureTheory

variable {ι : Type*} {σ : ι → Param} {r : ι → ℝ}
    {b : Scale σ r} {s t : State σ r} {i : ι} {p : Orbit ι}
    {P Q : Parameter → Orbit ι} {K : Set Parameter}
    {ε F : ι → ℝ} {A B C δ M L : ℝ}


open Damping.Arcs

theorem step_bounds (h : Data b M δ ε F) (hp : Guide b P K M δ L)
    (hq : view b s ∈ K)
    (hs : ∀ i ∈ b.old, ∀ q, ‖s.z i q‖ ≤ ε i ^ 2) :
    |charge b (P (view b s)) s| ≤ lossCap M * δ ∧
    ‖view b (step b P s) - view b s‖ ≤ drift b.β M * δ := by
  have ha := hp.regular _ hq
  have hm := ha.control.pos.le
  have hf := factor_nonneg hm M
  have hc := changeCap_nonneg hm
  have ht := Set.right_mem_Icc.mpr ha.control.time
  have hv (u : ℝ) (hu : u ∈ Set.Icc 0 (P (view b s)).duration) (i) (hi : i ∈ b.old)
      (q : Band (σ i) (r i)) :
      ‖trace b (P (view b s)) s i u q‖ ≤ factor M M * ε i ^ 2 :=
    (trace_bound h ha s hi q hu).trans (mul_le_mul_of_nonneg_left (hs i hi q) hf)
  have he := charge_bound h ha (hp.damp _ hq)
    (s := s) (fun u hu i hi q => (snd_le _).trans (hv u hu i hi q))
  refine ⟨he,parameter_step (t := step b P s) (A := lossCap M) hf hc hs ?_ ?_ h.mass h.motion ?_⟩
  · intro i hi q
    rw [step_old hi]
    exact hv _ ht i hi q
  · intro i hi q
    rw [step_old hi]
    exact (trace_change h ha s hi q).trans
      (mul_le_mul_of_nonneg_left (hs i hi q)
        (mul_nonneg hc ((h.slow i hi q).1.le.trans (h.envelope i hi q))))
  · change |s.energy - charge b (P (view b s)) s - s.energy| ≤ _
    rw [sub_right_comm,sub_self,zero_sub,abs_neg]
    exact he

theorem mark_guide (hp : Guide b P K M δ L) (hq : Guide b Q K M δ L) (n u : ℕ) :
    Guide b (mark P Q n u) K M δ L := by
  unfold mark
  split
  · exact hp
  · exact hq

theorem next_bounds (h : Data b M δ ε F) (hp : Guide b P K M δ L)
    (hq : Guide b Q K M δ L) {n u : ℕ} (hv : params b P Q s n u ∈ K)
    (hs : ∀ i ∈ b.old, ∀ q, ‖(trajectory b P Q s n u).z i q‖ ≤ ε i ^ 2) :
    |forecastLoss b P Q s n u| ≤ lossCap M * δ ∧
    ‖params b P Q s n (u+1) - params b P Q s n u‖ ≤ drift b.β M * δ := by
  change _ ∧
    ‖view b (trajectory b P Q s n (u+1)) - view b (trajectory b P Q s n u)‖ ≤ _
  rw [trajectory_step]
  exact step_bounds h (mark_guide hp hq n u) hv hs

end Kirchhoff.Unified.Forecast.Packet
