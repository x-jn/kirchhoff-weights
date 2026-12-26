module

public import Unified.ForecastMotion

@[expose] public section

/-!
# One auxiliary step, with hypotheses only at the source

The old coordinates at intermediate times, including the endpoint,
come from the same damped equation used for the physical transfer.
-/

noncomputable section
namespace Kirchhoff.Unified.Forecast

open Set MeasureTheory Damping.Arcs

variable {ι : Type*} {b : Scale ι} {P : Parameter → Orbit ι} {K : Set Parameter}
    {ε : ι → ℝ} {M r L : ℝ} {s : State ι} {p : Orbit ι}

theorem old_mass (h : Data b M r ε) (hp : p.Regular M)
    (hs : ∀ i ∈ b.old, ‖s.z i‖ ≤ ε i ^ 2)
    {t : ℝ} (ht : t ∈ Icc 0 p.duration) :
    mass b.old (passiveV b p s) t ≤ factor M M ^ 2 := by
  refine component_le Prod.snd snd_le (x := fun i => trace b p s i t) ?_ h.mass
  exact fun i hi => (trace_bound h hp s hi ht).trans
    (mul_le_mul_of_nonneg_left (hs i hi) (factor_nonneg hp.control.pos.le _))

theorem charge_bounds (h : Data b M r ε) (hp : p.Regular M)
    (ha : ∀ i ∈ p.active, 0 ≤ b.d i ∧ b.d i ≤ r)
    (hs : ∀ i ∈ b.old, ‖s.z i‖ ≤ ε i ^ 2) :
    IntervalIntegrable (rate p.active b.d p.v) volume 0 p.duration ∧
    IntervalIntegrable (rate b.old b.d (passiveV b p s)) volume 0 p.duration ∧
    IntervalIntegrable (fun t => rate p.active b.d p.v t + rate b.old b.d (passiveV b p s) t)
      volume 0 p.duration ∧
    charge b p s = activeLoss b p + loss b.old b.d (passiveV b p s) 0 p.duration ∧
    0 ≤ charge b p s ∧ charge b p s ≤ lossCap M * r := by
  refine integrated hp h.radius ha (fun _ hi => h.old_damp hi) ?_ ?_
  · exact fun i _ t ht => (trace_solves hp.cont b s i t ht).2.continuousWithinAt
  · exact fun _ ht => old_mass h hp hs ht

theorem step_bounds (h : Data b M r ε) (hp : Guide b P K M r L)
    (hq : view b s ∈ K) (hs : ∀ i ∈ b.old, ‖s.z i‖ ≤ ε i ^ 2) :
    0 ≤ charge b (P (view b s)) s ∧ charge b (P (view b s)) s ≤ lossCap M * r ∧
    ‖view b (step b P s) - view b s‖ ≤ drift b.β M * r := by
  have ha := hp.regular _ hq
  obtain ⟨_, _, _, _, hn, he⟩ := charge_bounds h ha (hp.damp _ hq) hs
  have hM := ha.control.pos.le
  have hf := factor_nonneg hM M
  have hc := changeCap_nonneg hM
  have hT := right_mem_Icc.mpr ha.control.time
  refine ⟨hn,he, parameter_step (t := step b P s) (A := lossCap M) b.β hf hc hs ?_ ?_ h.mass h.motion ?_⟩
  · intro i hi
    rw [step_old hi]
    change ‖trace b (P (view b s)) s i (P (view b s)).duration‖ ≤ _
    exact (trace_bound h ha s hi hT).trans (mul_le_mul_of_nonneg_left (hs i hi) hf)
  · intro i hi
    rw [step_old hi]
    change ‖trace b (P (view b s)) s i (P (view b s)).duration - s.z i‖ ≤ _
    exact (trace_change h ha s hi).trans
      (mul_le_mul_of_nonneg_left (hs i hi) (mul_nonneg hc (h.slow i hi).1.le))
  · change |s.energy - charge b (P (view b s)) s - s.energy| ≤ _
    rw [sub_right_comm, sub_self, zero_sub, abs_neg, abs_of_nonneg hn]
    exact he

/-- At the flight use Q, even if the next generation changes. -/
theorem next_bounds (h : Data b M r ε) (hp : Guide b P K M r L)
    {Q : Parameter → Orbit ι} (hq : Guide b Q K M r L)
    {n u : ℕ} (hv : params b P Q s n u ∈ K)
    (hs : ∀ i ∈ b.old, ‖(trajectory b P Q s n u).z i‖ ≤ ε i ^ 2) :
    0 ≤ forecastLoss b P Q s n u ∧ forecastLoss b P Q s n u ≤ lossCap M * r ∧
    ‖params b P Q s n (u+1) - params b P Q s n u‖ ≤ drift b.β M * r := by
  have hg : Guide b (mark P Q n u) K M r L := by
    unfold mark
    split
    · exact hp
    · exact hq
  change _ ∧ _ ∧
    ‖view b (trajectory b P Q s n (u+1)) - view b (trajectory b P Q s n u)‖ ≤ _
  rw [trajectory_step]
  exact step_bounds h hg hv hs

end Kirchhoff.Unified.Forecast
