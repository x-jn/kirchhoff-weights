module

public import Weights.ClusterForecast
public import Unified.ForecastPerturb

@[expose] public section

/-!
# Physical equations of the forecast

The packet propagator on a period is exactly the original damped
transfer at each positive frequency, even if the damping is signed.
-/

noncomputable section

namespace Kirchhoff.Unified.Forecast.Packet

open MeasureTheory Set Weights.Cluster
open Damping.Arcs (Damped Oop)

variable {ι : Type*} {σ : ι → Param} {r : ι → ℝ} {b : Scale σ r}
  {p : Orbit ι} {i : ι} {s : State σ r} {t H : ℝ}

theorem freq_mul_ratio {q : Param} (hq : 0 < q.1) :
    freq b q * dampingRatio q = drag b q := by
  unfold freq drag
  linarith only [ratio_eq hq b.ρ]

@[simp] theorem trace_zero (b : Scale σ r) (p : Orbit ι) (s : State σ r) (i : ι) :
    trace b p s i 0 = s.z i := by
  apply ContinuousMap.ext
  intro q
  let h : Regular (packed (fun _ => 0) (fun _ => 1) (fun _ => fun _ => 0)) :=
    packed_regular _ (fun _ => zero_le_one) (fun _ => continuousOn_const)
  change node (kernel_regular b p 0) q.val (s.z i q) 1 = s.z i q
  rw [node_congr (kernel_regular b p 0) h (fun _ _ _ _ => by simp [packed]; rfl)]
  refine step_eq_endpoint (ω := q.val) (i := 0) (Y := fun _ => s.z i q) h zero_lt_one
    continuousOn_const ?_
  intro u _
  simp only [mul_zero,zero_mul,neg_zero,sub_zero]
  exact hasDerivWithinAt_const u (Ici u) (s.z i q)

theorem trace_op (hc : Continuous p.coeff) (b : Scale σ r) (s : State σ r)
    {q : Band (σ i) (r i)} (hq : 0 < q.val.1) (ht : 0 ≤ t) :
    trace b p s i t q = Oop (dampingRatio q.val) p.coeff (freq b q.val) t (s.z i q) := by
  rcases ht.eq_or_lt with h|ht
  · subst t
    rw [trace_zero,Oop.zero hc]
    rfl
  let Y := fun v => Oop (dampingRatio q.val) p.coeff (freq b q.val) v (s.z i q)
  have hy : ∀ v ∈ Icc 0 t, HasDerivWithinAt Y
      (q.val.1*b.ρ * (Y v).2, -(q.val.1*b.ρ) * profile p v * (Y v).1 -
        q.val.2 * b.ρ * (Y v).2) (Icc 0 t) v := by
    intro v hv
    have h := Oop.solves hc (freq_mul_ratio (b := b) hq).symm t (s.z i q) v hv
    rw [profile,ite_eq_left hc,← ratio_eq hq b.ρ]
    rw [Damping.Transfer.DampedAt,← freq_mul_ratio hq] at h
    exact h.1.prodMk h.2
  have h0 : Y 0 = s.z i q := by
    unfold Y
    rw [Oop.zero hc]
    rfl
  have he : Weights.Cluster.step (kernel_regular b p t) q.val 0 (Y 0) = Y t := by
    refine step_eq_endpoint (kernel_regular b p t) ht
      (fun u hu => (hy u hu).continuousWithinAt) ?_
    intro u hu
    apply (hy u (Ico_subset_Icc_self hu)).mono_of_mem_nhdsWithin
    exact Filter.mem_of_superset (Icc_mem_nhdsGE hu.2) (Icc_subset_Icc_left hu.1)
  rw [h0] at he
  exact he

theorem trace_damped (hc : Continuous p.coeff) (b : Scale σ r) (s : State σ r)
    {q : Band (σ i) (r i)} (hq : 0 < q.val.1) :
    Damped p.duration (freq b q.val) (drag b q.val) p.coeff
      (fun t => (trace b p s i t q).1) (fun t => passiveV b p s i t q) := by
  intro t ht
  have h := Oop.solves hc (freq_mul_ratio (b := b) hq).symm p.duration (s.z i q) t ht
  rw [Damping.Transfer.DampedAt,passiveV,trace_op hc b s hq ht.1]
  exact ⟨h.1.congr (fun _ hu => congrArg Prod.fst (trace_op hc b s hq hu.1))
    (congrArg Prod.fst (trace_op hc b s hq ht.1)),
    h.2.congr (fun _ hu => congrArg Prod.snd (trace_op hc b s hq hu.1))
    (congrArg Prod.snd (trace_op hc b s hq ht.1))⟩

theorem trajectory_old (hi : i ∈ b.old) (P Q : Parameter → Orbit ι)
    (s : State σ r) (n u : ℕ) {q : Band (σ i) (r i)} (hq : 0 < q.val.1)
    (hp : (leg b P Q s n u).Regular H) :
    (trajectory b P Q s n (u+1)).z i q = advance (freq b q.val) (dampingRatio q.val)
      (orbitAt (fun x => (P x).period) (fun x => (Q x).period) (params b P Q s n) n u)
      ((trajectory b P Q s n u).z i q) := by
  have ha : orbitAt (fun x => (P x).period) (fun x => (Q x).period) (params b P Q s n) n u =
      (leg b P Q s n u).period := by
    unfold orbitAt leg mark
    split <;> rfl
  rw [trajectory_retained hi,trace_op hp.cont _ _ hq hp.control.time,ha,advance_eq_original]

end Kirchhoff.Unified.Forecast.Packet
