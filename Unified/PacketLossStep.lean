module

public import Unified.PacketLossSamples
public import Unified.PacketForecastIntegrated

@[expose] public section

/-!
# One appended loss against the full packet forecast

The term for active oscillation is included in the same high-frequency
sum as the newly inserted modes. Every label in that sum is active
or absent from the periodic forecast.
-/

noncomputable section
namespace Kirchhoff.Unified.Stage.PacketLoss

open Cascade (Label)
open Weights.Cluster (Band Param phase second central centre rigidity OnArc dissipative)
open Forecast (Orbit)
open Forecast.Packet (Scale State trace)
open Damping.Arcs (Control Damped amp)
open Damping.Waits (cutoff freq)
open Finset

variable {σ : Label → Param} {r : Label → ℝ} {b : Scale σ r}
    {p : Orbit Label} {s : State σ r} {A I : Finset Label}
    {H B D a R α e q ε K : ℝ} {S : ℕ → ℝ} {j : ℕ} {i : I}
    {z : ℝ → Field σ r I} {κ : Loss.Compact}

variable {J : Finset Label} {F : Finset ℕ}

structure Samples (b : Scale σ r) (p : Orbit Label) (s : State σ r)
    (z : ℝ → Field σ r I) (A : Finset Label)
    (a R α H B D q e : ℝ) (S : ℕ → ℝ) (j : ℕ) : Prop where
  window : Window b z D H
  period : p.Regular H
  alignment : Alignment b p z A D e
  covered : p.active ⊆ A
  apart : Disjoint A b.old
  centered : ∀ i : I, i.val ∈ A →
    Centered b z B q (ratio a R j i.val) (cutoff α S i.val.1) i
  retained : ∀ i : I, i.val ∈ b.old →
    Retained b s z B q (cutoff α S i.val.1) e i
  recent : ∀ i : I, i.val ∉ A → i.val ∉ b.old →
    Recent b z B (ratio a R j i.val) (cutoff α S i.val.1) i

theorem model_continuous (hp : p.Regular H)
    (hc : p.active ⊆ A) (hd : Disjoint A b.old) (s : State σ r) :
    ContinuousOn (∑ i ∈ A ∪ b.old, model b p s i) (Set.Icc 0 p.duration) := by
  rw [model_sum b p s hd hc]
  have h₀ : ContinuousOn (Damping.Arcs.rate p.active b.d p.v) (Set.Icc 0 p.duration) :=
    continuousOn_const.mul (continuousOn_finsetSum _ fun i hi =>
      continuousOn_const.mul ((hp.velocity i hi).pow 2))
  exact h₀.add (Forecast.Packet.continuous_rate b p s).continuousOn

theorem Samples.compare (h : Samples b p s z A a R α H B D q e S j)
    (hk : Bounds κ H B) (hH : H ≤ κ.U^2)
    (ha : 0 < a) (hR : 0 < R) (hq : 0 ≤ q)
    (hs : A ∪ b.old ⊆ I) (hA : A.card ≤ 4)
    (hε : ∀ I : Finset ℕ, ∑ l ∈ I, cutoff α S l ≤ 1)
    (hF : ∀ i ∈ I, i ∉ b.old → i.1 ∈ F) :
    |Weights.Cluster.loss (law b I) (scaled b I) z 0 D -
      Forecast.Packet.charge b p s| ≤
      κ.multiplier * q * e + passiveTail a R α κ.recent S j F := by
  let J := I \ (A ∪ b.old)
  have hj : A ∪ b.old ∪ J = I := union_sdiff_of_subset hs
  have hd : Disjoint (A ∪ b.old) J := disjoint_left.mpr fun _ h₁ h₂ => (mem_sdiff.mp h₂).2 h₁
  have hf (i) (hi : i ∈ A ∪ J) : i.1 ∈ F := by
    rcases mem_union.mp hi with h₁|h₁
    · exact hF i (hs (mem_union_left _ h₁)) (disjoint_left.mp h.apart h₁)
    obtain ⟨h₂,h₃⟩ := mem_sdiff.mp h₁
    exact hF i h₂ fun hh => h₃ (mem_union_right _ hh)
  have ht : D ∈ Set.Icc 0 κ.T :=
    ⟨h.window.control.time,h.window.stop.trans hk.domain⟩
  have ht' : p.duration ∈ Set.Icc 0 κ.T :=
    ⟨h.period.control.time,h.period.time.2.trans hk.domain⟩
  have hc : ContinuousOn (∑ i ∈ A ∪ b.old ∪ J, sample b z i) (Set.Icc 0 D) := by
    rw [hj,sample_sum]
    exact h.window.arc.continuous_dissipation
  have hr (i : Label) : 0 ≤ ratio a R j i :=
    mul_nonneg (inv_nonneg.mpr (Damping.Waits.freq_pos hR ha j).le)
      (Damping.Waits.freq_pos hR ha i.1).le
  have hdiff := compare_sums (f := sample b z) (g := model b p s) (j := j)
    ha hR hq h.apart hd hA (hε _) hf ht ht' h.alignment.length hc
    (model_continuous h.period h.covered h.apart s)
  suffices ht : |(∫ t in (0:ℝ)..D, (∑ i ∈ A ∪ b.old ∪ J, sample b z i) t) -
      ∫ t in (0:ℝ)..p.duration, (∑ i ∈ A ∪ b.old, model b p s i) t| ≤
      κ.multiplier * q * e + passiveTail a R α κ.recent S j F by
    rw [hj,sample_sum,model_sum b p s h.apart h.covered] at ht
    exact ht
  apply hdiff
  · intro i hi
    rw [extra_eq]
    exact (h.centered ⟨i,hs (mem_union_left _ hi)⟩ hi).bill hk h.window
      (hr i) hq h.alignment h.period hH h.apart hi
  · intro i hi
    exact (h.retained ⟨i,hs (mem_union_right _ hi)⟩ hi).bill hk h.window
      hq (cutoff_pos ..).le (by simpa using hε {i.1}) h.alignment h.period hi
  intro i hi
  obtain ⟨h₁,h₂⟩ := mem_sdiff.mp hi
  rw [extra_eq]
  exact (h.recent ⟨i,h₁⟩ (fun hi' => h₂ (mem_union_left _ hi'))
    (fun hi' => h₂ (mem_union_right _ hi'))).bill hk h.window (hr i) p.duration

end Kirchhoff.Unified.Stage.PacketLoss
