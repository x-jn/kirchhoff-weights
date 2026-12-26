module

public import Weights.ClusterForecastOrigins
public import Weights.ClusterForecastBox
public import Weights.ClusterForecastThreshold

@[expose] public section

/-!
# The uniform threshold closes every history on a new edge

The common comparison interval suffices. Each of the duration and
coefficient estimates is charged once to the comparison envelope.
-/

noncomputable section
namespace Kirchhoff.Unified.Forecast.Packet

open Set Cascade Stage Weights.Cluster
open Damping.Waits (middle incoming)
open scoped Classical

variable {a R α β H T F C J A G μ : ℝ} {U S V : ℕ → ℝ} {K W M : ℕ} {p : ℕ → ℕ}
    {D : Label → Param} {I : Finset Label}

local notation "r₀" => (fun j : Label => Damping.Waits.freq R a (Prod.fst j))
local notation "B₀" => historySize H T F J A G
local notation "C₀" => historyBound B₀ C J μ
local notation "ρ₀" => timeUnit a R S V p
local notation "W₀" => weight a R α U S V p K M
local notation "a₀" => middle S V p M
local notation "N" => middle S V p (M+1)
local notation "L" => p M + 1 + incoming S V (M+1)

variable {b : Scale D (fun j : Label => Damping.Waits.freq R a j.1)} {s : State D (fun j : Label => Damping.Waits.freq R a j.1)} {P Q : Parameter → Orbit Label}
    {T₁ : ℕ → ℝ} {d : ℕ → ℝ → ℝ} {z : Label → Pair} {h : ℕ → Slice D (fun j : Label => Damping.Waits.freq R a j.1) I}

local notation "o" j => leg b P Q s (p M) (j - a₀)
local notation "e" j => Stage.envelope A G μ (a₀+p M) W₀ j

set_option warningAsError true in
set_option maxRecDepth 4096 in
set_option maxHeartbeats 350000 in
theorem history_estimate (ht : Threshold a R α β H C₀ U S V K W)
    (hp : Allowed S V W p) (hμ : 0 < μ)
    (ho : b.old = oldLabels K M) (hρ : b.ρ = (Damping.Waits.freq R a (M/4))⁻¹)
    (hs : Origins b s I B₀ C J ρ₀ W₀ a₀ z T₁ d)
    (hg : ∀ u < L, (leg b P Q s (p M) u).Regular F)
    (hu : Physical B₀ N T₁ d)
    (hh : ∀ i ≤ N, ∀ j : I, h i j =
      deviations (hu.regular ρ₀) (D j.val) (r₀ j.val) (z j.val) i)
    (hD : ∀ j ∈ I, ‖D j‖ + 2 ≤ C * r₀ j)
    (hz : ∀ j ∈ I, ‖z j‖ ≤ C)
    (hnew : ∀ j ∈ Set.Ico a₀ N,
      newMass b I (trajectory b P Q s (p M) (j-a₀)) (h j) ≤ W₀ j →
      |T₁ j - (o j).duration| ≤ (e j) ∧
        ∀ t ∈ Icc 0 (T₁ j), t ∈ Icc 0 (o j).duration → |d j t - (o j).coeff t| ≤ e j)
    {i : ℕ} (hi : i ∈ Icc a₀ N) :
    newMass b I (trajectory b P Q s (p M) (i-a₀)) (h i) ≤
      boxFactor a C₀ (Fintype.card Letter) R * W₀ i := by
  have hn : N = a₀ + L := Damping.Waits.middle_succ S V p M
  have hB : 1 ≤ B₀ := (le_max_left ..).trans (le_max_left ..)
  have hF : F ≤ B₀ := (le_max_right ..).trans ((le_max_left ..).trans (le_max_right ..))
  have hJ : J ≤ B₀ := (le_max_left ..).trans ((le_max_right ..).trans (le_max_right ..))
  have h₂ : max (2*A) (2*G) ≤ B₀ :=
    (le_max_right ..).trans ((le_max_right ..).trans (le_max_right ..))
  have hC : C ≤ C₀ := (le_max_right ..).trans (le_max_left ..)
  have hL : J ≤ C₀ := (le_max_left ..).trans (le_max_right ..)
  have h₁ : max (4*B₀^2*(1+B₀)) (2*(1-Real.exp (-μ))⁻¹) ≤ C₀ :=
    (le_max_right ..).trans (le_max_right ..)
  have hN : Physical B₀ (a₀+L) T₁ d := hn ▸ hu
  have hc : Budget a C₀ ρ₀ W₀ a₀ (a₀+L) := hn ▸ ht.clock p hp M
  obtain ⟨D₀,d₀,z₀,h₀,hz₀,hs₀,hc₀⟩ := hs
  have h₃ (v : ℕ) (hv : v < L) : ρ₀ (a₀+v) = b.ρ := by
    rw [hρ,timeUnit,Damping.Waits.nodeGen_of_edge S V p (Nat.le_add_right a₀ v)
      (by rw [hn]; exact Nat.add_lt_add_left hv a₀)]
  have hw (i : ℕ) : 0 ≤ W₀ i := (ht.ready.weight_pos ..).le
  have he : a₀ + (i-a₀) = i := Nat.add_sub_of_le hi.1
  have hv : i-a₀ ≤ L := Nat.sub_le_iff_le_add.mpr (hi.2.trans_eq (hn.trans (Nat.add_comm ..)))
  have hz' : ∀ v ≤ L, ∀ j : I, h (a₀+v) j =
      deviations (hN.regular ρ₀) (D j.val) (r₀ j.val) (z j.val) (a₀+v) :=
    fun v h' => hh _ ((Nat.add_le_add_left h' _).trans_eq hn.symm)
  suffices out : newMass b I (trajectory b P Q s (p M) (i-a₀)) (h (a₀+(i-a₀))) ≤
      boxFactor a C₀ (Fintype.card Letter) R * W₀ (a₀+(i-a₀)) by
    rw [he] at out
    exact out
  refine newMass_bound (ι := Letter) (σ := D) (z := z) (w := z₀)
    (J := 2*A) (K := 2*G) (A := a₀) («L» := L) (I := I) (b := b) (h := h)
    (H := F) (P := P) (Q := Q) (n := p M) (s := s) hc hB ((le_max_left ..).trans h₁)
    hμ ((le_max_right ..).trans h₁) (historyBound_one ..) ht.size ht.small
    h₀ hF hg hN h₃ hz₀ hz' ?_ ?_ ?_ ?_ ((le_max_left ..).trans h₂)
    ((le_max_right ..).trans h₂) ?_ _ hv
  · intro j hj
    exact (hD _ hj).trans (mul_le_mul_of_nonneg_right hC
      (Damping.Waits.freq_pos ht.ready.rpos ht.ready.apos _).le)
  · intro j hj hj'
    obtain ⟨hb,hd⟩ := hs₀ j hj hj'
    exact ⟨hb.trans hC,hd.trans (mul_le_mul_of_nonneg_right hL (hw 0))⟩
  · intro j _ l hl hl'
    rw [ho] at hl'
    exact ⟨discarded_floor ht.ready ht.exponent hl' _ _,(hz _ hl).trans hC⟩
  · intro j hj t ht'
    exact (hc₀ j hj t ht').trans (mul_le_mul_of_nonneg_right hJ (hw j))
  intro v hv' h₄ t ht'
  have hm := hnew (a₀+v) ⟨Nat.le_add_right _ _,(Nat.add_lt_add_left hv' _).trans_eq hn.symm⟩
  rw [Nat.add_sub_cancel_left] at hm
  obtain ⟨h₅,h₆⟩ := hm h₄
  refine (add_le_add h₅ (h₆ t (Icc_subset_Icc_right (min_le_left ..) ht')
    (Icc_subset_Icc_right (min_le_right ..) ht'))).trans_eq ?_
  unfold Stage.envelope
  ring

end Kirchhoff.Unified.Forecast.Packet
