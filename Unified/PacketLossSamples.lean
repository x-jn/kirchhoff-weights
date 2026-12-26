module

public import Unified.PacketLossInputs
public import Unified.PacketLossOscillation
public import Unified.PacketLossProjection

@[expose] public section

/-!
# Packet rates from the two trajectories

For retained modes both pointwise equations are used up to the
smaller stopping time. In particular the undamped periodic velocity
is never extrapolated beyond the end of the model period.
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

theorem sample_apply (b : Scale σ r) (z : ℝ → Field σ r I) (i : I) :
    sample b z i.val = fun t => rate (b.ν i.val) (phase σ r b.ρ i.val) (second (z t i)) := by
  funext t
  exact dite_eq_left i.property

theorem Window.drag (h : Window b z D H) (i : I) :
    ∀ᵐ x ∂b.ν i.val, 0 ≤ Forecast.Packet.drag b x.val :=
  (h.sign i).mono fun _ hx => div_nonneg hx zero_le_two

theorem Window.damped (h : Window b z D H) (i : I) (x : Band (σ i.val) (r i.val)) :
    Damped D (Forecast.Packet.freq b x.val) (Forecast.Packet.drag b x.val)
      (rigidity (law b I) b.β z) (fun t => (z t i x).1) (fun t => (z t i x).2) :=
  h.arc.damped i x

theorem Window.rate (b : Scale σ r) (i : I) (t : ℝ) {y : ℝ}
    (ha : ∀ᵐ x ∂b.ν i.val, |density (Forecast.Packet.drag b x.val) (z t i x).2| ≤ y) :
    |sample b z i.val t| ≤ y := by
  rw [sample_apply b z i]
  exact rate_bound_pair (b.ν i.val) (phase σ r b.ρ i.val) (z t i) ha

theorem Window.rate_center (b : Scale σ r) (i : I) (t : ℝ) {u y : ℝ}
    (ha : ∀ᵐ x ∂b.ν i.val, |density (Forecast.Packet.drag b x.val) (z t i x).2 - u| ≤ y) :
    |sample b z i.val t - u| ≤ y := by
  rw [sample_apply b z i]
  exact rate_center_pair (b.ν i.val) (phase σ r b.ρ i.val) (z t i) ha

section

open Set
variable {ρ η d k t Z : ℝ} {c : ℝ → ℝ}

theorem amp_of_norm {x : ℝ × ℝ} {M : ℝ} (h : ‖x‖ ≤ M) :
    amp x.1 x.2 ≤ M := by rw [amp,Prod.mk.eta]; exact h

theorem amp_of_gap {x y : ℝ × ℝ} {M : ℝ} (h : ‖x-y‖ ≤ M) :
    amp (x.1-y.1) (x.2-y.2) ≤ M := amp_of_norm h

theorem recent_pair (X : ℝ → ℝ × ℝ) (hb : Bounds κ H B)
    (hc : Control H D c) (hD : D ≤ H)
    (h : Damped D ρ d c (fun t => (X t).1) (fun t => (X t).2)) (hd : 0 ≤ d)
    (hz : 0 ≤ Z) (hd' : |d| ≤ B*Z)
    (h₀ : ‖X 0‖ ≤ B * ε) (ht : t ∈ Icc 0 D) :
    |density d (X t).2| ≤ 2 * κ.U^2 * (Z * ε^2) := by
  exact recent_density (x := fun u => (X u).1) (v := fun u => (X u).2) (ε := ε)
    (z := Z) (t := t) hb hc hD h hd hz hd' (amp_of_norm h₀) ht

theorem active_pair (X Y : ℝ → ℝ × ℝ) (hb : Bounds κ H B)
    (hc : Control H D c) (hD : D ≤ H)
    (h : Damped D ρ d c (fun t => (X t).1) (fun t => (X t).2)) (g : Damped D η k c (fun t => (Y t).1) (fun t => (Y t).2))
    (hd : 0 ≤ d) (hk : 0 ≤ k)
    (hz : 0 ≤ Z) (hd' : |d| ≤ B*Z)
    (h₁ : ‖X 0‖ ≤ B) (h₂ : ‖Y 0‖ ≤ B)
    (hρ : |ρ-η| ≤ ε^2) (hδ : |d-k| ≤ ε^2) (hδ' : |d-k| ≤ Z * ε^2)
    (h₀ : ‖X 0 - Y 0‖ ≤ ε^2) (ht : t ∈ Icc 0 D) :
    |density d (X t).2 - density k (Y t).2| ≤ 2 * κ.U^2 * (Z * ε^2) := by
  exact active_density (x := fun u => (X u).1) (v := fun u => (X u).2)
    (y := fun u => (Y u).1) (w := fun u => (Y u).2) (ε := ε)
    (z := Z) (t := t) hb hc hD h g hd hk hz hd'
    (amp_of_norm h₁) (amp_of_norm h₂) hρ hδ hδ' (amp_of_gap h₀) ht

end

theorem Recent.point (h : Recent b z B K ε i)
    (hκ : Bounds κ H B) (hw : Window b z D H) (hk : 0 ≤ K)
    {t : ℝ} (ht : t ∈ Set.Icc 0 D) (x : Band (σ i.val) (r i.val))
    (hd : 0 ≤ Forecast.Packet.drag b x.val) (hd' : |Forecast.Packet.drag b x.val| ≤ B*K) :
    |density (Forecast.Packet.drag b x.val) (z t i x).2| ≤ 2*κ.U^2 * (K * ε^2) :=
  recent_pair (fun u => z u i x) hκ hw.control hw.stop (hw.damped i x)
    hd hk hd' (h.amplitude x) ht

private theorem combine_ae {Ω : Type*} {f : Filter Ω} {P Q U : Ω → Prop}
    (hp : ∀ᶠ x in f, P x) (hq : ∀ᶠ x in f, Q x)
    (h : ∀ x, P x → Q x → U x) : ∀ᶠ x in f, U x :=
  (hp.and hq).mono fun x hx => h x hx.1 hx.2

theorem Recent.bill (h : Recent b z B K ε i)
    (hκ : Bounds κ H B) (hw : Window b z D H) (hk : 0 ≤ K) (E : ℝ) :
    RateBounds κ q e D E 0 (2*κ.U^2 * (K * ε^2)) (sample b z i.val) 0 := by
  apply recent
  intro t ht
  refine Window.rate b i t ?_
  exact combine_ae (hw.drag i) h.drag (h.point hκ hw hk ht)

theorem Centered.point (h : Centered b z B q K ε i)
    (hκ : Bounds κ H B) (hw : Window b z D H) (hk : 0 ≤ K)
    {t : ℝ} (ht : t ∈ Set.Icc 0 D) (x : Band (σ i.val) (r i.val))
    (hd : 0 ≤ Forecast.Packet.drag b x.val) (hd' : |Forecast.Packet.drag b x.val| ≤ B*K) :
    |density (Forecast.Packet.drag b x.val) (z t i x).2 -
      density (b.d i.val) (central (z t) i).2| ≤ 2*κ.U^2 * (K * ε^2) := by
  let m := centre σ r i.val
  exact active_pair (fun u => z u i x) (fun u => z u i m) hκ hw.control hw.stop (hw.damped i x)
    (hw.damped i m) hd h.drag.1 hk hd'
    (h.amplitude x) (h.amplitude m) (h.rate x) (h.tilt x) (h.narrow x)
    (h.oscillation x) ht

theorem Centered.change (h : Centered b z B q K ε i)
    (hκ : Bounds κ H B) (hw : Window b z D H) (hk : 0 ≤ K)
    (t : ℝ) (ht : t ∈ Set.Icc 0 D) :
    |sample b z i.val t - density (b.d i.val) (central (z t) i).2| ≤
      2*κ.U^2 * (K * ε^2) := by
  refine Window.rate_center b i t ?_
  exact combine_ae (hw.drag i) h.off (h.point hκ hw hk ht)

theorem Centered.bill (h : Centered b z B q K ε i)
    (hκ : Bounds κ H B) (hw : Window b z D H) (hk : 0 ≤ K)
    (hq : 0 ≤ q) (hal : Alignment b p z A D e)
    (hp : p.Regular H) (hH : H ≤ κ.U^2)
    (hA : Disjoint A b.old) (hi : i.val ∈ A) :
    RateBounds κ q e D p.duration 1 (2*κ.U^2 * (K * ε^2))
      (sample b z i.val) (model b p s i.val) := by
  rw [model_active b p s hA hi]
  have hd := (abs_of_nonneg h.drag.1).trans_le
    (h.drag.2.trans (mul_le_mul_of_nonneg_left hκ.base hq))
  refine active (v := fun t => (central (z t) i).2)
    hq ((abs_nonneg _).trans hal.length) hd ?_
    (fun t ht => padded_le p hp κ.hU hH ht _) (fun t ht hh => hal.velocity t ht hh i hi)
    (h.change hκ hw hk)
  intro t ht
  let m := centre σ r i.val
  exact (speed_center hw.control hw.stop (hw.damped i m) h.drag.1
    (h.amplitude m) ht).trans hκ.speed_le

theorem Retained.bill (h : Retained b s z B q ε e i)
    (hκ : Bounds κ H B) (hw : Window b z D H)
    (hq : 0 ≤ q) (hε : 0 ≤ ε) (h₁ : ε ≤ 1) (hal : Alignment b p z A D e)
    (hp : p.Regular H) (hi : i.val ∈ b.old) :
    RateBounds κ q e D p.duration ε 0 (sample b z i.val) (model b p s i.val) := by
  rw [sample_apply b z i,model_retained b p s hi]
  refine retained_pair (b.ν i.val) (phase σ r b.ρ i.val)
    (fun t => z t i) (trace b p s i.val) hq hε h₁ ?_ ?_ ?_ ?_
  · exact h.drag.mono fun _ hd => hd.trans (mul_le_mul_of_nonneg_left hκ.base hq)
  · intro t ht
    refine (hw.drag i).mono fun x hd => ?_
    exact (speed_le hw.control hw.stop (hw.damped i x) hd
      (h.actual x) ht).trans (mul_le_mul_of_nonneg_right hκ.speed_le hε)
  · intro t ht
    refine (hw.drag i).mono fun x hd => ?_
    have htr := Forecast.Packet.trace_damped hp.cont b s (h.positive x)
    have hz : amp (trace b p s i.val 0 x).1 (Forecast.Packet.passiveV b p s i.val 0 x) ≤
        B * ε := by
      rw [Forecast.Packet.passiveV,Forecast.Packet.trace_zero]
      exact (h.forecast x).trans (le_mul_of_one_le_left hε hκ.one)
    exact (speed_le hp.control hp.time.2 htr hd
      hz ht).trans (mul_le_mul_of_nonneg_right hκ.speed_le hε)
  intro t ht ht'
  refine (hw.drag i).mono fun x hd => ?_
  have htr := Forecast.Packet.trace_damped hp.cont b s (h.positive x)
  refine retained_le hκ hw.control hp.control hw.stop (hw.damped i x) htr
    hd ?_ (h.rate x) ?_ hal.field ht ht'
  · rw [Forecast.Packet.passiveV,Forecast.Packet.trace_zero]
    exact h.gap x
  rw [Forecast.Packet.passiveV,Forecast.Packet.trace_zero]
  exact (h.forecast x).trans h₁

end Kirchhoff.Unified.Stage.PacketLoss
