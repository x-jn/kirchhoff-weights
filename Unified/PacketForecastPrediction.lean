module

public import Unified.PacketForecastBounds

@[expose] public section

/-!
# A common source path and all its integer truncations

Every successful prediction includes the target step at the
flight. The cost and the pointwise displacement bound hold at
the same retained state. The path data use exactly the window
argument of the phase selection.
-/

noncomputable section
namespace Kirchhoff.Unified.Forecast.Packet

open Weights.Cluster (Param Band Pair Packets)
open Finset MeasureTheory

variable {ι : Type*} {σ : ι → Param} {r : ι → ℝ}
    {b : Scale σ r} {s t : State σ r} {i : ι} {p : Orbit ι}
    {P Q : Parameter → Orbit ι} {K : Set Parameter}
    {ε F : ι → ℝ} {A B C δ M L : ℝ}


open Weights.Old (length)

variable {q₀ : Parameter} {V η : ℝ} {W O I n u : ℕ}

structure Prediction (b : Scale σ r) (P Q : Parameter → Orbit ι)
    (s : State σ r) (O W I : ℕ) (q₀ : Parameter) (M δ V η : ℝ) (ε : ι → ℝ) : Prop where
  paths : Window O W I q₀ (drift b.β M * δ) V η (natural b P s) (params b P Q s)
  pairs : ∀ n ∈ Icc O (O+W), ∀ u ≤ n+1+I, ∀ i ∈ b.old,
    ∀ q, length ((trajectory b P Q s n u).z i q) ≤ ε i ^ 3
  cost : ∀ n ∈ Icc O (O+W), ∀ u < n+1+I,
    0 ≤ forecastLoss b P Q s n u ∧ forecastLoss b P Q s n u ≤ lossCap M * δ

theorem predictions (h : Data b M δ ε F) (hd : Dissipative b)
    (hp : Guide b P K M δ L) (hq : Guide b Q K M δ L)
    (hL : 0 ≤ L) (hv : L * V ≤ 1) (hV : V ≤ 1)
    (hregion : ∀ x, ‖x - q₀‖ ≤ η → x ∈ K)
    (hinit : ‖view b s - q₀‖ + V ≤ η)
    (hsize : ∀ i ∈ b.old, ∀ q, price M * length (s.z i q) ≤ ε i ^ 3)
    (hn : ((O+W+1+I:ℕ):ℝ) * (drift b.β M * δ) ≤ V) :
    Prediction b P Q s O W I q₀ M δ V η ε := by
  have hc (n : ℕ) (hn' : n ∈ Icc O (O+W)) (u : ℕ) (hu : u ≤ n+1+I) :=
    one_candidate h hp hq hL hv hV hregion hinit hsize hn n u
      (by have := (mem_Icc.mp hn').2; omega)
  have hs (n : ℕ) (hn' : n ∈ Icc O (O+W)) (u : ℕ) (hu : u < n+1+I) :=
    next_bounds h hp hq (s := s) (n := n) (u := u)
      (hregion _ (hc n hn' u hu.le).2.1) (square_bound h (hc n hn' u hu.le).1)
  refine ⟨?_, fun n hn' u hu => (hc n hn' u hu).1, ?_⟩
  · exact window (fun n hn' u hu => (hc n hn' u hu).2.1)
      (fun n hn' u hu => (hs n hn' u hu).2)
      (fun n hn' u hu => (hc n hn' u hu).2.2)
  · intro n hn' u hu
    have hm := hregion _ (hc n hn' u hu.le).2.1
    have g := mark_guide hp hq n u
    exact ⟨charge_nonneg hd (g.regular _ hm) (fun i hi => (g.damp _ hm i hi).1) _,
      le_of_abs_le (hs n hn' u hu).1⟩

theorem Prediction.sup (h : Prediction b P Q s O W I q₀ M δ V η ε)
    (hn : n ∈ Icc O (O+W)) (hu : u ≤ n+1+I) (hi : i ∈ b.old) :
    ‖(trajectory b P Q s n u).z i‖ ≤ ε i ^ 3 := by
  have hb (q : Band (σ i) (r i)) :=
    (norm_le_length _).trans (h.pairs n hn u hu i hi q)
  have he := (norm_nonneg _).trans (hb (Weights.Cluster.centre σ r i))
  exact (ContinuousMap.norm_le _ he).mpr hb

theorem Prediction.leg_regular (h : Prediction b P Q s O W I q₀ M δ V η ε)
    (hp : Guide b P K M δ L) (hq : Guide b Q K M δ L)
    (hregion : ∀ x, ‖x - q₀‖ ≤ η → x ∈ K)
    (hn : n ∈ Icc O (O+W)) (hu : u ≤ n+1+I) :
    (leg b P Q s n u).Regular M :=
  (mark_guide hp hq n u).regular _ (hregion _ (h.paths.near n hn u hu))

end Kirchhoff.Unified.Forecast.Packet
