module

public import Unified.ForecastBounds

@[expose] public section

/-!
# Velocities and the full-period charge of a candidate

These estimates on the whole model period are also available on its
intersection with the true duration. No phase approximation is needed
for the bound on the velocity itself.
-/

noncomputable section
namespace Kirchhoff.Unified.Forecast

open Damping.Arcs

variable {ι : Type*} {b : Scale ι} {P Q : Parameter → Orbit ι} {K : Set Parameter}
    {ε : ι → ℝ} {M r L V η : ℝ} {s : State ι} {q₀ : Parameter}
    {n u A W B : ℕ} {i : ι} {t : ℝ}

def leg (b : Scale ι) (P Q : Parameter → Orbit ι) (s : State ι) (n u : ℕ) :=
  mark P Q n u (params b P Q s n u)

theorem guide_at (hp : Guide b P K M r L) (hq : Guide b Q K M r L) (n u : ℕ) :
    Guide b (mark P Q n u) K M r L := by
  unfold mark
  split
  · exact hp
  · exact hq

theorem Prediction.regular (h : Prediction b P Q s A W B q₀ M r V η ε)
    (hp : Guide b P K M r L) (hq : Guide b Q K M r L)
    (hregion : ∀ x, ‖x - q₀‖ ≤ η → x ∈ K)
    (hn : n ∈ Finset.Icc A (A+W)) (hu : u < n+1+B) :
    (leg b P Q s n u).Regular M :=
  (guide_at hp hq n u).regular _ (hregion _ (h.paths.near n hn u hu.le))

theorem Prediction.velocity_cube (h : Prediction b P Q s A W B q₀ M r V η ε)
    (hd : Data b M r ε) (hn : n ∈ Finset.Icc A (A+W)) (hu : u < n+1+B)
    (hp : (leg b P Q s n u).Regular M) (hi : i ∈ b.old)
    (ht : t ∈ Set.Icc 0 (leg b P Q s n u).duration) :
    |passiveV b (leg b P Q s n u) (trajectory b P Q s n u) i t| ≤
      factor M M * ε i ^ 3 := by
  refine (snd_le _).trans ((trace_bound hd hp (trajectory b P Q s n u) hi ht).trans ?_)
  exact mul_le_mul_of_nonneg_left ((norm_le_length _).trans (h.pairs n hn u hu.le i hi))
    (factor_nonneg hp.control.pos.le _)

theorem Prediction.velocity (h : Prediction b P Q s A W B q₀ M r V η ε)
    (hd : Data b M r ε) (hn : n ∈ Finset.Icc A (A+W)) (hu : u < n+1+B)
    (hp : (leg b P Q s n u).Regular M) (hi : i ∈ b.old) (hε : 0 ≤ ε i)
    (ht : t ∈ Set.Icc 0 (leg b P Q s n u).duration) :
    |passiveV b (leg b P Q s n u) (trajectory b P Q s n u) i t| ≤
      factor M M * ε i := by
  refine (h.velocity_cube hd hn hu hp hi ht).trans
    (mul_le_mul_of_nonneg_left ?_ (factor_nonneg hp.control.pos.le _))
  rw [show (3:ℕ) = 2+1 from rfl,pow_succ,sq]
  exact (mul_le_of_le_one_right (mul_nonneg hε hε) (hd.cutoff i hi)).trans
    (mul_le_of_le_one_right hε (hd.cutoff i hi))

theorem Prediction.low (h : Prediction b P Q s A W B q₀ M r V η ε)
    (hd : Data b M r ε) (hn : n ∈ Finset.Icc A (A+W)) (hu : u < n+1+B)
    (hp : (leg b P Q s n u).Regular M)
    (ha : ∀ i ∈ (leg b P Q s n u).active, 0 ≤ b.d i ∧ b.d i ≤ r) :
    let p := leg b P Q s n u
    (∫ t in (0:ℝ)..p.duration, 4 * b.d p.low * p.v p.low t ^ 2) ≤
      forecastLoss b P Q s n u := by
  intro p
  obtain ⟨_,_,_,he,_⟩ := charge_bounds hd hp ha (square_bound hd (h.pairs n hn u hu.le))
  refine (hp.low_loss (b := b) (fun i hi => (ha i hi).1)).2.trans ?_
  change activeLoss b p ≤ charge b (leg b P Q s n u) (trajectory b P Q s n u)
  rw [he]
  exact le_add_of_nonneg_right (intervalIntegral.integral_nonneg hp.control.time
    fun t _ => rate_nonneg (fun i hi => (hd.old_damp hi).1) _ t)

end Kirchhoff.Unified.Forecast
