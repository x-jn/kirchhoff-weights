module

public import Damping.FrictionSharpScale

@[expose] public section

/-!
# Weak endpoint and dissipation for positive mass

In energy coordinates the second component is √ε times the physical
velocity. The weak limit in these coordinates records the entire
nonlinear energy deficit separately from the friction integral.
-/

noncomputable section
open Set Filter MeasureTheory Kirchhoff
open scoped Topology

namespace Damping.Friction

open Damping.Terminal

variable {ε T β E : ℝ} {x y : StringSpace} {w : ℝ → ℝ → ℝ}

/-- Energy coordinates of the displacement and the mass-weighted velocity. -/
def massPath (ε : ℝ) (w : ℝ → ℝ → ℝ) (T : ℝ)
    (hd : ∀ t ∈ Ico 0 T, InDomain (1/2) (w t) ∧ InDomain 0 (velocity w t))
    (t : ℝ) : EnergySeq × EnergySeq :=
  ((energyPath w T hd t).1, √ε • (energyPath w T hd t).2)

theorem Obstruction.energy_domains (h : Obstruction ε T x y w) :
    ∀ t ∈ Ico 0 T, InDomain (1/2) (w t) ∧ InDomain 0 (velocity w t) :=
  fun t ht => ⟨(h.classical.domains t ht _).1,(h.classical.domains t ht _).2⟩

variable {P : Approximation β E (fun _ => delta ε)} (S : P.Trajectory)

theorem massWave_time (he : 0 < ε) :
    Tendsto (fun t => speed ε * t) (𝓝[<] (√ε * S.time)) (𝓝[<] S.time) := by
  rw [← scale_interval]
  exact tends_from_left (speed_pos he) _

theorem massWave_coefficients (he : 0 < ε) {t : ℝ}
    (ht : t ∈ Ico 0 (√ε * S.time)) (n : ℕ) :
    Kirchhoff.freq n * Kirchhoff.coeff (massWave ε S t) n = S.displacement (speed ε*t) n ∧
    √ε * Kirchhoff.coeff (velocity (massWave ε S) t) n = S.speed (speed ε*t) n := by
  have ht' : speed ε * t ∈ Ico 0 S.time := by
    rw [← scale_interval] at ht
    exact maps_interval (speed_pos he) _ ht
  refine ⟨(S.coefficients ht' n).1,?_⟩
  rw [← (S.coefficients ht' n).2]
  unfold Kirchhoff.coeff
  simp_rw [massWave_velocity S he ht, mul_assoc (speed ε)]
  rw [integral_const_mul,speed,mul_inv_cancel_left₀ (Real.sqrt_pos.mpr he).ne']

theorem massWave_escape (he : 0 < ε) :
    Escape.Escapes (𝓝[<] (√ε * S.time))
      (fun t n => Kirchhoff.freq n * Kirchhoff.coeff (massWave ε S t) n)
      (fun t n => √ε * Kirchhoff.coeff (velocity (massWave ε S) t) n) ((E/2)/β) := by
  have ht : ∀ᶠ t in 𝓝[<] (√ε * S.time), t ∈ Ico 0 (√ε * S.time) :=
    Ico_mem_nhdsLT (mul_pos (Real.sqrt_pos.mpr he) S.time_pos)
  exact (S.physical_escape.reparam (massWave_time S he)).congr
    (ht.mono fun _ h n => (massWave_coefficients S he h n).1)
    (ht.mono fun _ h n => (massWave_coefficients S he h n).2)

theorem massWave_path (he : 0 < ε)
    (hd : ∀ t ∈ Ico 0 (√ε * S.time),
      InDomain (1/2) (massWave ε S t) ∧ InDomain 0 (velocity (massWave ε S) t))
    {t : ℝ} (ht : t ∈ Ico 0 (√ε * S.time)) :
    massPath ε (massWave ε S) (√ε * S.time) hd t = S.path (speed ε * t) := by
  have ht' : speed ε * t ∈ Ico 0 S.time := by
    rw [← scale_interval] at ht
    exact maps_interval (speed_pos he) _ ht
  refine Prod.ext (lp.ext (funext fun n => ?_)) (lp.ext (funext fun n => ?_))
  · change (energyPath _ _ hd t).1 n = (S.path (speed ε * t)).1 n
    rw [energyPath_fst hd ht,(S.path_coordinates ht' n).1]
    exact (massWave_coefficients S he ht n).1
  · change √ε * (energyPath _ _ hd t).2 n = (S.path (speed ε * t)).2 n
    rw [energyPath_snd hd ht,(S.path_coordinates ht' n).2]
    exact (massWave_coefficients S he ht n).2

theorem massWave_weak (he : 0 < ε)
    (ho : Obstruction ε (√ε * S.time) x y (massWave ε S)) :
    Tendsto (fun t => toWeakSpace ℝ _
      (massPath ε (massWave ε S) (√ε * S.time) ho.energy_domains t))
      (𝓝[<] (√ε * S.time)) (𝓝 (toWeakSpace ℝ _ S.trace)) := by
  refine (S.weak_trace.comp (massWave_time S he)).congr' ?_
  filter_upwards [Ico_mem_nhdsLT ho.positive] with t ht
  rw [massWave_path S he ho.energy_domains ht]
  rfl

/-- The terminal weak energy and the two distinct forms of loss. -/
theorem massWave_defect (he : 0 < ε) (h : S.StrongConclusion (LogWeights.weight 0))
    (ho : Obstruction ε (√ε * S.time) x y (massWave ε S)) :
    ∃ D ≥ (E / β^2) / 2,
      Tendsto (massEnergy ε (massWave ε S)) (𝓝[<] (√ε * S.time))
        (𝓝 (Trace.energy S.trace + D)) ∧
      Trace.energy S.trace + D + 2 * (∫ t in Ico 0 (√ε * S.time),
        kinetic (massWave ε S) t) = E / β^2 := by
  obtain ⟨D,hD,hlim,hbal⟩ := S.defect h.physical
  obtain ⟨_,hloss,_⟩ := massWave_loss S he h ho
  rw [← hloss] at hbal
  refine ⟨D,hD,(hlim.comp (massWave_time S he)).congr' ?_,hbal⟩
  filter_upwards [Ico_mem_nhdsLT ho.positive] with t ht using (massWave_energy S he ht).symm

end Damping.Friction
