module

public import Damping.FrictionLifetime
public import Damping.TerminalStrong

@[expose] public section

/-!
# Preserving the trajectory, the terminal energy and the damping integral

The normalized time is t / √ε. The physical velocity is the normalized
velocity divided by √ε. The physical kinetic energy therefore includes
the factor ε. The balance at the two terminal times identifies the two
dissipation integrals, even though the paths have no strong energy trace.
-/

noncomputable section
open Set Filter MeasureTheory Kirchhoff
open scoped Topology

namespace Damping.Friction

open Damping.String Damping.Terminal

variable {ε T β E : ℝ} {u₀ v₀ : ℕ → ℝ} {u v : ℝ → ℕ → ℝ} {γ φ : ℝ → ℝ}

theorem allWeights_of_field (hs : Solves γ (Ico 0 T) u₀ v₀ u v)
    (hu : RapidOn T (positiveModes u)) (hv : RapidOn T (positiveModes v))
    (hd : Weights.AllData φ (wave u 0) (velocity (wave u) 0)) :
    AllWeights φ u₀ v₀ := by
  intro Θ hΘ q hq
  apply (summable_nat_add_iff 1).mp
  apply (hd Θ q hΘ hq).congr
  intro n
  obtain ⟨h₁,h₂⟩ := hs.coefficients hu hv hs.2.2.start n
  rw [h₁,h₂,(hs.mode (n+1)).initialU,(hs.mode (n+1)).initialV,freq_cast]

variable {P : Approximation β E (fun _ => delta ε)} (S : P.Trajectory)

/-- The field reconstructed from the positive modes in physical time. -/
abbrev massWave (ε : ℝ) {P : Approximation β E (fun _ => delta ε)}
    (S : P.Trajectory) : ℝ → ℝ → ℝ :=
  wave (posAt (speed ε) (unweight S.displacement))

theorem massWave_eq (t : ℝ) : massWave ε S t = S.field (speed ε * t) := rfl

theorem massWave_velocity (he : 0 < ε) {t : ℝ} (ht : t ∈ Ico 0 (√ε * S.time)) (x : ℝ) :
    velocity (massWave ε S) t x = speed ε * velocity S.field (speed ε * t) x :=
  velocity_change_time he S.solves S.normalized.rapidX.div_freq S.normalized.rapidV ht x

theorem massWave_energy (he : 0 < ε) {t : ℝ} (ht : t ∈ Ico 0 (√ε * S.time)) :
    massEnergy ε (massWave ε S) t = doubledEnergy S.field (speed ε * t) :=
  energy_change_time he S.solves S.normalized.rapidX.div_freq S.normalized.rapidV ht

theorem massWave_initial (he : 0 < ε) :
    massEnergy ε (massWave ε S) 0 = E / β^2 := by
  rw [massWave_energy S he ⟨le_rfl,mul_pos (Real.sqrt_pos.mpr he) S.time_pos⟩,
    mul_zero,S.energy_initial]

theorem massWave_bounds (he : 0 < ε) {t : ℝ} (ht : t ∈ Ico 0 (√ε * S.time)) :
    massEnergy ε (massWave ε S) t ∈ Icc (3 * (E / β^2) / 4) (E / β^2) := by
  rw [massWave_energy S he ht]
  apply S.retained
  rw [← scale_interval] at ht
  exact maps_interval (speed_pos he) S.time ht

theorem massWave_obstruction (he : 0 < ε) (h : S.StrongConclusion (LogWeights.weight 0)) :
    ∃ x y : StringSpace, ⇑(sineCoord x) = unweight S.displacement 0 ∧
      ⇑(sineCoord y) = vel (speed ε) (Damping.String.slots S.speed 0) ∧
      Obstruction ε (√ε * S.time) x y (massWave ε S) ∧
      NoStrongTrace (massWave ε S) (√ε * S.time) := by
  have ha : RapidOn S.time (positiveModes (unweight S.displacement)) :=
    S.normalized.rapidX.div_freq
  have hb : RapidOn S.time (positiveModes (Damping.String.slots S.speed)) :=
    S.normalized.rapidV
  have hw := allWeights_of_field S.solves ha hb h.physical.data
  have hl := (S.solves.blowup_iff ha hb).mpr h.physical.blowup
  obtain ⟨x,y,hx,hy,hxy,hn,_⟩ :=
    of_normalized_no_trace he S.solves hw hl h.physical.noTrace
  exact ⟨x,y,hx,hy,hxy,hn⟩

/-- The whole improper integral is unchanged after the time rescaling
when the coefficient in the energy identity is included on each side. -/
theorem massWave_loss (he : 0 < ε) (h : S.StrongConclusion (LogWeights.weight 0))
    {x y : StringSpace} (ho : Obstruction ε (√ε * S.time) x y (massWave ε S)) :
    IntegrableOn (kinetic (massWave ε S)) (Ico 0 (√ε * S.time)) ∧
    2 * (∫ s in Ico 0 (√ε * S.time), kinetic (massWave ε S) s) =
      4 * (∫ s in Ico 0 S.time, spatialPower (fun _ => delta ε) S.field s) ∧
    ∃ L ∈ Icc (3 * (E / β^2) / 4) (E / β^2),
      Tendsto (massEnergy ε (massWave ε S)) (𝓝[<] (√ε * S.time)) (𝓝 L) ∧
      L + 2 * (∫ s in Ico 0 (√ε * S.time), kinetic (massWave ε S) s) = E / β^2 := by
  have hlow (t : ℝ) (ht : t ∈ Ico 0 (√ε * S.time)) :
      3 * massEnergy ε (massWave ε S) 0 / 4 ≤ massEnergy ε (massWave ε S) t := by
    rw [massWave_initial S he]
    exact (massWave_bounds S he ht).1
  obtain ⟨_,L,hL,hm,hrel,_⟩ := S.lifetime h.physical
  have htime : Tendsto (fun t => speed ε * t) (𝓝[<] (√ε * S.time)) (𝓝[<] S.time) := by
    rw [← scale_interval]
    exact tends_from_left (speed_pos he) _
  have hlim : Tendsto (massEnergy ε (massWave ε S)) (𝓝[<] (√ε * S.time)) (𝓝 L) := by
    refine (hm.comp htime).congr' ?_
    filter_upwards [Ico_mem_nhdsLT ho.positive] with t ht using (massWave_energy S he ht).symm
  obtain ⟨M,_,hM,hbalance⟩ := ho.terminal_energy hlow
  rw [tendsto_nhds_unique hM hlim, massWave_initial S he] at hbalance
  exact ⟨(ho.loss_bound hlow).1, add_left_cancel (hbalance.trans hrel.symm),
    L,hL,hlim,hbalance⟩

end Damping.Friction
