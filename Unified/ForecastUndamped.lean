module

public import Unified.ForecastActual
public import Unified.ForecastDimensional
public import Unified.SelectSigned

@[expose] public section

/-!
# The exact undamped specialization of the prediction

The shear and the clock multiplier disappear separately. At the
flight the predictor uses the target mark, in the source clock.
The cut orbit in the shooting equation remains a different object.
-/

noncomputable section
namespace Kirchhoff.Unified.Forecast

open Damping.Transfer Weights.Old

@[simp] theorem undamped_advance (ρ : ℝ) (p : Period) :
    advance ρ 0 p = p.U ρ := by
  rw [advance,mul_zero,zero_mul,neg_zero,Real.exp_zero,one_smul]
  have hp : shift 0 p = p := by simp [shift]
  apply ContinuousLinearMap.ext
  intro z
  rw [reduced_apply,hp]
  simp [shear_apply]

theorem undamped_trace {ι : Type*} (β L : ℝ) (I : Finset ι) (ω : ι → ℝ)
    (p : Orbit ι) (s : State ι) (i : ι) (t : ℝ) :
    trace (physical β L I ω (fun _ => 0)) p s i t =
      (Period.ofPhysical p.coeff t).U (ω i / L) (s.z i) := by
  simp [trace,physical]

theorem undamped_step {ι : Type*} (β L : ℝ) (I : Finset ι) (ω : ι → ℝ)
    (P Q : Parameter → Orbit ι) (s : State ι) (n j : ℕ) (i : ι) (hi : i ∈ I) :
    let b := physical β L I ω (fun _ => 0)
    let q := params b P Q s n
    let p := orbitAt (fun x => (P x).period) (fun x => (Q x).period) q n j
    (trajectory b P Q s n (j+1)).z i = p.U (ω i / L) ((trajectory b P Q s n j).z i) := by
  intro b q p
  rw [trajectory_old (show i ∈ b.old from hi)]
  change advance (ω i / L) (√β * 0 / ω i) p _ = _
  rw [mul_zero,zero_div,undamped_advance]

namespace Native

open Cascade (Label)
open Cascade.Factors
open Cascade.MarkTemplates (Key Return)
open Weights.CutReference (MovingMarks)

variable {a f g β E R : ℝ} {B : Fin 4 → Return} {V : Set Key}
    {y : Key → Pair} {T : Key → ℝ} {m : MovingMarks β E B V y T}

/-- At j = n this is the repeated period at the target. -/
theorem undamped_candidate (m : MovingMarks β E B V y T)
    (P : Cascade.CutAssembly.System a f g β E y T) (ha : 0 < a) (hf : 0 < f)
    (hfg : f < g) (hR : 0 < R) (w : Label → ℝ) (K M n j : ℕ) (t : State Label)
    (i : Label) (hi : i ∈ oldLabels K M) :
    let A := physical m a f g w R
    let h := Select.candidateStart a R β w (fun _ => 0) K M (A M) (A (M+1)) t
    let d := if j < n then false else true
    let q := view h.b (h.state n j)
    let p := Weights.Coupled.nativePeriod m P (Fin.ofNat 4 M) d (q,Select.physicalRates w R a M)
    (h.state n j).energy = t.energy ∧
    (h.state n (j+1)).z i = p.U (w i / Damping.Waits.freq R a (M/4)) ((h.state n j).z i) := by
  intro A h d q p
  have hp : orbitAt (fun x => (h.P x).period) (fun x => (h.Q x).period)
      (params h.b h.P h.Q h.z n) n j = p := by
    unfold orbitAt p d
    split
    · exact physical_period m P ha hf hfg hR w M false q
    · exact physical_period m P ha hf hfg hR w M true q
  constructor
  · exact undamped_energy β (Damping.Waits.freq R a (M/4)) (oldLabels K M) w h.P h.Q h.z n j
  · rw [← hp]
    exact undamped_step β (Damping.Waits.freq R a (M/4)) (oldLabels K M) w h.P h.Q h.z n j i hi

end Native
end Kirchhoff.Unified.Forecast
