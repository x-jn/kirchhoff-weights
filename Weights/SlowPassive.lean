module

public import Weights.SlowTransfer
public import Kirchhoff.Cascade.MarkedDiagonal
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section

/-!
# Exact mixed Wronskian formula along a physical flight

An active pair and a passive column have frequencies h and (1+δ)h.
Dividing the increment of their Wronskian by δ has a continuous
extension through resonance. The extension is the mixed action
integral over that same flight.
-/

noncomputable section

namespace Kirchhoff.Weights.WordTransfer

open Hyperbolic Modal Set

variable {ι : Type*} [Fintype ι]

def mode (i : ι) (z : State ι) : Plane := (z.1 i, z.2 i)

theorem mode_ne {z : State ι} {i : ι} (hz : mode i z ≠ 0)
    (β : ℝ) (h : ι → ℝ) (T : ℝ) : mode i (flow β h z T) ≠ 0 := by
  intro he
  have hv := (flow_pair_zero_iff β h z i T).mp ⟨congrArg Prod.fst he, congrArg Prod.snd he⟩
  exact hz (Prod.ext hv.1 hv.2)

def mixedDensity (β : ℝ) (h : ι → ℝ) (z : State ι) (i : ι) (δ : ℝ) (p : Plane) (t : ℝ) : ℝ :=
  let q := flow β h z t
  let w := passiveColumn β h z ((1 + δ) * h i) p t
  h i * (q.2 i * w.2 + coeff β q * q.1 i * w.1)

def mixedIntegral (β : ℝ) (h : ι → ℝ) (z : State ι) (i : ι) (δ : ℝ) (p : Plane) (T : ℝ) : ℝ :=
  ∫ t in (0:ℝ)..T, mixedDensity β h z i δ p t

def asMatrix (β : ℝ) (h : ι → ℝ) (z : State ι) (i : ι) (δ T : ℝ) : End :=
  moving (mode i z) (mode i (flow β h z T)) (passiveTransfer β h z ((1 + δ)*h i) T)

def arcEntries (β : ℝ) (h : ι → ℝ) (z : State ι) (i : ι) (δ T : ℝ) : Entries :=
  let A := asMatrix β h z i δ T
  (((A e₁).1,(A e₂).1),
    (mixedIntegral β h z i δ (mode i z) T, mixedIntegral β h z i δ (normal (mode i z)) T))

theorem mode_solves (β : ℝ) (h : ι → ℝ) (z : State ι) (i : ι) (T : ℝ) :
    Passive.Solves (h i) (fun t => coeff β (flow β h z t))
      (fun t => (flow β h z t).1 i) (fun t => (flow β h z t).2 i) 0 T := by
  intro t _
  have d := hasDerivAt_field_iff.mp (hasDerivAt_flow β h z t)
  exact ⟨d.1 i, d.2 i⟩

theorem mixed_deriv (β : ℝ) (h : ι → ℝ) (z : State ι) (i : ι)
    (δ : ℝ) (p : Plane) (t : ℝ) :
    HasDerivAt (fun s => (read (mode i (flow β h z s))
      (passiveColumn β h z ((1 + δ)*h i) p s)).2) (δ * mixedDensity β h z i δ p t) t := by
  obtain ⟨hx,hv⟩ := mode_solves β h z i t t right_mem_uIcc
  obtain ⟨hy,hw⟩ := passiveColumn_solves β h z ((1+δ)*h i) p 0 t t right_mem_uIcc
  refine ((hx.fun_mul hw).fun_sub (hv.fun_mul hy)).neg.congr_deriv ?_
  dsimp only [mixedDensity]
  ring

theorem second_row (β : ℝ) (h : ι → ℝ) {z : State ι} {i : ι} (hz : mode i z ≠ 0)
    (δ T : ℝ) (u : Plane) :
    (asMatrix β h z i δ T u).2 = u.2 + δ * mixedIntegral β h z i δ (write (mode i z) u) T := by
  let p := write (mode i z) u
  have hy : Continuous (mixedDensity β h z i δ p) := by
    have hv := (contDiff_passiveColumn β h z ((1+δ)*h i) p).continuous
    have hx := (contDiff_flow β h z).continuous
    have hc := (contDiff_coeff (ι := ι) β 1).continuous.comp hx
    exact continuous_const.mul (((continuous_apply i |>.comp hx.snd).mul hv.snd).add
      ((hc.mul (continuous_apply i |>.comp hx.fst)).mul hv.fst))
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := 0) (b := T) (fun t _ => mixed_deriv β h z i δ p t)
    ((continuous_const (y := δ)).mul hy |>.intervalIntegrable 0 T)
  rw [intervalIntegral.integral_const_mul, flow_zero, passiveColumn_zero,
    show p = write (mode i z) u from rfl, read_write hz] at he
  rw [asMatrix, moving, passiveTransfer_apply]
  exact (sub_eq_iff_eq_add'.mp he.symm)

theorem asMatrix_area {z : State ι} {i : ι} (hz : mode i z ≠ 0)
    (β : ℝ) (h : ι → ℝ) (δ T : ℝ) : Area (asMatrix β h z i δ T) :=
  moving_area hz (mode_ne hz β h T) (passiveTransfer_area _ _ _ _ _)

theorem act_arcEntries {z : State ι} {i : ι} (hz : mode i z ≠ 0)
    (β : ℝ) (h : ι → ℝ) (δ T : ℝ) :
    act δ (arcEntries β h z i δ T) = asMatrix β h z i δ T := by
  refine act_of_columns (asMatrix_area hz β h δ T) (Prod.ext rfl ?_) (Prod.ext rfl ?_)
  · have h₁ := second_row β h hz δ T e₁
    rw [write_first, show e₁.2 = 0 from rfl, zero_add] at h₁
    exact h₁
  · have h₂ := second_row β h hz δ T e₂
    rw [write_second] at h₂
    exact h₂

theorem resonance {z : State ι} {i : ι} (hz : mode i z ≠ 0)
    (β : ℝ) (h : ι → ℝ) (T : ℝ) :
    BaseEntries (arcEntries β h z i 0 T)
      (Passive.C (h i) (fun t => coeff β (flow β h z t))
        (fun t => (flow β h z t).1 i) (fun t => (flow β h z t).2 i) 0 T)
      (Passive.D (h i) (fun t => coeff β (flow β h z t))
        (fun t => (flow β h z t).1 i) (fun t => (flow β h z t).2 i) 0 T) := by
  have hc := (contDiff_coeff (ι := ι) β 1).continuous.comp (contDiff_flow β h z).continuous
  have hx := mode_solves β h z i T
  have hq : (flow β h z 0).1 i ^ 2 + (flow β h z 0).2 i ^ 2 ≠ 0 := by
    rw [flow_zero]; exact radius_ne hz
  have h₀ (t : ℝ) : passiveColumn β h z (h i) (mode i z) t = mode i (flow β h z t) := by
    rw [← passiveTransfer_apply]
    exact passiveTransfer_flow β h z i t
  unfold BaseEntries arcEntries asMatrix moving
  simp only [add_zero, one_mul, write_first, write_second]
  refine ⟨?_, ?_, ?_⟩
  · rw [passiveTransfer_apply, h₀]
    exact congrArg Prod.fst ((congrArg (read _) (write_first _)).symm.trans
      (read_write (mode_ne hz β h T) e₁))
  · let p := normal (mode i z)
    have hu := passiveColumn_solves β h z (h i) p 0 T
    have he := Passive.projection_difference hc.continuousOn hx hu
      (fun t ht => (Passive.radius_pos hc.continuousOn hx hq t ht).ne')
    have hinit : read (mode i z) p = e₂ := by
      rw [show p = write (mode i z) e₂ from (write_second _).symm, read_write hz]
    have hp : Passive.parallelPart (fun t => (flow β h z t).1 i)
        (fun t => (flow β h z t).2 i) (fun t => (passiveColumn β h z (h i) p t).1)
        (fun t => (passiveColumn β h z (h i) p t).2) 0 = 0 := by
      unfold Passive.parallelPart
      simp only [flow_zero, passiveColumn_zero]
      exact congrArg Prod.fst hinit
    have hd : Passive.det (fun t => (flow β h z t).1 i)
        (fun t => (flow β h z t).2 i) (fun t => (passiveColumn β h z (h i) p t).1)
        (fun t => (passiveColumn β h z (h i) p t).2) 0 = -1 := by
      unfold Passive.det
      simp only [flow_zero, passiveColumn_zero]
      exact neg_eq_iff_eq_neg.mp (congrArg Prod.snd hinit)
    rw [hd, neg_one_mul, hp, sub_zero] at he
    rw [passiveTransfer_apply]
    exact he.symm
  · unfold mixedIntegral Passive.D
    apply intervalIntegral.integral_congr
    intro t _
    simp only [mixedDensity, add_zero, one_mul, h₀, Passive.dDensity]
    unfold mode
    ring

end Kirchhoff.Weights.WordTransfer
