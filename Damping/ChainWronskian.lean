module

public import Kirchhoff.Dynamics.Columns
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section

/-!
# A finite-detuning identity on physical arcs

The slope integral involves the *detuned* passive solution, so all
identities here are exact. Its first column at resonance reduces to
the certified positive action integral.
-/

noncomputable section
namespace Damping.Chain

open Kirchhoff Set MeasureTheory

def mixed (h : ℝ) (c x v y w : ℝ → ℝ) (a b : ℝ) : ℝ :=
  ∫ t in a..b, h * (c t * x t * y t + v t * w t)

theorem mixed_self (h : ℝ) (c x v : ℝ → ℝ) (a b : ℝ) :
    mixed h c x v x v a b = Passive.D h c x v a b := by
  unfold mixed Passive.D Passive.dDensity
  congr 1
  ext t
  ring

theorem detuned_wronskian {h d a b : ℝ} {c x v y w : ℝ → ℝ}
    (hc : ContinuousOn c (uIcc a b))
    (hq : Passive.Solves h c x v a b)
    (hw : Passive.Solves ((1+d)*h) c y w a b) :
    v b * y b - x b * w b =
      (v a * y a - x a * w a) + d * mixed h c x v y w a b := by
  let f := fun t => v t * y t - x t * w t
  let g := fun t => h * (c t * x t * y t + v t * w t)
  have hc' : ContinuousOn g (uIcc a b) :=
    continuousOn_const.mul (((hc.mul hq.continuous_x).mul hw.continuous_x).add
      (hq.continuous_v.mul hw.continuous_v))
  have hd (t : ℝ) (ht : t ∈ uIcc a b) : HasDerivAt f (d * g t) t := by
    obtain ⟨hx,hv⟩ := hq t ht
    obtain ⟨hy,hz⟩ := hw t ht
    convert (hv.fun_mul hy).fun_sub (hx.fun_mul hz) using 1
    simp only [g]
    ring
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (continuousOn_const.mul hc').intervalIntegrable
  rw [intervalIntegral.integral_const_mul] at hi
  change f b = f a + d * (∫ t in a..b, g t)
  rw [hi]
  ring

variable {ι : Type*} [Fintype ι]
open Kirchhoff.Modal

def columnSlope (β : ℝ) (h : ι → ℝ) (z : State ι) (i : ι) (r : ℝ) (p : ℝ × ℝ)
    (T : ℝ) : ℝ :=
  mixed (h i) (fun t => coeff β (flow β h z t))
    (fun t => (flow β h z t).1 i) (fun t => (flow β h z t).2 i)
    (fun t => (passiveColumn β h z r p t).1)
    (fun t => (passiveColumn β h z r p t).2) 0 T

theorem columnSlope_eq (β : ℝ) (h : ι → ℝ) (z : State ι) (i : ι)
    (d : ℝ) (p : ℝ × ℝ) (T : ℝ) :
    let r := (1+d)*h i
    let w := passiveTransfer β h z r T p
    (flow β h z T).2 i * w.1 - (flow β h z T).1 i * w.2 =
      (z.2 i * p.1 - z.1 i * p.2) + d * columnSlope β h z i r p T := by
  intro r w
  have hc : Continuous (fun t => coeff β (flow β h z t)) :=
    (contDiff_coeff β 1).continuous.comp (contDiff_flow β h z).continuous
  have hq : Passive.Solves (h i) (fun t => coeff β (flow β h z t))
      (fun t => (flow β h z t).1 i) (fun t => (flow β h z t).2 i) 0 T := by
    intro t _
    have hp := hasDerivAt_field_iff.mp (hasDerivAt_flow β h z t)
    exact ⟨hp.1 i,hp.2 i⟩
  have hs := detuned_wronskian (d := d) hc.continuousOn hq
    (passiveColumn_solves β h z r p 0 T)
  simpa only [w, passiveTransfer_apply, flow_zero, passiveColumn_zero, columnSlope] using hs

theorem columnSlope_self (β : ℝ) (h : ι → ℝ) (z : State ι) (i : ι) (T : ℝ) :
    columnSlope β h z i (h i) (z.1 i,z.2 i) T =
      Passive.D (h i) (fun t => coeff β (flow β h z t))
        (fun t => (flow β h z t).1 i) (fun t => (flow β h z t).2 i) 0 T := by
  have ha (t : ℝ) : passiveColumn β h z (h i) (z.1 i,z.2 i) t =
      ((flow β h z t).1 i,(flow β h z t).2 i) := by
    rw [← passiveTransfer_apply, passiveTransfer_flow]
  simp only [columnSlope, ha, mixed_self]

/-- Joint continuity in the modal parameters and in the return time. -/
theorem continuous_columnSlope {X : Type*} [TopologicalSpace X]
    {β r t : X → ℝ} {h : X → ι → ℝ} {z : X → State ι} {p : X → ℝ × ℝ} (i : ι)
    (hβ : Continuous β) (hh : Continuous h) (hz : Continuous z)
    (hr : Continuous r) (hp : Continuous p) (ht : Continuous t) :
    Continuous (fun a => columnSlope (β a) (h a) (z a) i (r a) (p a) (t a)) := by
  let f (a : X) (u : ℝ) := h a i * (coeff (β a) (flow (β a) (h a) (z a) u) *
    (flow (β a) (h a) (z a) u).1 i *
    (passiveColumn (β a) (h a) (z a) (r a) (p a) u).1 +
    (flow (β a) (h a) (z a) u).2 i *
    (passiveColumn (β a) (h a) (z a) (r a) (p a) u).2)
  have hc : Continuous f.uncurry := by
    have hb : Continuous (fun a : X × ℝ => β a.1) := hβ.comp continuous_fst
    have hf : Continuous (fun a : X × ℝ => h a.1) := hh.comp continuous_fst
    have hv : Continuous (fun a : X × ℝ => z a.1) := hz.comp continuous_fst
    have hu := continuous_passiveColumn_comp hb hf hv (hr.comp continuous_fst)
      (hp.comp continuous_fst) continuous_snd
    have he := (contDiff_flow_joint (ι := ι)).continuous.comp
      (((hb.prodMk hf).prodMk hv).prodMk continuous_snd)
    have hs : Continuous (fun a : X × ℝ => coeff (β a.1) (flow (β a.1) (h a.1) (z a.1) a.2)) :=
      hb.add (continuous_finsetSum _ fun j _ => ((continuous_apply j).comp he.fst).pow 2)
    exact ((continuous_apply i).comp hf).mul
      (((hs.mul ((continuous_apply i).comp he.fst)).mul hu.fst).add
        (((continuous_apply i).comp he.snd).mul hu.snd))
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous hc ht

end Damping.Chain
