module

public import Weights.CutJointTrace
public import Weights.CutCommon

@[expose] public section

/-!
# Quantitative trace margins under a joint perturbation

The scalar margin is chosen together with the parameter neighborhood.
The trace inequality puts every real multiplier strictly outside the
prescribed exponential annulus.
-/

noncomputable section

namespace Kirchhoff.Weights.CutReference

open Filter Metric Modal Modal.Mark Hyperbolic Cascade Cascade.MarkTemplates Cascade.Factors CutAssembly
open scoped Topology

def margin (μ : ℝ) : ℝ := Real.exp (2*μ) + Real.exp (-2*μ)

@[simp] theorem margin_zero : margin 0 = 2 := by norm_num [margin]

theorem margin_lower (μ : ℝ) : 2 ≤ margin μ := by
  have he := Real.add_one_le_exp (2*μ)
  have he' := Real.add_one_le_exp (-2*μ)
  unfold margin
  linarith

theorem eigen_gap {A : Plane → Plane} (hA : Area A) {μ : ℝ} (ht : margin μ < |tr A|)
    {x : Plane} (hx : x ≠ 0) {t : ℝ} (he : A x = t • x) :
    |t| < Real.exp (-2*μ) ∨ Real.exp (2*μ) < |t| := by
  have hc := hA.cayley x
  rw [he,hA.smul,he,smul_smul,smul_smul] at hc
  have hk : tr A * t = t^2 + 1 := by
    apply smul_left_injective ℝ hx
    change (tr A * t) • x = (t^2 + 1) • x
    rw [add_smul, one_smul, sq, hc, sub_add_cancel]
  have hab : |tr A| * |t| = |t|^2 + 1 := by
    rw [← abs_mul, hk, abs_of_pos (by positivity : (0:ℝ) < t^2 + 1),sq_abs]
  by_contra! hn
  have hpos := (Real.exp_pos _).trans_le hn.1
  have hlt := mul_lt_mul_of_pos_right ht hpos
  have hid : Real.exp (2*μ) * Real.exp (-2*μ) = 1 := by
    rw [← Real.exp_add,show 2*μ + -2*μ = 0 by ring,Real.exp_zero]
  unfold margin at hlt
  nlinarith [mul_nonneg (sub_nonneg.mpr hn.1) (sub_nonneg.mpr hn.2)]

variable {a f g β E : ℝ} {V : Set Key} {B : Fin 4 → Return}
    {y : Key → Pair} {T : Key → ℝ} {m : MovingMarks β E B V y T}

abbrev Parameters := (ℝ × ℝ) × Profile.Quad

def center (β E : ℝ) : Parameters := ((β,E),1)

def value (m : MovingMarks β E B V y T) (a f g : ℝ) (r : Fin 4) (d : Bool)
    (p : Parameters) (ρ : ℝ) :=
  m.score a r (nominalRates a f g r) d (input a f g r p,ρ)

/-- Four incident external modes, the two additional tests for the
next G mode, and the elliptic old F at the incoming end of the G switch. -/
structure Tests (m : MovingMarks β E B V y T) (a f g : ℝ) (p : Parameters) (μ : ℝ) : Prop where
  newF : margin μ < value m a f g 0 false p (a*f*p.2 2)
  oldF : margin μ < value m a f g 0 true p (f*p.2 0)
  newG : margin μ < value m a f g 2 false p (a*g*p.2 3)
  oldG : margin μ < value m a f g 2 true p (g*p.2 1)
  left : margin μ < value m a f g 0 false p (a*g*p.2 3)
  right : margin μ < value m a f g 0 true p (a*g*p.2 3)
  elliptic : value m a f g 2 false p (f*p.2 0) < 2

theorem value_center (ha : 0 < a)
    {r : Fin 4} {d : Bool} (hk : anchor a r (pair r) d (nominalRates a f g r) ∈ V) (ρ : ℝ) :
    value m a f g r d (center β E) ρ =
      Coupled.markTrace a β y T d (Profile.nominal a f g r) ρ := by
  change m.score a r (nominalRates a f g r) d (((β,E),nominalRates a f g r),ρ) = _
  simpa only [nominalRates,edge_rates,Profile.nominal] using m.score_base ha hk ρ

theorem value_continuous {r : Fin 4} {d : Bool}
    (hk : anchor a r (pair r) d (nominalRates a f g r) ∈ V)
    (c : ℝ) (i : Fin 4) :
    ContinuousAt (fun p : Parameters => value m a f g r d p (c*p.2 i)) (center β E) := by
  have hc : Continuous (fun p : Parameters => (input a f g r p,c*p.2 i)) :=
    (input_smooth a f g r).continuous.prodMk
      (continuous_const.mul ((continuous_apply i).comp continuous_snd))
  exact (m.score_continuous hk (c*(center β E).2 i)).comp'
    (f := fun p => (input a f g r p,c*p.2 i)) (x := center β E) hc.continuousAt

theorem tests_near (m : MovingMarks β E B V y T) (ha : 0 < a)
    (hk : ∀ r d, anchor a r (pair r) d (nominalRates a f g r) ∈ V)
    (ht : Coupled.TraceTests a f g β y T (fun _ => 1)) :
    ∀ᶠ w : Parameters × ℝ in 𝓝 (center β E,0), Tests m a f g w.1 w.2 := by
  have hleft : Tendsto (fun w : Parameters × ℝ => margin w.2) (𝓝 (center β E,0)) (𝓝 2) := by
    have hc : Continuous margin := by unfold margin; fun_prop
    simpa only [Function.comp_def,margin_zero] using
      (hc.comp continuous_snd).tendsto (center β E, (0:ℝ))
  have hv (r : Fin 4) (d : Bool) (c : ℝ) (i : Fin 4) :
      Tendsto (fun w : Parameters × ℝ => value m a f g r d w.1 (c*w.1.2 i))
        (𝓝 (center β E,0))
        (𝓝 (Coupled.markTrace a β y T d (Profile.nominal a f g r) (c*1))) := by
    have hq := (value_continuous (m := m) (hk r d) c i).tendsto.comp
      (continuous_fst.tendsto (center β E, (0:ℝ)))
    rw [value_center ha (hk r d)] at hq
    exact hq
  filter_upwards [hleft.eventually_lt (hv 0 false (a*f) 2) ht.newF,
    hleft.eventually_lt (hv 0 true f 0) ht.oldF,
    hleft.eventually_lt (hv 2 false (a*g) 3) ht.newG,
    hleft.eventually_lt (hv 2 true g 1) ht.oldG,
    hleft.eventually_lt (hv 0 false (a*g) 3) ht.left,
    hleft.eventually_lt (hv 0 true (a*g) 3) ht.right,
    (hv 2 false f 0).eventually (gt_mem_nhds ht.elliptic)]
    with w h₁ h₂ h₃ h₄ h₅ h₆ h₇
  exact ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩

end Kirchhoff.Weights.CutReference
