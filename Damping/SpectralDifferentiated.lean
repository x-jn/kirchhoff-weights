module

public import Damping.SpectralDerivative
public import Damping.ClustersProjection
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Differentiating a smooth solution in a spectral multiplier

The multiplier may be unbounded. The equations identify the strong
derivative of weighted displacement and the damping vector of weighted
velocity. The graph of the original operator supplies the stiffness.
-/

noncomputable section
namespace Damping.Spectral
open MeasureTheory Filter Set

variable {Y H : Type*} [MeasurableSpace Y] {ν : Measure Y}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {U : H ≃ₗᵢ[ℝ] Lp ℝ 2 ν} {A : H →ₗ.[ℝ] H} {ω g w : Y → ℝ}
  {P Q X V : ℝ → H} {m : ℝ → ℝ} {p q Z L R : H} {t T : ℝ}

private theorem multiplier_coordinates {x z : H} {f : Y → ℝ}
    (hw : Multiplies U w x z) (hx : ⇑(U x) =ᵐ[ν] f) :
    ⇑(U z) =ᵐ[ν] fun y => w y • f y := by
  filter_upwards [hw,hx] with y hy hz
  rw [hy,hz]

private theorem represented_strain {x z : H} {f : Y → ℝ}
    (hw : Multiplies U ω x z) (hx : ⇑(U x) =ᵐ[ν] f) :
    Local.strain ν ω f = ‖z‖^2 := by
  rw [← U.norm_map, Clusters.sq_norm_l2]
  apply integral_congr_ae
  filter_upwards [multiplier_coordinates hw hx] with y hy
  rw [hy,Real.norm_eq_abs,sq_abs]

theorem Evolution.derivative_multiplier (hs : Evolution U ω g m (Ico 0 T) p q P Q)
    (hX : ∀ s ∈ Ico 0 T, Multiplies U w (P s) (X s)) (ht : t ∈ Ico 0 T)
    (hd : HasDerivWithinAt X Z (Ico 0 T) t) :
    Multiplies U w (Q t) Z := by
  obtain ⟨u,v,hu,hUV⟩ := hs.modal
  have hh (s) (hm : s ∈ Ico 0 T) := multiplier_coordinates (hX _ hm) (hUV s hm).1
  have h : ⇑(U Z) =ᵐ[ν] fun y => w y • v t y := by
    refine derivative_ae ht hh hd ?_
    exact hu.modes.mono fun y hy => (hy.du t ht).const_smul (w y)
  filter_upwards [h,(hUV t ht).2] with y hy hz
  rw [hy,hz]

/-- The damping of the weighted velocity is a genuine H vector.
The formula does not require differentiating the damping as a function
of frequency. -/
theorem Evolution.damping_of_derivative (hs : Evolution U ω g m (Ico 0 T) p q P Q)
    (hA : Represents A U ω) (hV : ∀ s ∈ Ico 0 T, Multiplies U w (Q s) (V s))
    (ht : t ∈ Ico 0 T) (hL : Multiplies U ω (P t) L)
    {x : H} (hx : Multiplies U w (P t) x) (hR : (x,R) ∈ A.graph)
    (hd : HasDerivWithinAt V Z (Ico 0 T) t) :
    Multiplies U g (V t) ((-(1/2):ℝ) • (Z + m (‖L‖^2) • R)) := by
  obtain ⟨u,v,hu,hUV⟩ := hs.modal
  have hh (s) (hm : s ∈ Ico 0 T) := multiplier_coordinates (hV _ hm) (hUV s hm).2
  have ha := represented_strain hL (hUV t ht).1
  have he : ⇑(U Z) =ᵐ[ν] fun y => w y •
      ((-(ω y * m (‖L‖^2))) • (ω y • u t y) - (2 * g y) • v t y) := by
    refine derivative_ae ht hh hd ?_
    filter_upwards [hu.modes] with y hy
    have h := (hy.dv t ht).const_smul (w y)
    rw [ha] at h
    exact h
  unfold Multiplies
  rw [map_smul,map_add,map_smul]
  filter_upwards [he,hh t ht,multiplier_coordinates hx (hUV t ht).1,
    (hA.2.2 x R).mp hR,Lp.coeFn_smul (-(1/2):ℝ) (U Z + m (‖L‖^2) • U R),
    Lp.coeFn_add (U Z) (m (‖L‖^2) • U R),Lp.coeFn_smul (m (‖L‖^2)) (U R)]
    with y h1 h2 h3 h4 h5 h6 h7
  rw [h5,Pi.smul_apply,h6,Pi.add_apply,h7,Pi.smul_apply,h1,h2,h4,h3]
  simp only [smul_eq_mul]
  ring

end Damping.Spectral
