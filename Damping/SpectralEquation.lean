module

public import Damping.SpectralDifferentiated
public import Damping.SpectralScale
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Tactic.Module

@[expose] public section

/-!
# Strong vector equations at every power

The stiffness vector lies in the graph of the actual operator. The
damping is the graph vector of the actual multiplier. Explicit time
derivatives and the vector equation are asserted on the full half-open
interval, including the initial time.
-/

noncomputable section
namespace Damping.Spectral
open MeasureTheory Set Filter
open scoped ContDiff

variable {Y H : Type*} [MeasurableSpace Y] {ν : Measure Y}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {U : H ≃ₗᵢ[ℝ] Lp ℝ 2 ν} {A : H →ₗ.[ℝ] H} {ξ g w : Y → ℝ}
  {P Q X V R L : ℝ → H} {m : ℝ → ℝ} {p q : H} {T : ℝ}

/-- A strong vector equation at a prescribed time-dependent elastic
coefficient. All terms are smooth H-valued curves. -/
structure GraphEquation (A : H →ₗ.[ℝ] H) (U : H ≃ₗᵢ[ℝ] Lp ℝ 2 ν)
    (g : Y → ℝ) (c : ℝ → ℝ) (J : Set ℝ) (X V : ℝ → H) : Prop where
  smooth : ContDiffOn ℝ ∞ X J ∧ ContDiffOn ℝ ∞ V J
  derivative : ∀ t ∈ J, HasDerivWithinAt X (V t) J t
  acceleration : ∃ R D Z : ℝ → H,
    ContDiffOn ℝ ∞ R J ∧ ContDiffOn ℝ ∞ D J ∧ ContDiffOn ℝ ∞ Z J ∧
    ∀ t ∈ J, (X t,R t) ∈ A.graph ∧ Multiplies U g (V t) (D t) ∧
      HasDerivWithinAt V (Z t) J t ∧ Z t + (2 : ℝ) • D t + c t • R t = 0

theorem Represents.power_step (hA : Represents A U ξ)
    {u x z : H} {a : ℝ} (ha : 0 ≤ a)
    (hx : Multiplies U (fun y => ξ y ^ (2*a)) u x)
    (hz : Multiplies U (fun y => ξ y ^ (2*(a+1))) u z) : (x,z) ∈ A.graph := by
  apply (hA.2.2 _ _).mpr
  filter_upwards [hx,hz] with y h1 h2
  rw [h1,h2,show 2 * (a + 1) = 2 + 2*a by ring,
    Real.rpow_add_of_nonneg (hA.2.1 y) zero_le_two (mul_nonneg zero_le_two ha),
    Real.rpow_two,mul_smul]

theorem Evolution.graph_equation (hs : Evolution U ξ g m (Ico 0 T) p q P Q)
    (hA : Represents A U ξ)
    (hL : ∀ t ∈ Ico 0 T, Multiplies U ξ (P t) (L t))
    (hc : ContDiffOn ℝ ∞ (fun t => m (‖L t‖^2)) (Ico 0 T))
    (hx : ContDiffOn ℝ ∞ X (Ico 0 T)) (hv : ContDiffOn ℝ ∞ V (Ico 0 T))
    (hr : ContDiffOn ℝ ∞ R (Ico 0 T))
    (hX : ∀ t ∈ Ico 0 T, Multiplies U w (P t) (X t))
    (hV : ∀ t ∈ Ico 0 T, Multiplies U w (Q t) (V t))
    (hR : ∀ t ∈ Ico 0 T, (X t,R t) ∈ A.graph) :
    GraphEquation A U g (fun t => m (‖L t‖^2)) (Ico 0 T) X V := by
  have hI := uniqueDiffOn_Ico (0 : ℝ) T
  have hdx := (contDiffOn_infty_iff_derivWithin hI).mp hx
  have hdv := (contDiffOn_infty_iff_derivWithin hI).mp hv
  let Z := derivWithin V (Ico 0 T)
  let D := fun t => (-(1/2):ℝ) • (Z t + m (‖L t‖^2) • R t)
  have hD : ContDiffOn ℝ ∞ D (Ico 0 T) :=
    contDiffOn_const.smul (hdv.2.add (hc.smul hr))
  refine ⟨⟨hx,hv⟩,?_,R,D,Z,hr,hD,hdv.2,?_⟩
  · intro t ht
    have hd := (hdx.1 t ht).hasDerivWithinAt
    exact hd.congr_deriv ((hs.derivative_multiplier hX ht hd).unique (hV t ht))
  · intro t ht
    have hd := (hdv.1 t ht).hasDerivWithinAt
    refine ⟨hR t ht,hs.damping_of_derivative hA hV ht (hL t ht) (hX t ht)
      (hR t ht) hd,hd,?_⟩
    unfold D
    module

/-- Classical solution in all graph domains for the linear Kirchhoff law. -/
structure SmoothEvolution (A : H →ₗ.[ℝ] H) (U : H ≃ₗᵢ[ℝ] Lp ℝ 2 ν)
    (ξ g : Y → ℝ) (T : ℝ) (P Q : ℝ → H) : Prop where
  representation : Represents A U ξ
  solution : Evolution U ξ g (fun s => 1 + s) (Ico 0 T) (P 0) (Q 0) P Q
  powers : SmoothPowers U ξ (Ico 0 T) P ∧ SmoothPowers U ξ (Ico 0 T) Q
  equations : ∃ L : ℝ → H, ContDiffOn ℝ ∞ L (Ico 0 T) ∧
    (∀ t ∈ Ico 0 T, Multiplies U ξ (P t) (L t)) ∧
    GraphEquation A U g (fun t => 1 + ‖L t‖^2) (Ico 0 T) P Q ∧
    ∀ a : ℝ, 0 ≤ a → ∃ X V : ℝ → H,
      (∀ t ∈ Ico 0 T, Multiplies U (fun y => ξ y ^ (2*a)) (P t) (X t) ∧
        Multiplies U (fun y => ξ y ^ (2*a)) (Q t) (V t)) ∧
      GraphEquation A U g (fun t => 1 + ‖L t‖^2) (Ico 0 T) X V

theorem Evolution.smooth_equations (hs : Evolution U ξ g (fun s => 1 + s) (Ico 0 T)
    (P 0) (Q 0) P Q) (hA : Represents A U ξ)
    (hp : SmoothPowers U ξ (Ico 0 T) P) (hq : SmoothPowers U ξ (Ico 0 T) Q) :
    SmoothEvolution A U ξ g T P Q := by
  obtain ⟨L,hl,hL'⟩ := hp.2 (1/2) (by norm_num)
  have hL : ∀ t ∈ Ico 0 T, Multiplies U ξ (P t) (L t) := by
    simpa only [show (2:ℝ)*(1/2) = 1 by norm_num,Real.rpow_one] using hL'
  have hc : ContDiffOn ℝ ∞ (fun t => 1 + ‖L t‖^2) (Ico 0 T) :=
    contDiffOn_const.add (hl.norm_sq ℝ)
  refine ⟨hA,hs,⟨hp,hq⟩,L,hl,hL,?_,?_⟩
  · obtain ⟨R,hr,hR⟩ := hp.2 1 zero_le_one
    have ident (x : H) : Multiplies U (fun _ => 1) x x :=
      Eventually.of_forall fun _ => (one_smul ℝ _).symm
    exact hs.graph_equation hA hL hc hp.1 hq.1 hr
      (fun _ _ => ident _) (fun _ _ => ident _) (fun t ht => hA.graph_one.mpr (hR t ht))
  · intro a ha
    obtain ⟨X,hx,hX⟩ := hp.2 a ha
    obtain ⟨V,hv,hV⟩ := hq.2 a ha
    obtain ⟨R,hr,hR⟩ := hp.2 (a+1) (add_nonneg ha zero_le_one)
    exact ⟨X,V,fun t ht => ⟨hX t ht,hV t ht⟩,hs.graph_equation hA hL hc hx hv hr hX hV
      (fun t ht => hA.power_step ha (hX t ht) (hR t ht))⟩

end Damping.Spectral
