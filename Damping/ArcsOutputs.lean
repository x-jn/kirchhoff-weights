module

public import Damping.ArcsDouble

@[expose] public section

/-!
# Reading the simultaneous estimates

The ratio d/ρ uses the value zero when ρ vanishes. Thus there is
a bound for the section coordinates even when no external column
is specified. We also give the pointwise version on the common
interval and the physical transmission formula at zero labels.
-/

noncomputable section

namespace Damping.Arcs

open Set

variable {ι : Type*} {A B I : Finset ι} {β H T r C Δ t s u : ℝ}
  {ρ d W : ι → ℝ} {x v y w : ι → ℝ → ℝ} {j : ι}

theorem Window.ratio (p : Window I β H T r W ρ d) (hj : j ∈ I) :
    |d j / ρ j| ≤ 1 ∧ d j = ρ j * (d j / ρ j) := by
  have hd := p.damp _ hj
  have he := p.shear _ hj
  by_cases hz : ρ j = 0
  · rw [hz,abs_zero] at he
    simp [hz, le_antisymm he hd]
  · rw [abs_div, abs_of_nonneg hd]
    exact ⟨(div_le_one (abs_pos.mpr hz)).mpr he,(mul_div_cancel₀ _ hz).symm⟩

theorem Single.lipschitz (h : Single I B β T r C ρ d x v t) (hu : u ∈ Icc 0 T)
    (hs : s ∈ Icc 0 T) : |stiffness I β x u - stiffness I β x s| ≤ C * |u-s| :=
  increment (convex_Icc _ _) (fun z hz =>
    ⟨_,h.first z hz,(le_add_of_nonneg_right (abs_nonneg _)).trans (h.slope z hz)⟩) hu hs

theorem Single.all_labels (h : Single I B β T r C ρ d x v t)
    (p : Window I β H T r W ρ d)
    (hz : ∀ j ∉ I, x j = 0 ∧ v j = 0) (j : ι) :
    (x j t, v j t) = Real.exp (-d j * t) •
      Rop (d j / ρ j) (curve I β T x) (ρ j) t (x j 0, v j 0) := by
  by_cases hj : j ∈ I
  · exact h.transmit j hj _ (p.ratio hj).2
  · rw [(hz _ hj).1,(hz _ hj).2]
    change (0 : ℝ × ℝ) = Real.exp (-d j * t) •
      Rop (d j / ρ j) (curve I β T x) (ρ j) t (0 : ℝ × ℝ)
    rw [map_zero,smul_zero]

theorem Bounded.curveGap_le (h : Bounded I β H T r W ρ d x v)
    (h' : Bounded I β H T r W ρ d y w) (hu : u ∈ Icc 0 T) :
    |stiffness I β x u - stiffness I β y u| ≤ curveGap I β T x y := by
  have hb : BddAbove (Set.range fun z : Icc (0:ℝ) T =>
      |stiffness I β x z.val - stiffness I β y z.val|) := by
    refine ⟨ceiling H + ceiling H, ?_⟩
    rintro _ ⟨z,rfl⟩
    exact (abs_sub _ _).trans
      (add_le_add (h.control.abs z.property) (h'.control.abs z.property))
  exact le_ciSup hb (⟨u,hu⟩ : Icc (0:ℝ) T)

theorem Twin.main (h : Twin I B A β T r C Δ ρ d x v y w t s)
    (p : Window I β H T r W ρ d) (hj : j ∈ A) (hi : j ∈ I) :
    ‖parameter I B β x v 0 - parameter I B β y w 0‖ +
      curveGap I β T x y + |t-s| + ‖sample A x v t - sample A y w s‖ ≤ C * Δ := by
  obtain ⟨hk,he⟩ := p.ratio hi
  exact (le_add_of_nonneg_right (norm_nonneg _)).trans (h.active _ hj _ hk he)

theorem Twin.pointwise (h : Twin I B A β T r C Δ ρ d x v y w t s)
    (p : Bounded I β H T r W ρ d x v) (p' : Bounded I β H T r W ρ d y w)
    (hj : j ∈ A) (hi : j ∈ I) (hu : u ∈ Icc 0 T) :
    ‖parameter I B β x v 0 - parameter I B β y w 0‖ +
      |stiffness I β x u - stiffness I β y u| + |t-s| +
      ‖sample A x v t - sample A y w s‖ ≤ C * Δ :=
  (add_le_add (add_le_add (add_le_add le_rfl (p.curveGap_le p' hu)) le_rfl) le_rfl).trans
    (h.main p.toWindow hj hi)

end Damping.Arcs
