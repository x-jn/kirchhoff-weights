module

public import Damping.Osgood

@[expose] public section

/-!
# The running maximum used in Theorem 2.1

The maximum exists for continuous minorants. Its order bounds, doubling
inequality and use in the frequency split require only monotonicity.
-/

open Set

namespace Damping.Osgood

noncomputable section

/-- The frequency scale `n(x)` on `[1,∞)` for the lower damping profile `γ`. -/
def running (γ : ℝ → ℝ) (x : ℝ) : ℝ :=
  sSup ((fun t => t / (1 + γ t)) '' Icc 1 x)

variable {γ : ℝ → ℝ} {x t : ℝ}

/-- A continuous minorant makes the supremum a genuine maximum. -/
theorem exists_running (hγ : ∀ t ≥ 1, 0 ≤ γ t) (hc : ContinuousOn γ (Ici 1))
    (hx : 1 ≤ x) :
    ∃ t ∈ Icc 1 x, running γ x = t / (1 + γ t) := by
  have hratio : ContinuousOn (fun t => t / (1 + γ t)) (Icc 1 x) :=
    continuousOn_id.div (continuousOn_const.add (hc.mono Icc_subset_Ici_self))
      (fun t ht => (add_pos_of_pos_of_nonneg zero_lt_one (hγ t ht.1)).ne')
  obtain ⟨t, ht, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hx) hratio
  refine ⟨t, ht, IsGreatest.csSup_eq ⟨mem_image_of_mem _ ht, ?_⟩⟩
  rintro _ ⟨u, hu, rfl⟩
  exact hmax hu

theorem ratio_le_running (hγ : ∀ t ≥ 1, 0 ≤ γ t) (ht : 1 ≤ t) (htx : t ≤ x) :
    t / (1 + γ t) ≤ running γ x := by
  refine le_csSup ?_ (mem_image_of_mem _ (show t ∈ Icc 1 x from ⟨ht, htx⟩))
  refine ⟨x, ?_⟩
  rintro _ ⟨u, hu, rfl⟩
  exact (div_le_self (zero_le_one.trans hu.1) (le_add_of_nonneg_right (hγ u hu.1))).trans hu.2

theorem running_pos (hγ : ∀ t ≥ 1, 0 ≤ γ t) (hx : 1 ≤ x) :
    0 < running γ x :=
  (div_pos zero_lt_one (add_pos_of_pos_of_nonneg zero_lt_one (hγ 1 le_rfl))).trans_le
    (ratio_le_running hγ le_rfl hx)

theorem running_mono (hγ : ∀ t ≥ 1, 0 ≤ γ t) : MonotoneOn (running γ) (Ici 1) := by
  intro u hu v _ huv
  refine csSup_le ((nonempty_Icc.mpr hu).image _) ?_
  rintro _ ⟨t, ht, rfl⟩
  exact ratio_le_running hγ ht.1 (ht.2.trans huv)

theorem running_eq_of_monotone (hγ : ∀ t ≥ 1, 0 ≤ γ t)
    (hr : MonotoneOn (fun t => t / (1 + γ t)) (Ici 1)) (hx : 1 ≤ x) :
    running γ x = x / (1 + γ x) := by
  refine le_antisymm ?_ (ratio_le_running hγ hx le_rfl)
  refine csSup_le ((nonempty_Icc.mpr hx).image _) ?_
  rintro _ ⟨t, ht, rfl⟩
  exact hr ht.1 hx ht.2

/-- Doubling holds even if the quotient itself is not monotone. -/
theorem running_double (hγ : ∀ t ≥ 1, 0 ≤ γ t) (hm : MonotoneOn γ (Ici 1))
    (hx : 1 ≤ x) : running γ (2*x) ≤ 2 * running γ x := by
  have hx0 := zero_le_one.trans hx
  have h2x : 1 ≤ 2*x := hx.trans (by rw [two_mul]; exact le_add_of_nonneg_right hx0)
  refine csSup_le ((nonempty_Icc.mpr h2x).image _) ?_
  rintro _ ⟨t, ht, rfl⟩
  rcases le_total t x with h | h
  · rw [two_mul]
    exact (ratio_le_running hγ ht.1 h).trans (le_add_of_nonneg_right (running_pos hγ hx).le)
  · calc
      t / (1 + γ t) ≤ t / (1 + γ x) :=
        div_le_div_of_nonneg_left (zero_le_one.trans ht.1)
          (add_pos_of_pos_of_nonneg zero_lt_one (hγ x hx)) (add_le_add_right (hm hx ht.1 h) _)
      _ ≤ 2 * x / (1 + γ x) :=
        div_le_div_of_nonneg_right ht.2 (add_nonneg zero_le_one (hγ x hx))
      _ ≤ 2 * running γ x := by
        rw [mul_div_assoc]
        exact mul_le_mul_of_nonneg_left (ratio_le_running hγ hx le_rfl) zero_le_two

/-- Intermediate frequencies are charged to the total energy and the
dissipation using the actual damping `Γ`. -/
theorem le_running_mul (hγ : ∀ t ≥ 1, 0 ≤ γ t)
    {Γ : ℝ → ℝ} (hdom : ∀ t ≥ 1, γ t ≤ Γ t) (ht : 1 ≤ t) (htx : t ≤ x) :
    t ≤ running γ x * (1 + Γ t) := by
  have h := (div_le_iff₀ (add_pos_of_pos_of_nonneg zero_lt_one (hγ t ht))).mp
    (ratio_le_running hγ ht htx)
  exact h.trans (mul_le_mul_of_nonneg_left (add_le_add_right (hdom t ht) _)
    (running_pos hγ (ht.trans htx)).le)

end

end Damping.Osgood
