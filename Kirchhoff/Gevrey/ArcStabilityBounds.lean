module

public import Kirchhoff.Cascade.ShortArcs

@[expose] public section

/-!
# Difference of two errors on an active arc

Two trajectories in the same actual frequencies are compared with two
trajectories in the same ideal frequencies. The mixed difference of the
two cubic vector fields has the small frequency and background errors
multiplied by a difference of inputs. The active state is in the product
of two maximum norms, uniformly over all active index sets of size at most
three. No differentiability with respect to passive coordinates is used.
-/

noncomputable section

namespace Kirchhoff.Gevrey.ArcStability

open Set Modal Cascade.ShortArcs

variable {ι : Type*} [Fintype ι] {β H T t ε D P : ℝ} {ρ η : ι → ℝ}
  {f g : ℝ → State ι} {c d X Y : ℝ → ℝ}

/-- Restricted dynamics with the passive squared-position sum supplied as X. -/
structure Arc (β H T : ℝ) (ρ : ι → ℝ) (f : ℝ → State ι) (c X : ℝ → ℝ) : Prop where
  derives : ∀ t, HasDerivAt f (drift ρ (c t) (f t)) t
  coefficient : ∀ t ∈ Icc 0 T, c t = coeff β (f t) + X t
  rates : ∀ i, |ρ i| ≤ H
  state_le : ∀ t ∈ Icc 0 T, ‖f t‖ ≤ H
  coeff_le : ∀ t ∈ Icc 0 T, |c t| ≤ H

theorem card_bound (hn : Fintype.card ι ≤ 3) (β : ℝ) {u v : State ι}
    (hu : ‖u‖ ≤ H) (hv : ‖v‖ ≤ H) :
    |coeff β u - coeff β v| ≤ 6 * H * ‖u - v‖ := by
  have hH := (norm_nonneg _).trans hu
  have hc : (Fintype.card ι : ℝ) ≤ 3 := by exact_mod_cast hn
  refine (coeff_lipschitz β hu hv).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  linarith only [mul_le_mul_of_nonneg_right hc hH]

theorem Arc.diff (hf : Arc β H T ρ f c X) (hg : Arc β H T η g d Y)
    (hn : Fintype.card ι ≤ 3) (ht : t ∈ Icc 0 T) :
    |c t - d t| ≤ 6 * H * ‖f t - g t‖ + |X t - Y t| := by
  rw [hf.coefficient t ht, hg.coefficient t ht, add_sub_add_comm]
  exact (abs_add_le _ _).trans
    (add_le_add (card_bound hn β (hf.state_le t ht) (hg.state_le t ht)) le_rfl)

/-- Lipschitz growth and small-error coefficient for the mixed difference. -/
def slope (H : ℝ) : ℝ := H * (1 + H + 6 * H * H)
def remainder (H : ℝ) : ℝ := 1 + 4 * H + 13 * H ^ 2

theorem slope_nonneg (hH : 0 ≤ H) : 0 ≤ slope H := by unfold slope; positivity
theorem remainder_pos (hH : 0 ≤ H) : 0 < remainder H := by unfold remainder; positivity

private theorem abs_pair_sub {u v w z : ℝ} (hu : |u| ≤ H) (hv : |v| ≤ H)
    (huw : |u - w| ≤ ε) (hvz : |v - z| ≤ ε) (hwz : |w - z| ≤ P)
    (hd : |(u - v) - (w - z)| ≤ D) :
    |u ^ 2 - v ^ 2 - (w ^ 2 - z ^ 2)| ≤ 2 * H * D + 2 * ε * P := by
  have h1 : |u + v| ≤ 2*H := (abs_add_le _ _).trans (by linarith only [hu,hv])
  have h2 : |u + v - (w + z)| ≤ 2*ε := by
    rw [add_sub_add_comm]
    exact (abs_add_le _ _).trans (by linarith only [huw,hvz])
  rw [show u^2 - v^2 - (w^2 - z^2) = (u+v)*(u-v) - (w+z)*(w-z) by ring]
  exact mul_error h1 hwz h2 hd

theorem coeff_mixed (hn : Fintype.card ι ≤ 3) (β : ℝ) {u v w z : State ι}
    (hu : ‖u‖ ≤ H) (hv : ‖v‖ ≤ H) (huw : ‖u - w‖ ≤ ε) (hvz : ‖v - z‖ ≤ ε)
    (hwz : ‖w - z‖ ≤ P) :
    |coeff β u - coeff β v - (coeff β w - coeff β z)| ≤
      6 * H * ‖(u - v) - (w - z)‖ + 6 * ε * P := by
  have hH := (norm_nonneg _).trans hu
  have hε := (norm_nonneg _).trans huw
  have hP := (norm_nonneg _).trans hwz
  unfold coeff
  simp only [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
  have h (i : ι) :
      |u.1 i ^ 2 - v.1 i ^ 2 - (w.1 i ^ 2 - z.1 i ^ 2)| ≤
        2 * H * ‖(u-v)-(w-z)‖ + 2 * ε * P :=
    abs_pair_sub ((coords_le u i).1.trans hu) ((coords_le v i).1.trans hv)
      ((coords_le (u-w) i).1.trans huw) ((coords_le (v-z) i).1.trans hvz)
      ((coords_le (w-z) i).1.trans hwz) (coords_le ((u-v)-(w-z)) i).1
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum (fun i _ => h i)).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
  have hc : (Fintype.card ι : ℝ) ≤ 3 := by exact_mod_cast hn
  refine (mul_le_mul_of_nonneg_right hc (by positivity :
    0 ≤ 2 * H * ‖(u-v)-(w-z)‖ + 2 * ε * P)).trans ?_
  exact le_of_eq (by ring)

private theorem mixed_velocity {r s a b c d u v w z : ℝ}
    (hr : |r| ≤ H) (hrs : |r-s| ≤ ε) (ha : |a| ≤ H) (hc : |c| ≤ H)
    (hac : |a-c| ≤ (6*H+1)*ε) (hab : |a-b| ≤ P) (hcd : |c-d| ≤ P)
    (habcd : |a-b-(c-d)| ≤ 6*H*D + 7*ε*P)
    (hz : |z| ≤ H) (hvz : |v-z| ≤ ε) (hwz : |w-z| ≤ P)
    (hmix : |u-v-(w-z)| ≤ D) :
    |-r*a*u - -r*b*v - (-s*c*w - -s*d*z)| ≤
      slope H * D + remainder H * (ε*P) := by
  have hH := (abs_nonneg _).trans hr
  have hε := (abs_nonneg _).trans hrs
  have hP := (abs_nonneg _).trans hab
  have hD := (abs_nonneg _).trans hmix
  have hra : |r * a| ≤ H * H := (abs_mul ..).le.trans (mul_le_mul hr ha (abs_nonneg _) hH)
  have hrab : |r * (a-b)| ≤ H * P :=
    (abs_mul ..).le.trans (mul_le_mul hr hab (abs_nonneg _) hH)
  have h1 := mul_error hra hwz (mul_error hr hc hrs hac) hmix
  have h2 := mul_error hrab hz (mul_error hr hcd hrs habcd) hvz
  rw [show -r*a*u - -r*b*v - (-s*c*w - -s*d*z) =
      -((r*a*(u-v)-s*c*(w-z))+(r*(a-b)*v-s*(c-d)*z)) by ring, abs_neg]
  refine (abs_add_le _ _).trans ((add_le_add h1 h2).trans ?_)
  unfold slope remainder
  linarith only [show 0 ≤ H*D by positivity, show 0 ≤ ε*P by positivity]

/-- A mixed difference estimate for the full modal vector field. The factor P
bounds the difference between trials, and ε measures the error of each trial
against its own ideal comparison. -/
theorem drift_mixed {a b a' b' : ℝ} {u v w z : State ι}
    (hr : ∀ i, |ρ i| ≤ H) (hrs : ∀ i, |ρ i - η i| ≤ ε)
    (ha : |a| ≤ H) (ha' : |a'| ≤ H)
    (haa' : |a-a'| ≤ (6*H+1)*ε) (hab : |a-b| ≤ P) (ha'b' : |a'-b'| ≤ P)
    (hab' : |a-b-(a'-b')| ≤ 6*H*‖u-v-(w-z)‖ + 7*ε*P)
    (hz : ‖z‖ ≤ H) (hvz : ‖v-z‖ ≤ ε) (hwz : ‖w-z‖ ≤ P) :
    ‖drift ρ a u - drift ρ b v - (drift η a' w - drift η b' z)‖ ≤
      slope H * ‖u-v-(w-z)‖ + remainder H * (ε*P) := by
  have hH := (abs_nonneg _).trans ha
  have hε := (norm_nonneg _).trans hvz
  have hP := (abs_nonneg _).trans hab
  have hk := slope_nonneg hH
  have hℓ := remainder_pos hH
  apply state_le (by positivity)
  intro i
  constructor
  · change |ρ i*u.2 i - ρ i*v.2 i - (η i*w.2 i - η i*z.2 i)| ≤ _
    rw [← mul_sub, ← mul_sub]
    have h := mul_error (hr i) ((coords_le (w-z) i).2.trans hwz) (hrs i)
      (show |u.2 i - v.2 i - (w.2 i - z.2 i)| ≤ ‖u-v-(w-z)‖ from
        (coords_le (u-v-(w-z)) i).2)
    refine h.trans (add_le_add (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
      (le_mul_of_one_le_left (by positivity) ?_))
    · unfold slope
      exact le_mul_of_one_le_right hH (by linarith only [hH,sq_nonneg H])
    · unfold remainder
      exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (by positivity)) (by positivity)
  · exact mixed_velocity (hr i) (hrs i) ha ha' haa' hab ha'b' hab'
      ((coords_le z i).1.trans hz) ((coords_le (v-z) i).1.trans hvz)
      ((coords_le (w-z) i).1.trans hwz) (coords_le (u-v-(w-z)) i).1

/-- Reduction of coefficient errors to state errors. -/
theorem Arc.mixed {f₁ f₂ g₁ g₂ : ℝ → State ι} {c₁ c₂ d₁ d₂ X₁ X₂ : ℝ → ℝ}
    (hf₁ : Arc β H T ρ f₁ c₁ X₁) (hf₂ : Arc β H T ρ f₂ c₂ X₂)
    (hg₁ : Arc β H T η g₁ d₁ 0) (hg₂ : Arc β H T η g₂ d₂ 0)
    (hn : Fintype.card ι ≤ 3) (ht : t ∈ Icc 0 T) (hrs : ∀ i, |ρ i - η i| ≤ ε)
    (hc : |c₁ t - c₂ t| ≤ P) (hd : |d₁ t - d₂ t| ≤ P) (hg : ‖g₁ t - g₂ t‖ ≤ P)
    (h₁ : ‖f₁ t - g₁ t‖ ≤ ε) (h₂ : ‖f₂ t - g₂ t‖ ≤ ε)
    (hx₁ : |X₁ t| ≤ ε) (hx : |X₁ t - X₂ t| ≤ ε*P) :
    ‖drift ρ (c₁ t) (f₁ t) - drift ρ (c₂ t) (f₂ t) -
      (drift η (d₁ t) (g₁ t) - drift η (d₂ t) (g₂ t))‖ ≤
      slope H * ‖f₁ t - f₂ t - (g₁ t - g₂ t)‖ + remainder H * (ε*P) := by
  have hH := (norm_nonneg _).trans (hf₁.state_le t ht)
  refine drift_mixed hf₁.rates hrs (hf₁.coeff_le t ht) (hg₁.coeff_le t ht)
    ?_ hc hd ?_ (hg₂.state_le t ht) h₂ hg
  · refine (hf₁.diff hg₁ hn ht).trans ?_
    rw [Pi.zero_apply,sub_zero,add_mul,one_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left h₁ (by positivity)) hx₁
  · rw [hf₁.coefficient t ht, hf₂.coefficient t ht, hg₁.coefficient t ht,
      hg₂.coefficient t ht, Pi.zero_apply, add_zero, add_zero, add_sub_add_comm,
      add_sub_right_comm]
    refine (abs_add_le _ _).trans ((add_le_add
      (coeff_mixed hn β (hf₁.state_le t ht) (hf₂.state_le t ht) h₁ h₂ hg) hx).trans ?_)
    exact le_of_eq (by ring)

end Kirchhoff.Gevrey.ArcStability
