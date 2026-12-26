module

public import Kirchhoff.Gevrey.ArcStabilityBounds

@[expose] public section

/-!
# Uniform comparison of active trajectories with passive feedback

The input to the small-gain estimate for two trajectories is an estimate
on the passive square-sum differences in terms of any common bound on
the full coefficient difference. The conclusion controls that coefficient,
the trajectories, and their time derivatives. For the mixed difference
against two ideal active arcs, the same quantities carry an additional
small factor.
-/

noncomputable section

namespace Kirchhoff.Gevrey.ArcStability

open Set Modal Cascade.ShortArcs

variable {ι : Type*} [Fintype ι] {β H T t ε D P : ℝ} {ρ η : ι → ℝ}
  {f g : ℝ → State ι} {c d X Y : ℝ → ℝ}

def gain (H T : ℝ) : ℝ :=
  1 + (1 + 6 * H) * |gronwallBound H (slope H) ((1 + H + H) * H) T|

def major (H T : ℝ) : ℝ := gain H T * (2 + 4 * gain H T)

def mixed (H T : ℝ) : ℝ := 1 + |gronwallBound 1 (slope H) (remainder H) T|

def speed (H : ℝ) : ℝ := H * (1 + H) + (1 + H + H) * H

def cost (H T : ℝ) : ℝ :=
  (1 + speed H + mixed H T + (slope H * mixed H T + remainder H)) * major H T

theorem gain_one (hH : 0 ≤ H) (T : ℝ) : 1 ≤ gain H T := by
  unfold gain
  exact le_add_of_nonneg_right (by positivity)

theorem major_one (hH : 0 ≤ H) (T : ℝ) : 1 ≤ major H T := by
  have h := gain_one hH T
  exact one_le_mul_of_one_le_of_one_le h (by linarith)

theorem mixed_one (H T : ℝ) : 1 ≤ mixed H T := le_add_of_nonneg_right (abs_nonneg _)

theorem speed_nonneg (hH : 0 ≤ H) : 0 ≤ speed H := by unfold speed; positivity

theorem cost_one (hH : 0 ≤ H) (T : ℝ) : 1 ≤ cost H T := by
  have hp := speed_nonneg hH
  have hm := mixed_one H T
  have ha := slope_nonneg hH
  have hr := remainder_pos hH
  exact one_le_mul_of_one_le_of_one_le
    (by linarith only [hp,hm,hr,mul_nonneg ha (zero_le_one.trans hm)]) (major_one hH T)

theorem Arc.compare (hf : Arc β H T ρ f c X) (hg : Arc β H T ρ g d Y)
    (hn : Fintype.card ι ≤ 3) (hH : 0 ≤ H) (hP : 0 ≤ P)
    (hi : ‖f 0 - g 0‖ ≤ H * P) (hb : ∀ s ∈ Icc 0 T, |X s - Y s| ≤ P)
    (ht : t ∈ Icc 0 T) :
    ‖f t - g t‖ ≤ gain H T * P ∧ |c t - d t| ≤ gain H T * P := by
  have hcd (s : ℝ) (hs : s ∈ Icc 0 T) : |c s - d s| ≤ 6 * H * ‖f s - g s‖ + P :=
    (hf.diff hg hn hs).trans (add_le_add le_rfl (hb s hs))
  have h := system_comparison (f := f) (g := g) (η := ρ) (c := c) (d := d) hH
    (show 0 ≤ 6 * H by positivity) hP hf.rates (fun i => by simpa using hP)
    hf.derives hg.derives hf.coeff_le hg.coeff_le hcd hg.state_le hi ht
  rw [show (1+H+H)*P*H = ((1+H+H)*H)*P by ring, gronwall_factor] at h
  let B := gronwallBound H (slope H) ((1 + H + H)*H) T
  have h' : ‖f t - g t‖ ≤ |B| * P :=
    h.trans (mul_le_mul_of_nonneg_right (le_abs_self B) hP)
  change _ ≤ (1+(1+6*H)*|B|)*P ∧ _ ≤ (1+(1+6*H)*|B|)*P
  constructor
  · linarith only [h',hP,show 0 ≤ 6*H*|B| * P by positivity]
  · refine (hcd t ht).trans ?_
    linarith only [mul_le_mul_of_nonneg_left h' (by positivity : 0 ≤ 6*H),
      show 0 ≤ |B| * P by positivity]

theorem Arc.speed_bound (hf : Arc β H T ρ f c X) (hg : Arc β H T ρ g d Y)
    (hH : 0 ≤ H) (ht : t ∈ Icc 0 T)
    (hd : ‖f t - g t‖ ≤ P) (hc : |c t - d t| ≤ P) :
    ‖drift ρ (c t) (f t) - drift ρ (d t) (g t)‖ ≤ speed H * P := by
  have hP := (norm_nonneg _).trans hd
  have h := drift_bound (z := f t) (η := ρ) hH le_rfl (L := 0) hP hf.rates
    (fun i => by simpa using hP) (hf.coeff_le t ht) (hg.coeff_le t ht)
    (by simpa using hc) (hg.state_le t ht)
  simp only [zero_mul, add_zero] at h
  exact h.trans (by unfold speed; linarith only
    [mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ H*(1+H))])

/-- The Duhamel estimate is accepted for every proposed bound on the
coefficient difference. The same bound can be used for every passive mode. -/
def Feedback (T ε D : ℝ) (c d X Y : ℝ → ℝ) : Prop :=
  ∀ M : ℝ, 0 ≤ M → (∀ t ∈ Icc 0 T, |c t - d t| ≤ M) →
    ∀ t ∈ Icc 0 T, |X t - Y t| ≤ ε * (D + M)

theorem feedback_of_bound {C A B : ℝ} (ha : C*A ≤ ε*D) (hb : C*B ≤ ε)
    (h : ∀ M : ℝ, 0 ≤ M → (∀ t ∈ Icc 0 T, |c t - d t| ≤ M) →
      ∀ t ∈ Icc 0 T, |X t - Y t| ≤ C*(A+B*M)) :
    Feedback T ε D c d X Y := by
  intro M hM hc t ht
  exact (h _ hM hc _ ht).trans (by linarith only [ha,mul_le_mul_of_nonneg_right hb hM])

/-- Close the feedback loop by taking a supremum over the common time interval.
Only boundedness of the two coefficients is needed. -/
theorem Arc.feedback (hf : Arc β H T ρ f c X) (hg : Arc β H T ρ g d Y)
    (hn : Fintype.card ι ≤ 3) (hH : 0 ≤ H) (hT : 0 ≤ T) (hD : 0 ≤ D)
    (hε : 0 ≤ ε) (hε₁ : ε ≤ 1) (hsmall : 2 * gain H T * ε ≤ 1)
    (hi : ‖f 0 - g 0‖ ≤ H * D) (hfb : Feedback T ε D c d X Y) :
    ∀ t ∈ Icc 0 T, ‖f t - g t‖ ≤ major H T * D ∧ |c t - d t| ≤ major H T * D ∧
      |X t - Y t| ≤ ε * (major H T * D) := by
  let S := (fun t => |c t - d t|) '' Icc 0 T
  let M := sSup S
  have he : S.Nonempty := ⟨_, 0, ⟨le_rfl,hT⟩, rfl⟩
  have hb : BddAbove S := by
    refine ⟨H + H, ?_⟩
    rintro _ ⟨t,ht,rfl⟩
    exact (abs_sub _ _).trans (add_le_add (hf.coeff_le t ht) (hg.coeff_le t ht))
  have hc (t : ℝ) (ht : t ∈ Icc 0 T) : |c t - d t| ≤ M :=
    le_csSup hb ⟨t,ht,rfl⟩
  have hM : 0 ≤ M := (abs_nonneg _).trans (hc 0 ⟨le_rfl,hT⟩)
  have hx := hfb M hM hc
  have hbase : D ≤ D + ε * (D + M) := le_add_of_nonneg_right (by positivity)
  have hu {s : ℝ} := hf.compare (t := s) hg hn hH (hD.trans hbase)
    (hi.trans (mul_le_mul_of_nonneg_left hbase hH))
    (fun s hs => (hx s hs).trans (le_add_of_nonneg_left hD))
  have hsup : M ≤ gain H T * (D + ε * (D + M)) := by
    refine csSup_le he ?_
    rintro _ ⟨t,ht,rfl⟩
    exact (hu ht).2
  have hG := gain_one hH T
  have hG₀ := zero_le_one.trans hG
  have hsup' : M ≤ 4 * gain H T * D := by
    linarith only [hsup,mul_le_mul_of_nonneg_right hsmall hM,
      mul_le_mul_of_nonneg_right hε₁ (mul_nonneg hG₀ hD)]
  have hM' : D + M ≤ major H T * D := by
    have hb' : (2 + 4 * gain H T) * D ≤ major H T * D :=
      mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (by positivity) hG) hD
    linarith only [hsup', hb', hD]
  have hclose : gain H T * (D + ε * (D + M)) ≤ major H T * D := by
    rw [major,mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hG₀
    linarith only [hsup',mul_le_mul_of_nonneg_right hε₁ (add_nonneg hD hM)]
  intro t ht
  exact ⟨(hu ht).1.trans hclose, (hu ht).2.trans hclose,
    (hx _ ht).trans (mul_le_mul_of_nonneg_left hM' hε)⟩

/-- All estimates at the same time in the common interval. K is independent
of the two trajectories, their derivatives, and the cutoff. -/
structure Comparison (K ε D : ℝ) (ρ η : ι → ℝ) (f₁ f₂ g₁ g₂ : State ι)
    (c₁ c₂ d₁ d₂ X₁ X₂ : ℝ) : Prop where
  state : ‖f₁ - f₂‖ ≤ K * D
  ideal : ‖g₁ - g₂‖ ≤ K * D
  coefficient : |c₁ - c₂| ≤ K * D
  ideal_coeff : |d₁ - d₂| ≤ K * D
  passive : |X₁ - X₂| ≤ K * ε * D
  actual_drift : ‖drift ρ c₁ f₁ - drift ρ c₂ f₂‖ ≤ K * D
  ideal_drift : ‖drift η d₁ g₁ - drift η d₂ g₂‖ ≤ K * D
  double : ‖f₁ - f₂ - (g₁ - g₂)‖ ≤ K * ε * D
  double_drift : ‖drift ρ c₁ f₁ - drift ρ c₂ f₂ - (drift η d₁ g₁ - drift η d₂ g₂)‖ ≤
    K * ε * D

private theorem mixed_gronwall {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {u du : ℝ → V} (hH : 0 ≤ H) (hP : 0 ≤ P)
    (h0 : ‖u 0‖ ≤ P) (hu : ∀ s, HasDerivAt u (du s) s)
    (hd : ∀ s ∈ Icc 0 T, ‖du s‖ ≤ slope H * ‖u s‖ + remainder H * P)
    (ht : t ∈ Icc 0 T) :
    ‖u t‖ ≤ mixed H T * P ∧ ‖du t‖ ≤ (slope H * mixed H T + remainder H) * P := by
  have hk := slope_nonneg hH
  have hr := remainder_pos hH
  have hg := norm_le_gronwallBound_of_norm_deriv_right_le
    (HasDerivAt.continuousOn fun s _ => hu s) (fun s _ => (hu s).hasDerivWithinAt)
    h0 (fun s hs => hd s (Ico_subset_Icc_self hs)) t ht
  rw [sub_zero] at hg
  have h := hg.trans (gronwallBound_mono hP (mul_nonneg hr.le hP) hk ht.2)
  have hfac := gronwall_factor 1 (slope H) (remainder H) T P
  rw [one_mul] at hfac
  rw [hfac] at h
  have h' : ‖u t‖ ≤ mixed H T * P := h.trans
    (mul_le_mul_of_nonneg_right ((le_abs_self _).trans (le_add_of_nonneg_left zero_le_one)) hP)
  refine ⟨h', (hd t ht).trans ?_⟩
  rw [add_mul,mul_assoc]
  exact add_le_add (mul_le_mul_of_nonneg_left h' hk) le_rfl

private theorem controls (hH : 0 ≤ H) (T : ℝ) :
    major H T ≤ cost H T ∧ speed H * major H T ≤ cost H T ∧
      mixed H T * major H T ≤ cost H T ∧
      (slope H * mixed H T + remainder H) * major H T ≤ cost H T := by
  have h1 := speed_nonneg hH
  have h2 := zero_le_one.trans (mixed_one H T)
  have h3 := add_nonneg (mul_nonneg (slope_nonneg hH) h2) (remainder_pos hH).le
  have hM := zero_le_one.trans (major_one hH T)
  unfold cost
  refine ⟨le_mul_of_one_le_left hM ?_,mul_le_mul_of_nonneg_right ?_ hM,
    mul_le_mul_of_nonneg_right ?_ hM,mul_le_mul_of_nonneg_right ?_ hM⟩ <;>
    linarith only [h1,h2,h3]

/-- Uniform estimates for two actual arcs against their own ideal trajectories.
The hypotheses need only a small common tolerance ε for the individual
errors and for the coefficients of the feedback inequality. The bounds on
the mixed errors are linear in the size D of the trial difference. -/
theorem pair_stability {f₁ f₂ g₁ g₂ : ℝ → State ι} {c₁ c₂ d₁ d₂ X₁ X₂ : ℝ → ℝ}
    (hf₁ : Arc β H T ρ f₁ c₁ X₁) (hf₂ : Arc β H T ρ f₂ c₂ X₂)
    (hg₁ : Arc β H T η g₁ d₁ 0) (hg₂ : Arc β H T η g₂ d₂ 0)
    (hn : Fintype.card ι ≤ 3) (hH : 1 ≤ H) (hT : 0 ≤ T) (hD : 0 ≤ D)
    (hε : 0 ≤ ε) (hε₁ : ε ≤ 1) (hsmall : 2 * gain H T * ε ≤ 1)
    (hrs : ∀ i, |ρ i - η i| ≤ ε)
    (hi : ‖f₁ 0 - f₂ 0‖ ≤ H * D)
    (hi' : ‖f₁ 0 - f₂ 0 - (g₁ 0 - g₂ 0)‖ ≤ ε * D)
    (h₁ : ∀ s ∈ Icc 0 T, ‖f₁ s - g₁ s‖ ≤ ε)
    (h₂ : ∀ s ∈ Icc 0 T, ‖f₂ s - g₂ s‖ ≤ ε)
    (hx₁ : ∀ s ∈ Icc 0 T, |X₁ s| ≤ ε)
    (hfb : Feedback T ε D c₁ c₂ X₁ X₂) (ht : t ∈ Icc 0 T) :
    Comparison (cost H T) ε D ρ η (f₁ t) (f₂ t) (g₁ t) (g₂ t)
      (c₁ t) (c₂ t) (d₁ t) (d₂ t) (X₁ t) (X₂ t) := by
  have hH₀ := zero_le_one.trans hH
  have hG := zero_le_one.trans (gain_one hH₀ T)
  have hM := major_one hH₀ T
  have h := hf₁.feedback hf₂ hn hH₀ hT hD hε hε₁ hsmall hi hfb
  have hi₀ : ‖g₁ 0 - g₂ 0‖ ≤ H * (2*D) := by
    rw [show g₁ 0 - g₂ 0 =
      (f₁ 0 - f₂ 0) - (f₁ 0 - f₂ 0 - (g₁ 0 - g₂ 0)) from (sub_sub_cancel ..).symm]
    refine (norm_sub_le ..).trans ((add_le_add hi hi').trans ?_)
    linarith only [mul_le_mul_of_nonneg_right (hε₁.trans hH) hD]
  have hh : gain H T * (2*D) ≤ major H T * D := by
    unfold major
    linarith only [show 0 ≤ (gain H T)^2 * D by positivity]
  have hg (s : ℝ) (hs : s ∈ Icc 0 T) :
      ‖g₁ s - g₂ s‖ ≤ major H T * D ∧ |d₁ s - d₂ s| ≤ major H T * D := by
    obtain ⟨h1,h2⟩ := hg₁.compare hg₂ hn hH₀ (by positivity) hi₀
      (fun _ _ => by simp [hD]) hs
    exact ⟨h1.trans hh, h2.trans hh⟩
  let u (s : ℝ) := (f₁ s - f₂ s) - (g₁ s - g₂ s)
  let du (s : ℝ) := drift ρ (c₁ s) (f₁ s) - drift ρ (c₂ s) (f₂ s) -
      (drift η (d₁ s) (g₁ s) - drift η (d₂ s) (g₂ s))
  have hu (s : ℝ) : HasDerivAt u (du s) s :=
    ((hf₁.derives s).sub (hf₂.derives s)).sub ((hg₁.derives s).sub (hg₂.derives s))
  have hd (s : ℝ) (hs : s ∈ Icc 0 T) :
      ‖du s‖ ≤ slope H * ‖u s‖ + remainder H * (ε*(major H T*D)) :=
    hf₁.mixed hf₂ hg₁ hg₂ hn hs hrs (h s hs).2.1 (hg s hs).2 (hg s hs).1
      (h₁ s hs) (h₂ s hs) (hx₁ s hs) (h s hs).2.2
  have hzero : ‖u 0‖ ≤ ε*(major H T*D) := hi'.trans
    (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hD hM) hε)
  obtain ⟨hmix,hder⟩ := mixed_gronwall hH₀ (by positivity) hzero hu hd ht
  obtain ⟨ha,hb,hc,hd'⟩ := controls hH₀ T
  have hap := mul_le_mul_of_nonneg_right ha hD
  have hbp : speed H * (major H T * D) ≤ cost H T * D := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hb hD
  obtain ⟨hf,hc₁,hX⟩ := h t ht
  obtain ⟨hg₀,hd₁⟩ := hg t ht
  exact ⟨hf.trans hap, hg₀.trans hap, hc₁.trans hap, hd₁.trans hap,
    hX.trans (by linarith only [mul_le_mul_of_nonneg_left hap hε]),
    (hf₁.speed_bound hf₂ hH₀ ht hf hc₁).trans hbp,
    (hg₁.speed_bound hg₂ hH₀ ht hg₀ hd₁).trans hbp,
    hmix.trans (by linarith only [mul_le_mul_of_nonneg_right hc (mul_nonneg hε hD)]),
    hder.trans (by linarith only [mul_le_mul_of_nonneg_right hd' (mul_nonneg hε hD)])⟩

end Kirchhoff.Gevrey.ArcStability
