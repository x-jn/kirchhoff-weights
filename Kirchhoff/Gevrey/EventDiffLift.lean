module

public import Kirchhoff.Gevrey.EventDiff

@[expose] public section

/-!
# Two-input estimate for the positive velocity on a section

The passive positions and velocities enter the section map through two
squared sums. The mixed estimate compares the changes in the lifted
active states with and without those two sums.
-/

noncomputable section

namespace Kirchhoff.Gevrey.EventDiff

open Set Finset Kirchhoff.Modal Kirchhoff.Cascade.ShortArcs

variable {β E D m ε L B C : ℝ}

def rootError (L B C m : ℝ) := (C + L / m * (2 * (B / m))) / m

theorem rootError_nonneg (hL : 0 ≤ L) (hB : 0 ≤ B) (hC : 0 ≤ C) (hm : 0 < m) :
    0 ≤ rootError L B C m := by
  unfold rootError
  positivity

theorem sqrt_lipschitz {x y : ℝ} (hm : 0 < m) (hx : m ^ 2 ≤ x) (hy : 0 ≤ y)
    (hd : |x - y| ≤ L * D) :
    |Real.sqrt x - Real.sqrt y| ≤ L / m * D := by
  have hx' := (sq_nonneg _).trans hx
  have hv := (Real.le_sqrt hm.le hx').mpr hx
  rw [div_mul_eq_mul_div, le_div_iff₀ hm]
  calc
    _ ≤ |Real.sqrt x - Real.sqrt y| * (Real.sqrt x + Real.sqrt y) :=
      mul_le_mul_of_nonneg_left (hv.trans (le_add_of_nonneg_right
        (Real.sqrt_nonneg _))) (abs_nonneg _)
    _ = |x - y| := by
      rw [← abs_of_nonneg (show 0 ≤ Real.sqrt x + Real.sqrt y by positivity),
        ← abs_mul, mul_comm, ← sq_sub_sq, Real.sq_sqrt hx', Real.sq_sqrt hy]
    _ ≤ _ := hd

/-- Compare differences of the positive square root by subtracting
two identities for differences of squares. No division by D is used. -/
theorem sqrt_mixed {x y X Y : ℝ}
    (hm : 0 < m) (hx : m ^ 2 ≤ x) (hy : m ^ 2 ≤ y)
    (he : B * ε ≤ m ^ 2 / 2)
    (hd : |x - y| ≤ L * D)
    (hX : |X - x| ≤ B * ε) (hY : |Y - y| ≤ B * ε)
    (hfix : |(X - x) - (Y - y)| ≤ C * ε * D) :
    |(Real.sqrt X - Real.sqrt Y) - (Real.sqrt x - Real.sqrt y)| ≤
      rootError L B C m * ε * D := by
  have hx' := (sq_nonneg _).trans hx
  have hy' := (sq_nonneg _).trans hy
  obtain ⟨h₁, h₁'⟩ := Mark.velocity_perturbation hm hx he hX
  obtain ⟨h₂, h₂'⟩ := Mark.velocity_perturbation hm hy he hY
  have hX' := (Real.sqrt_pos.mp ((half_pos hm).trans h₁)).le
  have hY' := (Real.sqrt_pos.mp ((half_pos hm).trans h₂)).le
  have hsum : m ≤ Real.sqrt X + Real.sqrt Y := by linarith
  have hchange : |(Real.sqrt X - Real.sqrt x) + (Real.sqrt Y - Real.sqrt y)| ≤
      2 * (B / m) * ε :=
    (abs_add_le ..).trans ((add_le_add h₁' h₂').trans_eq (by ring))
  have h₀ := sqrt_lipschitz hm hx hy' hd
  have hid :
      ((Real.sqrt X - Real.sqrt Y) - (Real.sqrt x - Real.sqrt y)) *
        (Real.sqrt X + Real.sqrt Y) =
      ((X - x) - (Y - y)) - (Real.sqrt x - Real.sqrt y) *
        ((Real.sqrt X - Real.sqrt x) + (Real.sqrt Y - Real.sqrt y)) := by
    linear_combination
      Real.sq_sqrt hX' - Real.sq_sqrt hY' - Real.sq_sqrt hx' + Real.sq_sqrt hy'
  rw [rootError, div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hm]
  apply le_trans (mul_le_mul_of_nonneg_left hsum (abs_nonneg _))
  rw [← abs_of_nonneg (hm.le.trans hsum), ← abs_mul, hid]
  apply (abs_sub _ _).trans
  rw [abs_mul]
  exact (add_le_add hfix (mul_le_mul h₀ hchange (abs_nonneg _) ((abs_nonneg _).trans h₀))).trans_eq
    (by ring)

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Holding the two squared sums X and V fixed at the section changes
the available potential and kinetic energies with negative offsets. -/
def lift (β E : ℝ) (r : ι) (x : Mark.Chart ι) (X V : ℝ) : State ι :=
  Mark.restore β E (-X) (-V) r x

def pos2 (r : ι) (x : Mark.Chart ι) : ℝ := ∑ i ∈ univ.erase r, (x i).1 ^ 2

def vel2 (r : ι) (x : Mark.Chart ι) : ℝ := ∑ i ∈ univ.erase r, (x i).2 ^ 2

theorem active_margin (β E : ℝ) (r : ι) (x : Mark.Chart ι) :
    Mark.margin β E 0 0 r x = E - vel2 r x - β * pos2 r x - pos2 r x ^ 2 / 2 := by
  simp [Mark.margin, pos2, vel2]

theorem passive_margin (β E : ℝ) (r : ι) (x : Mark.Chart ι) (X V : ℝ) :
    Mark.margin β E (-X) (-V) r x - Mark.margin β E 0 0 r x =
      -V - (β + pos2 r x + X/2)*X := by
  simp only [Mark.margin, pos2]
  ring

variable {r : ι} {x y : Mark.Chart ι} {X V Y W : ℝ}

theorem pos2_bounds (hβ : 0 ≤ β) (hx : 0 ≤ Mark.margin β E 0 0 r x) :
    pos2 r x ∈ Icc 0 (E+1) := by
  rw [active_margin] at hx
  have hp : 0 ≤ pos2 r x := sum_nonneg (fun _ _ => sq_nonneg _)
  have hv : 0 ≤ vel2 r x := sum_nonneg (fun _ _ => sq_nonneg _)
  exact ⟨hp, by linarith [mul_nonneg hβ hp, sq_nonneg (pos2 r x - 1)]⟩

theorem coord_bound (hβ : 0 ≤ β) (hx : 0 ≤ Mark.margin β E 0 0 r x)
    (i : ι) (hi : i ≠ r) : |(x i).1| ≤ E + 2 ∧ |(x i).2| ≤ E + 2 := by
  have h := norm_energy_bound hβ (ideal_energy hx).le
  have hz := coords_le (Mark.restore β E 0 0 r x) i
  simpa only [Mark.restore, hi, ↓reduceIte] using And.intro (hz.1.trans h) (hz.2.trans h)

def coordFactor (E : ℝ) : ℝ := 6 * (E+2)
def marginFactor (β E : ℝ) : ℝ := (β + E + 2) * coordFactor E
def oppositeFactor (β E : ℝ) : ℝ := β + E + 4 + coordFactor E
def liftError (β E m : ℝ) : ℝ :=
  rootError (marginFactor β E) (β + E + 3) (oppositeFactor β E) m
def liftFactor (β E m : ℝ) : ℝ :=
  1 + marginFactor β E / m + liftError β E m

theorem coordFactor_nonneg (hE : 0 ≤ E) : 0 ≤ coordFactor E := by
  unfold coordFactor
  positivity

theorem marginFactor_nonneg (hβ : 0 ≤ β) (hE : 0 ≤ E) : 0 ≤ marginFactor β E := by
  unfold marginFactor coordFactor
  positivity

theorem liftError_nonneg (hβ : 0 ≤ β) (hE : 0 ≤ E) (hm : 0 < m) :
    0 ≤ liftError β E m :=
  rootError_nonneg (marginFactor_nonneg hβ hE) (by positivity)
    (by unfold oppositeFactor coordFactor; positivity) hm

theorem liftFactor_le (hβ : 0 ≤ β) (hE : 0 ≤ E) (hm : 0 < m) :
    1 ≤ liftFactor β E m := by
  unfold liftFactor
  exact le_add_of_le_of_nonneg
    (le_add_of_nonneg_right (div_nonneg (marginFactor_nonneg hβ hE) hm.le))
    (liftError_nonneg hβ hE hm)

private theorem sq_sum {f g : ι → ℝ}
    (hc : Fintype.card ι ≤ 3) (hE : 0 ≤ E) (hD : 0 ≤ D)
    (hf : ∀ i, i ≠ r → |f i| ≤ E + 2) (hg : ∀ i, i ≠ r → |g i| ≤ E + 2)
    (hd : ∀ i, i ≠ r → |f i - g i| ≤ D) :
    |(∑ i ∈ univ.erase r, f i ^ 2) - ∑ i ∈ univ.erase r, g i ^ 2| ≤
      coordFactor E * D := by
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have hi (i : ι) (hi : i ∈ univ.erase r) :
      |f i ^ 2 - g i ^ 2| ≤ (2 * (E+2))*D := by
    have hn := (mem_erase.mp hi).1
    rw [sq_sub_sq, abs_mul]
    exact mul_le_mul ((abs_add_le _ _).trans (by linarith only [hf i hn,hg i hn]))
      (hd i hn) (abs_nonneg _) (by positivity)
  refine (sum_le_sum hi).trans ?_
  rw [sum_const, nsmul_eq_mul]
  have hp : ((univ.erase r).card : ℝ) ≤ 3 := by
    exact_mod_cast ((card_le_univ _).trans hc)
  exact (mul_le_mul_of_nonneg_right hp (by positivity : 0 ≤ 2*(E+2)*D)).trans_eq
    (by unfold coordFactor; ring)

theorem ideal_margins (hc : Fintype.card ι ≤ 3)
    (hβ : 0 ≤ β) (hE : 0 ≤ E) (hD : 0 ≤ D)
    (hx : 0 ≤ Mark.margin β E 0 0 r x)
    (hy : 0 ≤ Mark.margin β E 0 0 r y)
    (hd : ∀ i, i ≠ r → ‖x i - y i‖ ≤ D) :
    |pos2 r x - pos2 r y| ≤ coordFactor E * D ∧
    |Mark.margin β E 0 0 r x - Mark.margin β E 0 0 r y| ≤ marginFactor β E * D := by
  have hcoord (i : ι) (hi : i ≠ r) : |(x i).1 - (y i).1| ≤ D ∧ |(x i).2 - (y i).2| ≤ D := by
    simpa only [Prod.norm_def, Real.norm_eq_abs, Prod.fst_sub, Prod.snd_sub, max_le_iff]
      using hd i hi
  have hX : |pos2 r x - pos2 r y| ≤ coordFactor E * D :=
    sq_sum (f := fun i => (x i).1) (g := fun i => (y i).1) hc hE hD
      (fun i hi => (coord_bound hβ hx i hi).1) (fun i hi => (coord_bound hβ hy i hi).1)
      (fun i hi => (hcoord i hi).1)
  have hV : |vel2 r x - vel2 r y| ≤ coordFactor E * D :=
    sq_sum (f := fun i => (x i).2) (g := fun i => (y i).2) hc hE hD
      (fun i hi => (coord_bound hβ hx i hi).2) (fun i hi => (coord_bound hβ hy i hi).2)
      (fun i hi => (hcoord i hi).2)
  have hW : |β + (pos2 r x + pos2 r y)/2| ≤ β+E+1 := by
    rw [abs_le]
    have hp := pos2_bounds hβ hx
    have hq := pos2_bounds hβ hy
    constructor <;> linarith [hp.1,hp.2,hq.1,hq.2]
  refine ⟨hX, ?_⟩
  rw [show Mark.margin β E 0 0 r x - Mark.margin β E 0 0 r y =
    -(vel2 r x - vel2 r y) - (β + (pos2 r x + pos2 r y)/2)*(pos2 r x - pos2 r y)
    by rw [active_margin,active_margin]; ring]
  apply (abs_sub _ _).trans
  rw [abs_neg, abs_mul]
  exact (add_le_add hV (mul_le_mul hW hX (abs_nonneg _) (by positivity))).trans_eq
    (by unfold marginFactor; ring)

private theorem passive_coeff (hβ : 0 ≤ β) (hE : 0 ≤ E)
    (hx : 0 ≤ Mark.margin β E 0 0 r x) (hX : |X| ≤ ε) (he : ε ≤ 1) :
    |β + pos2 r x + X / 2| ≤ β + E + 2 := by
  have hp := pos2_bounds hβ hx
  rw [abs_le]
  constructor <;> linarith [hp.1, hp.2, abs_le.mp hX]

theorem passive_small (hβ : 0 ≤ β) (hE : 0 ≤ E)
    (hx : 0 ≤ Mark.margin β E 0 0 r x) (hX : |X| ≤ ε) (hV : |V| ≤ ε)
    (he : ε ≤ 1) :
    |Mark.margin β E (-X) (-V) r x - Mark.margin β E 0 0 r x| ≤ (β + E + 3)*ε := by
  rw [passive_margin]
  apply (abs_sub _ _).trans
  rw [abs_neg, abs_mul]
  exact (add_le_add hV (mul_le_mul (passive_coeff hβ hE hx hX he) hX
    (abs_nonneg _) (by positivity))).trans_eq (by ring)

theorem passive_mixed (hβ : 0 ≤ β) (hE : 0 ≤ E) (hD : 0 ≤ D)
    (hx : 0 ≤ Mark.margin β E 0 0 r x)
    (hp : |pos2 r x - pos2 r y| ≤ coordFactor E * D)
    (hX : |X| ≤ ε) (hY : |Y| ≤ ε) (he : ε ≤ 1)
    (hXY : |X - Y| ≤ ε*D) (hVW : |V - W| ≤ ε*D) :
    |(Mark.margin β E (-X) (-V) r x - Mark.margin β E 0 0 r x) -
      (Mark.margin β E (-Y) (-W) r y - Mark.margin β E 0 0 r y)| ≤
        oppositeFactor β E * ε * D := by
  have he' := mul_le_mul_of_nonneg_right he hD
  have hq : |(β + pos2 r x + X/2) - (β + pos2 r y + Y/2)| ≤ (coordFactor E+1)*D := by
    rw [add_sub_add_comm, add_sub_add_left_eq_sub, ← sub_div]
    apply (abs_add_le _ _).trans
    rw [abs_div, abs_of_pos (show (0:ℝ)<2 by norm_num)]
    linarith only [hD, hp, hXY, he']
  rw [passive_margin, passive_margin, sub_sub_sub_comm,
    show -V - -W = -(V-W) by ring]
  apply (abs_sub _ _).trans
  rw [abs_neg]
  exact (add_le_add hVW (mul_error (passive_coeff hβ hE hx hX he) hY hq hXY)).trans_eq
    (by unfold oppositeFactor; ring)

/-- Difference estimate with one common chart omitting the same index.
Ideal and actual lifts use the same stored active coordinates. -/
theorem lift_diff (hc : Fintype.card ι ≤ 3) (hβ : 0 ≤ β) (hE : 0 ≤ E)
    (hm : 0 < m) (hD : 0 ≤ D) (he : ε ≤ 1) (hsmall : (β+E+3)*ε ≤ m^2/2)
    (hx : m^2 ≤ Mark.margin β E 0 0 r x)
    (hy : m^2 ≤ Mark.margin β E 0 0 r y)
    (hd : ∀ i, i ≠ r → ‖x i - y i‖ ≤ D)
    (hX : |X| ≤ ε) (hV : |V| ≤ ε) (hY : |Y| ≤ ε) (hW : |W| ≤ ε)
    (hXY : |X - Y| ≤ ε*D) (hVW : |V - W| ≤ ε*D) :
    ‖lift β E r x X V - lift β E r y Y W‖ ≤ liftFactor β E m * D ∧
    ‖(lift β E r x X V - lift β E r y Y W) -
      (Mark.restore β E 0 0 r x - Mark.restore β E 0 0 r y)‖ ≤ liftError β E m * ε * D ∧
    ‖Mark.restore β E 0 0 r x - Mark.restore β E 0 0 r y‖ ≤ liftFactor β E m * D := by
  have h₁ := (sq_nonneg m).trans hx
  have h₂ := (sq_nonneg m).trans hy
  obtain ⟨hp,hd₀⟩ := ideal_margins hc hβ hE hD h₁ h₂ hd
  have hpd := passive_mixed hβ hE hD h₁ hp hX hY he hXY hVW
  have hx' := passive_small hβ hE h₁ hX hV he
  have hy' := passive_small hβ hE h₂ hY hW he
  have hvel := sqrt_mixed hm hx hy hsmall hd₀ hx' hy' hpd
  have hvel₀ := sqrt_lipschitz hm hx h₂ hd₀
  have he0 := (abs_nonneg _).trans hX
  have hr := liftError_nonneg hβ hE hm
  have hr₀ := marginFactor_nonneg hβ hE
  have hfac : D ≤ (1 + marginFactor β E / m) * D :=
    le_mul_of_one_le_left hD (le_add_of_nonneg_right (div_nonneg hr₀ hm.le))
  have hfac' : 0 ≤ liftError β E m * ε * D := by positivity
  have hmix : ‖(lift β E r x X V - lift β E r y Y W) -
      (Mark.restore β E 0 0 r x - Mark.restore β E 0 0 r y)‖ ≤
      liftError β E m * ε * D := by
    apply state_le hfac'
    intro i
    by_cases hi : i = r
    · subst i
      simpa only [lift, Mark.restore, Prod.fst_sub, Prod.snd_sub, Pi.sub_apply, ↓reduceIte,
        sub_self, abs_zero, true_and, hfac'] using! hvel
    · simp [lift, Mark.restore, hi, hfac']
  have hbase : ‖Mark.restore β E 0 0 r x - Mark.restore β E 0 0 r y‖ ≤
      (1 + marginFactor β E / m) * D := by
    have h₃ := hD.trans hfac
    apply state_le h₃
    intro i
    by_cases hi : i = r
    · subst i
      have hq := hvel₀.trans (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_left zero_le_one) hD)
      simpa only [Mark.restore, Prod.fst_sub, Prod.snd_sub, Pi.sub_apply, ↓reduceIte,
        sub_self, abs_zero, true_and, h₃] using hq
    · simpa only [Mark.restore, hi, ↓reduceIte, Prod.fst_sub, Prod.snd_sub, Pi.sub_apply,
        Prod.norm_def, Real.norm_eq_abs, max_le_iff] using (hd i hi).trans hfac
  refine ⟨?_, hmix, hbase.trans (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_right hr) hD)⟩
  have ht := (norm_add_le ..).trans (add_le_add hmix hbase)
  rw [sub_add_cancel] at ht
  refine ht.trans ?_
  have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he hr) hD
  unfold liftFactor
  linarith only [hmul]

/-- The energy on the full system with no offsets gives exactly the lift
of its active coordinates with the complementary squared sums supplied. -/
theorem restrict_restore (β E : ℝ) (A : Finset ι) (i : A) (u : Mark.Chart ι) :
    restrict A (Mark.restore β E 0 0 i.val u) =
    lift β E i (fun j => u j.val)
      (∑ k ∈ Aᶜ, (u k).1 ^ 2) (∑ k ∈ Aᶜ, (u k).2 ^ 2) := by
  have hm : Mark.margin β E 0 0 i.val u =
      Mark.margin β E (-(∑ k ∈ Aᶜ, (u k).1 ^ 2)) (-(∑ k ∈ Aᶜ, (u k).2 ^ 2))
        i (fun j => u j.val) := by
    unfold Mark.margin
    dsimp only
    rw [erase_split i (fun j => (u j).1 ^ 2), erase_split i (fun j => (u j).2 ^ 2)]
    ring
  apply Prod.ext <;> funext j <;> simp only [lift, Cascade.ShortArcs.restrict, Mark.restore, hm, Subtype.val_inj]

theorem lift_small (hβ : 0 ≤ β) (hE : 0 ≤ E) (hm : 0 < m)
    (he : ε ≤ 1) (hsmall : (β+E+3)*ε ≤ m^2/2)
    (hx : m^2 ≤ Mark.margin β E 0 0 r x) (hX : |X| ≤ ε) (hV : |V| ≤ ε) :
    ‖lift β E r x X V - Mark.restore β E 0 0 r x‖ ≤ (β+E+3) / m * ε := by
  have hd := passive_small hβ hE ((sq_nonneg m).trans hx) hX hV he
  have h := (Mark.velocity_perturbation hm hx hsmall hd).2
  rw [div_mul_eq_mul_div]
  have hp := (abs_nonneg _).trans h
  apply state_le hp
  intro i
  by_cases hi : i = r
  · subst i
    simpa [lift, Mark.restore, hp] using h
  · simp [lift, Mark.restore, hi, hp]

#print axioms sqrt_mixed
#print axioms lift_diff
#print axioms restrict_restore
#print axioms lift_small

end Kirchhoff.Gevrey.EventDiff
