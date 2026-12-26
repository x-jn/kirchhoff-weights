module

public import Kirchhoff.Certificate.EventDiff
public import Kirchhoff.Certificate.Nodes
public import Kirchhoff.Dynamics.SmoothFlow
public import Kirchhoff.Dynamics.Lift

@[expose] public section

/-!
# The physical section map

The low mode starts at positive displacement and zero velocity. Uniform positivity of
the coefficient forces a positive return with negative displacement. This argument
does not use a numerical estimate for the flight time. A certified window then locates
this same return, and the physical signs put the endpoint back on the positive section.
-/

noncomputable section

open Set Filter
open scoped ContDiff Topology

namespace Kirchhoff.Certificate.Physical

abbrev Point := ℝ × ℝ

/-- Frequencies of the two-mode certificate. -/
def frequencies : Fin 2 → ℝ := ![1, 18 / 5]

/-- Lift section coordinates to the two pairs. -/
def initial (z : Point) : Modal.State (Fin 2) := Section.phase z.1 z.2

/-- The global Kirchhoff flow from the lifted section. -/
def path (z : Point) : ℝ → Modal.State (Fin 2) := Modal.flow (1 / 2000) frequencies (initial z)

def G (w : Point × ℝ) : Modal.State (Fin 2) := path w.1 w.2
def x (w : Point × ℝ) : ℝ := (G w).1 0
def p (w : Point × ℝ) : ℝ := (G w).2 0
def y (w : Point × ℝ) : ℝ := (G w).1 1
def v (w : Point × ℝ) : ℝ := (G w).2 1
def c (w : Point × ℝ) : ℝ := Modal.coeff (1 / 2000) (G w)
def q (w : Point × ℝ) : ℝ := 18 / 5 * v w

/-- Least positive zero of the physical low velocity. -/
def time : Point → ℝ := Event.firstTime p

/-- The two-dimensional map with the prescribed signs, including the exit at 90. -/
def returnMap (i : Fin 91) : Point → Point := Event.signedReturn i.val time y v

@[simp] theorem path_zero (z : Point) : path z 0 = initial z := Modal.flow_zero _ _ _

@[simp] theorem x_zero (z : Point) : x (z, 0) = Section.x z.1 z.2 := by
  simp [x, G, initial, Section.phase]

@[simp] theorem p_zero (z : Point) : p (z, 0) = 0 := by
  simp [p, G, initial, Section.phase]

@[simp] theorem y_zero (z : Point) : y (z, 0) = z.1 := by
  simp [y, G, initial, Section.phase]

@[simp] theorem v_zero (z : Point) : v (z, 0) = z.2 := by
  simp [v, G, initial, Section.phase]

theorem path_deriv (z : Point) (t : ℝ) :
    HasDerivAt (path z) (Modal.field (1 / 2000) frequencies (path z t)) t :=
  Modal.hasDerivAt_flow _ _ _ _

theorem dx (z : Point) (t : ℝ) : HasDerivAt (fun s => x (z, s)) (p (z, t)) t := by
  simpa only [x, p, G, show frequencies 0 = 1 from rfl, one_mul] using
    (Modal.hasDerivAt_field_iff.mp (path_deriv z t)).1 0

theorem dp (z : Point) (t : ℝ) :
    HasDerivAt (fun s => p (z, s)) (-c (z, t) * x (z, t)) t := by
  simpa only [x, p, c, G, show frequencies 0 = 1 from rfl, neg_one_mul] using
    (Modal.hasDerivAt_field_iff.mp (path_deriv z t)).2 0

theorem dy (z : Point) (t : ℝ) :
    HasDerivAt (fun s => y (z, s)) (18 / 5 * v (z, t)) t :=
  (Modal.hasDerivAt_field_iff.mp (path_deriv z t)).1 1

theorem dv (z : Point) (t : ℝ) :
    HasDerivAt (fun s => v (z, s)) (-(18 / 5) * c (z, t) * y (z, t)) t :=
  (Modal.hasDerivAt_field_iff.mp (path_deriv z t)).2 1

theorem dq (z : Point) (t : ℝ) :
    HasDerivAt (fun s => q (z, s)) (-((18 / 5) ^ 2) * c (z, t) * y (z, t)) t := by
  apply ((dv z t).const_mul (18 / 5)).congr_deriv
  ring

theorem c_eq (w : Point × ℝ) : c w = 1 / 2000 + x w ^ 2 + y w ^ 2 := by
  rw [c, Modal.coeff, Fin.sum_univ_two, ← add_assoc]
  rfl

theorem c_lower (w : Point × ℝ) : 1 / 2000 ≤ c w := by
  rw [c_eq]
  linarith only [sq_nonneg (x w), sq_nonneg (y w)]

theorem c_pos (w : Point × ℝ) : 0 < c w := lt_of_lt_of_le (by norm_num) (c_lower w)

section Oscillator

variable {X P C : ℝ → ℝ} {β : ℝ}

/-- Without an intervening stop the low displacement is strictly decreasing. -/
private theorem negative_before
    (hX : ∀ t, HasDerivAt X (P t) t) (hP : ∀ t, HasDerivAt P (-C t * X t) t)
    (hC : ∀ t, 0 < C t) (hx : 0 < X 0) (hp : P 0 = 0) {t : ℝ} (ht : 0 < t)
    (hne : ∀ s ∈ Ioc 0 t, P s ≠ 0) : P t < 0 := by
  by_contra! ht'
  have hcont : Continuous P :=
    continuous_iff_continuousAt.mpr fun s => (hP s).continuousAt
  obtain ⟨s, hs, he⟩ := exists_hasDerivAt_eq_slope P (fun r => -C r * X r) ht
    hcont.continuousOn (fun r _ => hP r)
  rw [hp, sub_zero, sub_zero] at he
  have hsx : X s ≤ 0 := by
    by_contra! h
    have hh := mul_neg_of_neg_of_pos (neg_neg_of_pos (hC s)) h
    rw [he] at hh
    exact hh.not_ge (div_nonneg ht' ht.le)
  obtain ⟨r, hr, hrp⟩ := exists_hasDerivAt_eq_slope X P hs.1
    (fun u _ => (hX u).continuousAt.continuousWithinAt) (fun u _ => hX u)
  have hrneg : P r < 0 := by
    rw [hrp]
    exact div_neg_of_neg_of_pos (sub_neg.mpr (hsx.trans_lt hx)) (sub_pos.mpr hs.1)
  obtain ⟨u, hu, hu0⟩ := intermediate_value_Icc (hr.2.trans hs.2).le hcont.continuousOn
    (show 0 ∈ Icc (P r) (P t) from ⟨hrneg.le, ht'⟩)
  exact hne u ⟨hr.1.trans_le hu.1, hu.2⟩ hu0

private theorem exists_stop
    (hX : ∀ t, HasDerivAt X (P t) t) (hP : ∀ t, HasDerivAt P (-C t * X t) t)
    (hβ : 0 < β) (hC : ∀ t, β ≤ C t) (hx : 0 < X 0) (hp : P 0 = 0) :
    ∃ t, 0 < t ∧ P t = 0 := by
  by_contra! hn
  have hpos (t : ℝ) := hβ.trans_le (hC t)
  have hneg (t : ℝ) (ht : 0 < t) : P t < 0 :=
    negative_before hX hP hpos hx hp ht (fun s hs => hn s hs.1)
  -- If X never becomes negative then P is bounded above by P(1) < 0 from time 1.
  have hcross : ∃ a, 0 < a ∧ X a < 0 := by
    by_contra! hnonneg
    have hv := neg_pos.mpr (hneg 1 zero_lt_one)
    obtain ⟨d, hd⟩ := exists_gt (X 1 / (-P 1))
    have hd0 := (div_nonneg (hnonneg 1 zero_lt_one) hv.le).trans_lt hd
    have h1d := lt_add_of_pos_right (1 : ℝ) hd0
    obtain ⟨s, hs, he⟩ := FirstReturn.increment hX
      (left_mem_Icc.mpr h1d.le) (right_mem_Icc.mpr h1d.le)
    obtain ⟨u, hu, hu'⟩ := FirstReturn.increment (d := fun t => -C t * X t) hP
      (left_mem_Icc.mpr hs.1) (right_mem_Icc.mpr hs.1)
    have hv' : P s ≤ P 1 := by
      rw [← sub_nonpos, hu']
      exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hs.1)
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (hpos u).le)
          (hnonneg u (zero_lt_one.trans_le hu.1)))
    rw [add_sub_cancel_left] at he
    linarith only [he, mul_le_mul_of_nonneg_left hv' hd0.le, (div_lt_iff₀ hv).mp hd,
      hnonneg (1 + d) (zero_lt_one.trans h1d)]
  -- Once X is negative, P' has a strictly positive lower bound until the next stop.
  obtain ⟨a, ha, hxa⟩ := hcross
  have hacc := mul_pos_of_neg_of_neg (neg_neg_of_pos hβ) hxa
  obtain ⟨d, hd⟩ := exists_gt ((-P a) / (-β * X a))
  have hd0 := (div_nonneg (neg_nonneg.mpr (hneg a ha).le) hacc.le).trans_lt hd
  have had := lt_add_of_pos_right a hd0
  obtain ⟨s, hs, he⟩ := FirstReturn.increment (d := fun t => -C t * X t) hP
    (left_mem_Icc.mpr had.le) (right_mem_Icc.mpr had.le)
  obtain ⟨u, hu, hu'⟩ := FirstReturn.increment hX (left_mem_Icc.mpr hs.1) (right_mem_Icc.mpr hs.1)
  have hxs : X s ≤ X a := by
    rw [← sub_nonpos, hu']
    exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hs.1) (hneg u (ha.trans_le hu.1)).le
  have hb : -β * X a ≤ -C s * X s := by
    exact (mul_le_mul_of_nonpos_right (neg_le_neg (hC s)) hxa.le).trans
      (mul_le_mul_of_nonpos_left hxs (neg_nonpos.mpr (hpos s).le))
  rw [add_sub_cancel_left] at he
  linarith only [he, mul_le_mul_of_nonneg_left hb hd0.le, (div_lt_iff₀ hacc).mp hd,
    hneg (a + d) (ha.trans had)]

/-- The next stop exists for every solution with a uniformly positive coefficient.
Its displacement is negative. -/
theorem first_stop
    (hX : ∀ t, HasDerivAt X (P t) t) (hP : ∀ t, HasDerivAt P (-C t * X t) t)
    (hβ : 0 < β) (hC : ∀ t, β ≤ C t) (hx : 0 < X 0) (hp : P 0 = 0) :
    ∃ T, 0 < T ∧ P T = 0 ∧ X T < 0 ∧ ∀ s ∈ Ioo 0 T, P s < 0 := by
  have hpos (t : ℝ) := hβ.trans_le (hC t)
  have hcont : Continuous P :=
    continuous_iff_continuousAt.mpr fun s => (hP s).continuousAt
  have root (t : ℝ) (ht : 0 < t) (hpt : P t = 0) : ∃ s ∈ Ioo 0 t, X s = 0 := by
    obtain ⟨s, hs, he⟩ := exists_hasDerivAt_eq_zero (f' := fun s => -C s * X s) ht
      hcont.continuousOn (hp.trans hpt.symm) (fun s _ => hP s)
    exact ⟨s, hs, (mul_eq_zero.mp he).resolve_left (neg_ne_zero.mpr (hpos s).ne')⟩
  obtain ⟨l, u, h0, hne⟩ :=
    mem_nhds_iff_exists_Ioo_subset.mp ((hX 0).continuousAt.eventually_ne hx.ne')
  let S := {t : ℝ | 0 < t ∧ P t = 0}
  have hS : S = Ici u ∩ {t | P t = 0} := by
    ext t
    constructor
    · rintro ⟨ht, hpt⟩
      obtain ⟨s, hs, he⟩ := root t ht hpt
      refine ⟨?_, hpt⟩
      exact le_of_not_gt fun h => hne ⟨h0.1.trans hs.1, hs.2.trans h⟩ he
    · exact fun h => ⟨h0.2.trans_le h.1, h.2⟩
  have hcl : IsClosed S := by
    rw [hS]
    exact isClosed_Ici.inter (isClosed_eq hcont continuous_const)
  have hmin := hcl.isLeast_csInf (exists_stop hX hP hβ hC hx hp)
    ⟨0, fun _ ht => ht.1.le⟩
  let T := sInf S
  have hT : 0 < T ∧ P T = 0 := hmin.1
  have hbefore (s : ℝ) (hs : s ∈ Ioo 0 T) : P s < 0 :=
    negative_before hX hP hpos hx hp hs.1 fun _ hu h =>
      (hu.2.trans_lt hs.2).not_ge (hmin.2 ⟨hu.1, h⟩)
  obtain ⟨s, hs, he⟩ := root T hT.1 hT.2
  obtain ⟨r, hr, hrp⟩ := exists_hasDerivAt_eq_slope X P hs.2
    (fun u _ => (hX u).continuousAt.continuousWithinAt) (fun u _ => hX u)
  have hrv := mul_neg_of_neg_of_pos (hbefore r ⟨hs.1.trans hr.1, hr.2⟩) (sub_pos.mpr hs.2)
  rw [hrp, div_mul_cancel₀ _ (sub_pos.mpr hs.2).ne', he, sub_zero] at hrv
  exact ⟨T, hT.1, hT.2, hrv, hbefore⟩

end Oscillator

variable {i : Fin 91} {full : Bool} {z : Point}

/-- Existence and the exact first-root property on the whole positive section. -/
theorem time_spec_of_pos (hz : 0 < Section.x z.1 z.2) :
    0 < time z ∧ p (z, time z) = 0 ∧ x (z, time z) < 0 ∧ ∀ s ∈ Ioo 0 (time z), p (z, s) < 0 := by
  obtain ⟨T, hT, hpT, hxT, hneg⟩ := first_stop
    (X := fun s => x (z, s)) (P := fun s => p (z, s)) (C := fun s => c (z, s))
    (dx z) (dp z) (by norm_num : (0 : ℝ) < 1 / 2000)
    (fun t => c_lower (z, t)) (by rwa [x_zero]) (p_zero z)
  have ht : time z = T := Event.firstTime_eq (p := p) hT hpT fun s hs => (hneg s hs).ne
  rw [ht]
  exact ⟨hT, hpT, hxT, hneg⟩

theorem time_spec (hz : Section.InBox i full z.1 z.2) :
    0 < time z ∧ p (z, time z) = 0 ∧ x (z, time z) < 0 ∧ ∀ s ∈ Ioo 0 (time z), p (z, s) < 0 :=
  time_spec_of_pos hz.x_pos

theorem energy_path (hz : Section.InBox i full z.1 z.2) (t : ℝ) :
    Modal.energy (1 / 2000) (path z t) = 1001 / 2000 :=
  (Modal.energy_flow _ _ _ _).trans hz.phase_energy

theorem energy_coordinates (hz : Section.InBox i full z.1 z.2) (t : ℝ) :
    p (z, t) ^ 2 + v (z, t) ^ 2 + 1 / 2000 * (x (z, t) ^ 2 + y (z, t) ^ 2) +
      (x (z, t) ^ 2 + y (z, t) ^ 2) ^ 2 / 2 = 1001 / 2000 := by
  simpa only [Modal.energy, Fin.sum_univ_two, x, y, p, v, G] using energy_path hz t

theorem c_bounds (hz : Section.InBox i full z.1 z.2) (t : ℝ) :
    0 < c (z, t) ∧ c (z, t) ≤ 2001 / 2000 := by
  rw [c_eq]
  exact (FirstReturn.energy_bounds (energy_coordinates hz t)).2.1

/-- A certified root in the trial window identifies the very same physical time. -/
theorem time_eq {t : ℝ} (hz : Section.InBox i full z.1 z.2) (ht : 0 < t)
    (hT : t ≤ 401 / 100) (hxt : x (z, t) < 0) (hpt : p (z, t) = 0) :
    time z = t :=
  Event.firstTime_eq (p := p) ht hpt
    (FirstReturn.no_earlier_zero (x := fun s => x (z, s)) (p := fun s => p (z, s))
      (c := fun s => c (z, s)) (dx z) (dp z) (c_bounds hz) (by rw [x_zero]; exact hz.x_pos)
      (p_zero z) hT hxt hpt)

/-- Natural open domain of the section chart. -/
def domain : Set Point := {z | 0 < Section.x z.1 z.2}

theorem domain_open : IsOpen domain := by
  have h : Continuous (fun z : Point => Section.x z.1 z.2) := by
    unfold Section.x Section.c
    fun_prop
  exact isOpen_lt continuous_const h

theorem initial_smooth (hz : z ∈ domain) : ContDiffAt ℝ ∞ initial z := by
  have h₁ : 0 < Section.c z.2 - 1 / 2000 - z.1 ^ 2 := Real.sqrt_pos.mp hz
  have h₂ : 0 < Section.c z.2 := by linarith only [h₁, sq_nonneg z.1]
  have h₃ := Real.sqrt_pos.mp h₂
  have hy : ContDiffAt ℝ ∞ (fun w : Point => w.1) z := contDiffAt_fst
  have hv : ContDiffAt ℝ ∞ (fun w : Point => w.2) z := contDiffAt_snd
  have hc : ContDiffAt ℝ ∞ (fun w : Point => Section.c w.2) z :=
    (contDiffAt_const.sub (contDiffAt_const.mul (hv.pow 2))).sqrt h₃.ne'
  have hx := ((hc.sub (contDiffAt_const (c := (1 / 2000 : ℝ)))).sub (hy.pow 2)).sqrt h₁.ne'
  apply ContDiffAt.prodMk <;> apply contDiffAt_pi.mpr <;> intro k <;> fin_cases k
  · exact hx
  · exact hy
  · exact contDiffAt_const
  · exact hv

theorem G_smooth_of_mem (hz : z ∈ domain) (t : ℝ) : ContDiffAt ℝ ∞ G (z, t) := by
  have h₀ : ContDiffAt ℝ ∞ initial z := initial_smooth hz
  have h₁ : ContDiffAt ℝ ∞ (fun w : Point × ℝ => (initial w.1, w.2)) (z, t) :=
    (h₀.comp (z, t) contDiffAt_fst).prodMk contDiffAt_snd
  exact (Modal.contDiff_flow_state_time (1 / 2000) frequencies).contDiffAt.comp (z, t) h₁

theorem p_smooth_of_mem (hz : z ∈ domain) (t : ℝ) : ContDiffAt ℝ ∞ p (z, t) :=
  contDiffAt_pi.mp (G_smooth_of_mem hz t).snd 0

theorem y_smooth_of_mem (hz : z ∈ domain) (t : ℝ) : ContDiffAt ℝ ∞ y (z, t) :=
  contDiffAt_pi.mp (G_smooth_of_mem hz t).fst 1

theorem v_smooth_of_mem (hz : z ∈ domain) (t : ℝ) : ContDiffAt ℝ ∞ v (z, t) :=
  contDiffAt_pi.mp (G_smooth_of_mem hz t).snd 1

theorem time_smooth_of_mem (hz : z ∈ domain) :
    ContDiffAt ℝ ∞ time z ∧ ∀ᶠ w in 𝓝 z, p (w, time w) = 0 := by
  obtain ⟨ht, hp, hx, hn⟩ := time_spec_of_pos hz
  have hx0 : 0 < x (z, 0) := by rw [x_zero]; exact hz
  exact (Event.firstTime_smooth (p_smooth_of_mem hz 0) (Eventually.of_forall p_zero)
    (dp z 0) (mul_ne_zero (neg_ne_zero.mpr (c_pos _).ne') hx0.ne')
    (p_smooth_of_mem hz _) ht hp (dp z _) (mul_ne_zero (neg_ne_zero.mpr (c_pos _).ne') hx.ne)
    (fun s _ => (p_smooth_of_mem hz s).continuousAt) (fun s hs => (hn s hs).ne)).2

theorem returnMap_smooth_of_mem (i : Fin 91) (hz : z ∈ domain) :
    ContDiffAt ℝ ∞ (returnMap i) z :=
  Event.contDiffAt_signedReturn i.val (y_smooth_of_mem hz _) (v_smooth_of_mem hz _) (time_smooth_of_mem hz).1 rfl

theorem G_smooth (hz : Section.InBox i full z.1 z.2) (t : ℝ) : ContDiffAt ℝ ∞ G (z, t) :=
  G_smooth_of_mem hz.x_pos t

theorem p_smooth (hz : Section.InBox i full z.1 z.2) (t : ℝ) : ContDiffAt ℝ ∞ p (z, t) :=
  p_smooth_of_mem hz.x_pos t

theorem y_smooth (hz : Section.InBox i full z.1 z.2) (t : ℝ) : ContDiffAt ℝ ∞ y (z, t) :=
  y_smooth_of_mem hz.x_pos t

theorem v_smooth (hz : Section.InBox i full z.1 z.2) (t : ℝ) : ContDiffAt ℝ ∞ v (z, t) :=
  v_smooth_of_mem hz.x_pos t

theorem time_smooth (hz : Section.InBox i full z.1 z.2) :
    ContDiffAt ℝ ∞ time z ∧ ∀ᶠ w in 𝓝 z, p (w, time w) = 0 :=
  time_smooth_of_mem hz.x_pos

theorem returnMap_smooth (hz : Section.InBox i full z.1 z.2) :
    ContDiffAt ℝ ∞ (returnMap i) z :=
  returnMap_smooth_of_mem i hz.x_pos

/-- The two input directions are arbitrary. This also covers frame columns. -/
theorem returnMap_deriv (hz : Section.InBox i full z.1 z.2) (d : Point) :
    fderiv ℝ (returnMap i) z d =
      Event.highSign i.val • Event.raw_column (18 / 5)
        (x (z, time z)) (c (z, time z)) (y (z, time z)) (v (z, time z))
        (fderiv ℝ (fun w => p (w, time z)) z d)
        (fderiv ℝ (fun w => y (w, time z)) z d)
        (fderiv ℝ (fun w => v (w, time z)) z d) := by
  obtain ⟨hτ, hzero⟩ := time_smooth hz
  have hd : (∞ : ℕ∞ω) ≠ 0 := by simp
  exact Event.signed_return_column i.val ((p_smooth hz _).differentiableAt hd) (dp z _)
    (mul_ne_zero (c_pos _).ne' (time_spec hz).2.2.1.ne) ((y_smooth hz _).differentiableAt hd)
    ((v_smooth hz _).differentiableAt hd) (dy z _) (dv z _) (hτ.differentiableAt hd) rfl hzero d

/-- The low sign is always negative. At node 90 the two high sign changes cancel. -/
def signs (i : Fin 91) : Fin 2 → ℝ := ![-1, Event.highSign i.val]

@[simp] theorem signs_low (i : Fin 91) : signs i 0 = -1 := rfl
@[simp] theorem signs_high (i : Fin 91) : signs i 1 = Event.highSign i.val := rfl

theorem signs_sq (i : Fin 91) (k : Fin 2) : signs i k ^ 2 = 1 := by
  fin_cases k <;> simp

theorem frequencies_ne (k : Fin 2) : frequencies k ≠ 0 := by
  fin_cases k <;> norm_num [frequencies]

theorem returnMap_eq (i : Fin 91) : returnMap i = Modal.planarReturn G time (signs i) := rfl

theorem signs_involution (i : Fin 91) (u : Modal.State (Fin 2)) :
    Modal.reflectPairs (signs i) (Modal.reflectPairs (signs i) u) = u :=
  Modal.reflect_involution (signs_sq i) u

/-- Positivity of the inner section coordinate ensures that both radicals are on
the correct branch, hence the energy identity also holds off the rectangles. -/
theorem initial_energy_of_pos (hz : 0 < Section.x z.1 z.2) :
    Modal.energy (1 / 2000) (initial z) = 1001 / 2000 := by
  have h₁ : 0 < Section.c z.2 - 1 / 2000 - z.1 ^ 2 := Real.sqrt_pos.mp hz
  have h₂ : 0 < Section.c z.2 := by linarith only [h₁, sq_nonneg z.1]
  have h₃ : Section.c z.2 ^ 2 = (1 + 1 / 2000) ^ 2 - 2 * z.2 ^ 2 :=
    Real.sq_sqrt (Real.sqrt_pos.mp h₂).le
  have h₄ : Section.x z.1 z.2 ^ 2 + z.1 ^ 2 = Section.c z.2 - 1 / 2000 := by
    rw [Section.x, Real.sq_sqrt h₁.le, sub_add_cancel]
  simp [initial, Modal.energy, Fin.sum_univ_two, Section.phase, h₄]
  linarith only [h₃]

/-- The section chart recovers every point of the positive half section on the stated
energy level, without a box-membership assumption on the final point. -/
theorem initial_highPair (u : Modal.State (Fin 2)) (hu : Modal.energy (1 / 2000) u = 1001 / 2000)
    (hp : u.2 0 = 0) (hx : 0 < u.1 0) : initial (Modal.highPair u) = u := by
  simp only [Modal.energy, Fin.sum_univ_two, hp, zero_pow (by decide : 2 ≠ 0), zero_add] at hu
  have hc : Section.c (u.2 1) = 1 / 2000 + (u.1 0 ^ 2 + u.1 1 ^ 2) := by
    unfold Section.c
    rw [show (1 + 1 / 2000) ^ 2 - 2 * u.2 1 ^ 2 =
        (1 / 2000 + (u.1 0 ^ 2 + u.1 1 ^ 2)) ^ 2 by linarith only [hu]]
    exact Real.sqrt_sq (by linarith only [sq_nonneg (u.1 0), sq_nonneg (u.1 1)])
  have he : Section.x (u.1 1) (u.2 1) = u.1 0 := by
    rw [Section.x, hc]
    convert Real.sqrt_sq hx.le using 2
    ring
  ext k <;> fin_cases k <;> simp [initial, Modal.highPair, Section.phase, he, hp]

/-- Sign restoration recovers all four physical coordinates from the returned pair. -/
theorem path_time_of_mem (i : Fin 91) (hz : z ∈ domain) :
    path z (time z) = Modal.reflectPairs (signs i) (initial (returnMap i z)) := by
  have h := time_spec_of_pos (z := z) hz
  let u := Modal.reflectPairs (signs i) (path z (time z))
  have hu : Modal.energy (1 / 2000) u = 1001 / 2000 :=
    (Modal.energy_reflect (signs_sq i) _ _).trans ((Modal.energy_flow _ _ _ _).trans (initial_energy_of_pos (z := z) hz))
  have hp : u.2 0 = 0 := by
    change signs i 0 * p (z, time z) = 0
    rw [h.2.1, mul_zero]
  have hx : 0 < u.1 0 := by
    change 0 < -1 * x (z, time z)
    rw [neg_one_mul]
    exact neg_pos.mpr h.2.2.1
  have he : initial (returnMap i z) = u := initial_highPair u hu hp hx
  rw [he]
  exact (signs_involution i _).symm

theorem path_time (hz : Section.InBox i full z.1 z.2) :
    path z (time z) = Modal.reflectPairs (signs i) (initial (returnMap i z)) :=
  path_time_of_mem i hz.x_pos

/-- Consecutive flights differ by a fixed reflection, even away from the marked times. -/
theorem path_continue_of_mem (i : Fin 91) (hz : z ∈ domain) (s : ℝ) :
    path z (time z + s) = Modal.reflectPairs (signs i) (path (returnMap i z) s) := by
  have h := Modal.flow_add (1 / 2000) frequencies (initial z) (time z) s
  change path z (time z + s) = Modal.flow (1 / 2000) frequencies (path z (time z)) s at h
  rw [h, path_time_of_mem i hz, Modal.flow_reflect (signs_sq i)]
  rfl

theorem path_continue (hz : Section.InBox i full z.1 z.2) (s : ℝ) :
    path z (time z + s) = Modal.reflectPairs (signs i) (path (returnMap i z) s) :=
  path_continue_of_mem i hz.x_pos s

theorem returnMap_mapsTo (i : Fin 91) : MapsTo (returnMap i) domain domain := by
  intro z hz
  have ht := (time_spec_of_pos (z := z) hz).2.2.1
  change (path z (time z)).1 0 < 0 at ht
  rw [path_time_of_mem i hz] at ht
  change -1 * Section.x (returnMap i z).1 (returnMap i z).2 < 0 at ht
  rw [neg_one_mul, neg_lt_zero] at ht
  exact ht

theorem energy_near_of_mem (hz : z ∈ domain) :
    ∀ᶠ w in 𝓝 z, Modal.energy (1 / 2000) (G (w, 0)) = 1001 / 2000 := by
  filter_upwards [domain_open.mem_nhds hz] with w hw
  rw [G, path_zero]
  exact initial_energy_of_pos hw

/-- The actual derivative matrix of every signed branch preserves the section area. -/
theorem returnMap_det_one_of_mem (i : Fin 91) (hz : z ∈ domain) :
    (Modal.planarJacobian (returnMap i) z).det = 1 := by
  obtain ⟨hτ, hstop⟩ := time_smooth_of_mem hz
  have hc : ∀ w : Point, Modal.highPair (G (w, 0)) = w :=
    fun w => Prod.ext (y_zero w) (v_zero w)
  have hne : (Modal.field (1 / 2000) frequencies (G (z, time z))).2 0 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (frequencies_ne 0)) (c_pos (z, time z)).ne')
      (time_spec_of_pos hz).2.2.1.ne
  rw [returnMap_eq]
  exact Modal.planarReturn_det_one (β := 1 / 2000) (a := z) (A := G) (r := time)
    frequencies_ne (signs_sq i) convex_univ (mem_univ _) (mem_univ _)
    (fun s _ => (G_smooth_of_mem hz s).of_le (by simp))
    (fun s _ => Eventually.of_forall fun w => path_deriv w s)
    (energy_near_of_mem hz) (Eventually.of_forall p_zero) (Eventually.of_forall hc)
    (hτ.differentiableAt (by simp)) hstop hne

theorem energy_near (hz : Section.InBox i full z.1 z.2) :
    ∀ᶠ w in 𝓝 z, Modal.energy (1 / 2000) (G (w, 0)) = 1001 / 2000 :=
  energy_near_of_mem hz.x_pos

theorem returnMap_det_one (hz : Section.InBox i full z.1 z.2) :
    (Modal.planarJacobian (returnMap i) z).det = 1 :=
  returnMap_det_one_of_mem i hz.x_pos

section Reverse

/-- Reversing time leaves positions unchanged and negates velocities. -/
def reversePoint (z : Point) : Point := (z.1, -z.2)

def reverseState (u : Modal.State (Fin 2)) : Modal.State (Fin 2) := (u.1, -u.2)

def inverseMap (i : Fin 91) (z : Point) : Point := reversePoint (returnMap i (reversePoint z))

@[simp] theorem reversePoint_twice (z : Point) : reversePoint (reversePoint z) = z := by
  simp [reversePoint]

theorem reversePoint_smooth : ContDiff ℝ ∞ reversePoint :=
  contDiff_fst.prodMk contDiff_snd.neg

theorem reversePoint_mapsTo : MapsTo reversePoint domain domain := by
  intro z hz
  simpa only [domain, mem_ofPred_eq, reversePoint, Section.x, Section.c, neg_sq] using hz

theorem initial_reversePoint (z : Point) : initial (reversePoint z) = reverseState (initial z) := by
  ext k <;> fin_cases k <;>
    simp [initial, reverseState, reversePoint, Section.phase, Section.x, Section.c]

theorem path_reversePoint (z : Point) (s : ℝ) :
    path (reversePoint z) s = reverseState (path z (-s)) := by
  have hu : (fun t => reverseState (path z (-t))) = path (reversePoint z) := by
    refine Modal.flow_unique (by simp [initial_reversePoint]) ?_
    intro t
    have h := Modal.hasDerivAt_field_iff.mp (path_deriv z (-t))
    apply Modal.hasDerivAt_field_iff.mpr
    constructor
    · intro k
      simpa only [Function.comp_def, reverseState, Pi.neg_apply, mul_neg, mul_one] using
        (h.1 k).comp t (hasDerivAt_id' t).neg
    · intro k
      simpa only [Function.comp_def, reverseState, Modal.coeff, Pi.neg_apply, mul_neg,
        neg_neg, mul_one] using ((h.2 k).comp t (hasDerivAt_id' t).neg).fun_neg
  exact (congrFun hu s).symm

/-- The reverse flight is the same trajectory with both prescribed signs. -/
theorem reverse_flight (i : Fin 91) (hz : z ∈ domain) (s : ℝ) :
    path (reversePoint (returnMap i z)) s =
      reverseState (Modal.reflectPairs (signs i) (path z (time z - s))) := by
  rw [path_reversePoint, sub_eq_add_neg, path_continue_of_mem i hz, signs_involution]

theorem reverse_velocity (i : Fin 91) (hz : z ∈ domain) (s : ℝ) :
    p (reversePoint (returnMap i z), s) = p (z, time z - s) := by
  change (path (reversePoint (returnMap i z)) s).2 0 = (path z (time z - s)).2 0
  rw [reverse_flight i hz]
  simp only [reverseState, Modal.reflectPairs, Pi.neg_apply, signs_low, neg_one_mul, neg_neg]

theorem reverse_time (i : Fin 91) (hz : z ∈ domain) :
    time (reversePoint (returnMap i z)) = time z := by
  have h := time_spec_of_pos (z := z) hz
  refine Event.firstTime_eq (p := p) h.1 ?_ ?_
  · rw [reverse_velocity i hz, sub_self, p_zero]
  · intro s hs
    rw [reverse_velocity i hz]
    exact (h.2.2.2 _ ⟨sub_pos.mpr hs.2, sub_lt_self _ hs.1⟩).ne

theorem return_reverse (i : Fin 91) (hz : z ∈ domain) :
    returnMap i (reversePoint (returnMap i z)) = reversePoint z := by
  let w := reversePoint (returnMap i z)
  change Modal.highPair (Modal.reflectPairs (signs i) (path w (time w))) = reversePoint z
  rw [show time w = time z from reverse_time i hz, reverse_flight i hz, sub_self, path_zero]
  ext <;> simp [Modal.highPair, Modal.reflectPairs, initial, Section.phase, reverseState,
    reversePoint, ← mul_assoc, ← sq]

theorem inverseMap_mapsTo (i : Fin 91) : MapsTo (inverseMap i) domain domain :=
  fun _ hz => reversePoint_mapsTo (returnMap_mapsTo i (reversePoint_mapsTo hz))

theorem inverseMap_smooth (i : Fin 91) (hz : z ∈ domain) : ContDiffAt ℝ ∞ (inverseMap i) z :=
  reversePoint_smooth.contDiffAt.comp z
    ((returnMap_smooth_of_mem i (reversePoint_mapsTo hz)).comp z reversePoint_smooth.contDiffAt)

theorem inverseMap_returnMap (i : Fin 91) (hz : z ∈ domain) : inverseMap i (returnMap i z) = z := by
  rw [inverseMap, return_reverse i hz, reversePoint_twice]

theorem returnMap_inverseMap (i : Fin 91) (hz : z ∈ domain) : returnMap i (inverseMap i z) = z := by
  rw [inverseMap, return_reverse i (reversePoint_mapsTo hz), reversePoint_twice]

/-- Every signed branch acts by a smooth bijection of the positive section. -/
def returnEquiv (i : Fin 91) : OpenPartialHomeomorph Point Point where
  toFun := returnMap i
  invFun := inverseMap i
  source := domain
  target := domain
  map_source' := returnMap_mapsTo i
  map_target' := inverseMap_mapsTo i
  left_inv' := fun _ hz => inverseMap_returnMap i hz
  right_inv' := fun _ hz => returnMap_inverseMap i hz
  open_source := domain_open
  open_target := domain_open
  continuousOn_toFun := fun _ hz => (returnMap_smooth_of_mem i hz).continuousAt.continuousWithinAt
  continuousOn_invFun := fun _ hz => (inverseMap_smooth i hz).continuousAt.continuousWithinAt

theorem returnEquiv_smooth (i : Fin 91) :
    ContDiffOn ℝ ∞ (returnEquiv i) domain ∧ ContDiffOn ℝ ∞ (returnEquiv i).symm domain :=
  ⟨fun _ hz => (returnMap_smooth_of_mem i hz).contDiffWithinAt,
   fun _ hz => (inverseMap_smooth i hz).contDiffWithinAt⟩

private theorem derivative_left {f g : Point → Point} (hz : z ∈ domain)
    (hf : ContDiffAt ℝ ∞ f z) (hg : ContDiffAt ℝ ∞ g (f z))
    (h : ∀ w ∈ domain, g (f w) = w) :
    fderiv ℝ g (f z) ∘L fderiv ℝ f z = ContinuousLinearMap.id ℝ Point := by
  have hd : (∞ : ℕ∞ω) ≠ 0 := by simp
  have heq : g ∘ f =ᶠ[𝓝 z] id := by
    filter_upwards [domain_open.mem_nhds hz] with w hw
    exact h w hw
  rw [← fderiv_comp z (hg.differentiableAt hd) (hf.differentiableAt hd),
    heq.fderiv_eq, fderiv_id]

/-- Both directions of the variational inverse, at the corresponding section points. -/
theorem returnMap_inverse_derivatives (i : Fin 91) (hz : z ∈ domain) :
    (fderiv ℝ (inverseMap i) (returnMap i z) ∘L fderiv ℝ (returnMap i) z =
      ContinuousLinearMap.id ℝ Point) ∧
    (fderiv ℝ (returnMap i) z ∘L fderiv ℝ (inverseMap i) (returnMap i z) =
      ContinuousLinearMap.id ℝ Point) := by
  have h := returnMap_mapsTo i hz
  refine ⟨derivative_left hz (returnMap_smooth_of_mem i hz) (inverseMap_smooth i h)
    (fun _ hw => inverseMap_returnMap i hw), ?_⟩
  have hh := derivative_left h (inverseMap_smooth i h)
    (returnMap_smooth_of_mem i (inverseMap_mapsTo i h)) (fun _ hw => returnMap_inverseMap i hw)
  rwa [inverseMap_returnMap i hz] at hh

end Reverse

end Kirchhoff.Certificate.Physical
