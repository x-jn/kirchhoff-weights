module

public import Kirchhoff.Certificate.PhysicalReturn
public import Kirchhoff.Dynamics.Words

@[expose] public section

/-!
# The two-mode physical return with variable frequencies

The energy surface and its chart are independent of the frequencies.
The event function is the low velocity in physical time. We follow its
first positive zero jointly in the frequencies and high-mode coordinates.
-/

noncomputable section

open Set Filter
open scoped ContDiff Topology

namespace Kirchhoff.Nearby

open Certificate Itinerary

abbrev Freq := Fin 2 → ℝ
abbrev Point := ℝ × ℝ

def G (w : (Freq × Point) × ℝ) : Modal.State (Fin 2) :=
  Modal.flow (1 / 2000) w.1.1 (Physical.initial w.1.2) w.2

def x (w : (Freq × Point) × ℝ) : ℝ := (G w).1 0
def p (w : (Freq × Point) × ℝ) : ℝ := (G w).2 0
def y (w : (Freq × Point) × ℝ) : ℝ := (G w).1 1
def v (w : (Freq × Point) × ℝ) : ℝ := (G w).2 1
def c (w : (Freq × Point) × ℝ) : ℝ := Modal.coeff (1 / 2000) (G w)

/-- Least positive zero of the low velocity. -/
def time (h : Freq) (z : Point) : ℝ := Event.firstTime p (h, z)

/-- Signed high-mode return, in the physical section. -/
def returnMap (h : Freq) (i : Node) (z : Point) : Point :=
  Event.signedReturn i.val (Event.firstTime p) y v (h, z)

@[simp] theorem time_nominal : time Physical.frequencies = Physical.time := rfl
@[simp] theorem returnMap_nominal : returnMap Physical.frequencies = Physical.returnMap := rfl

theorem returnMap_eq (h : Freq) (i : Node) :
    returnMap h i = Modal.planarReturn (fun w => G ((h,w.1),w.2)) (time h) (Physical.signs i) :=
  rfl

@[simp] theorem G_zero (w : Freq × Point) : G (w, 0) = Physical.initial w.2 :=
  Modal.flow_zero _ _ _

@[simp] theorem p_zero (w : Freq × Point) : p (w, 0) = 0 := by
  rw [p, G_zero]
  rfl

@[simp] theorem x_zero (w : Freq × Point) : x (w, 0) = Section.x w.2.1 w.2.2 := by
  rw [x, G_zero]
  rfl

theorem c_lower (w : (Freq × Point) × ℝ) : 1 / 2000 ≤ c w := by
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem c_pos (w : (Freq × Point) × ℝ) : 0 < c w :=
  lt_of_lt_of_le (by norm_num) (c_lower w)

theorem path_deriv (w : Freq × Point) (t : ℝ) :
    HasDerivAt (fun s => G (w,s)) (Modal.field (1 / 2000) w.1 (G (w,t))) t :=
  Modal.hasDerivAt_flow (1 / 2000) w.1 (Physical.initial w.2) t

theorem dx (w : Freq × Point) (t : ℝ) :
    HasDerivAt (fun s => x (w,s)) (w.1 0 * p (w,t)) t :=
  (Modal.hasDerivAt_field_iff.mp (path_deriv w t)).1 0

theorem dp (w : Freq × Point) (t : ℝ) :
    HasDerivAt (fun s => p (w,s)) (-(w.1 0) * c (w,t) * x (w,t)) t :=
  (Modal.hasDerivAt_field_iff.mp (path_deriv w t)).2 0

variable {h : Freq} {i : Node} {full : Bool} {z : Point}

/-- In physical time, the displacement derivative is `h 0 * p`. The
corresponding scalar equation has coefficient `(h 0)² * c`. Its strict
positive lower bound applies along the whole solution. -/
theorem time_spec_of_pos (hh : 0 < h 0) (hz : 0 < Section.x z.1 z.2) :
    0 < time h z ∧ p ((h,z), time h z) = 0 ∧ x ((h,z), time h z) < 0 ∧
    ∀ t ∈ Ioo 0 (time h z), p ((h,z),t) < 0 := by
  have hP (t : ℝ) : HasDerivAt (fun s => h 0 * p ((h,z),s))
      (-(h 0 ^ 2 * c ((h,z),t)) * x ((h,z),t)) t := by
    apply ((dp (h,z) t).const_mul (h 0)).congr_deriv
    dsimp only
    ring
  obtain ⟨T, ht, hp, hx, hn⟩ := Physical.first_stop
    (X := fun t => x ((h,z),t)) (P := fun t => h 0 * p ((h,z),t))
    (C := fun t => h 0 ^ 2 * c ((h,z),t)) (dx (h,z)) hP
    (mul_pos (sq_pos_of_pos hh) (by norm_num : (0 : ℝ) < 1 / 2000))
    (fun t => mul_le_mul_of_nonneg_left (c_lower _) (sq_nonneg _))
    (by rw [x_zero]; exact hz) (by rw [p_zero, mul_zero])
  have hp' := (mul_eq_zero.mp hp).resolve_left hh.ne'
  have hn' (t : ℝ) (ht' : t ∈ Ioo 0 T) : p ((h,z),t) < 0 :=
    lt_of_not_ge fun hnonneg => (hn t ht').not_ge (mul_nonneg hh.le hnonneg)
  have ht' : time h z = T := Event.firstTime_eq (p := p) ht hp' fun t ht' => (hn' t ht').ne
  rw [ht']
  exact ⟨ht, hp', hx, hn'⟩

theorem time_spec (hh : 0 < h 0) (hz : Section.InBox i full z.1 z.2) :
    0 < time h z ∧ p ((h,z), time h z) = 0 ∧ x ((h,z), time h z) < 0 ∧
    ∀ t ∈ Ioo 0 (time h z), p ((h,z),t) < 0 := time_spec_of_pos hh hz.x_pos

theorem G_smooth (h : Freq) (hz : Section.InBox i full z.1 z.2) (t : ℝ) :
    ContDiffAt ℝ ∞ G ((h,z),t) := by
  have hi : ContDiffAt ℝ ∞ Physical.initial z := hz.contDiffAt_phase.of_le le_top
  have hu : ContDiffAt ℝ ∞ (fun w : (Freq × Point) × ℝ =>
      ((((1 / 2000 : ℝ), w.1.1), Physical.initial w.1.2), w.2)) ((h,z),t) :=
    ((contDiffAt_const.prodMk contDiffAt_fst.fst).prodMk
      (hi.comp ((h,z),t) contDiffAt_fst.snd)).prodMk contDiffAt_snd
  exact Modal.contDiff_flow_joint.contDiffAt.comp _ hu

theorem p_smooth (h : Freq) (hz : Section.InBox i full z.1 z.2) (t : ℝ) :
    ContDiffAt ℝ ∞ p ((h,z),t) := contDiffAt_pi.mp (G_smooth h hz t).snd 0

theorem time_smooth (hh : 0 < h 0) (hz : Section.InBox i full z.1 z.2) :
    ContDiffAt ℝ ∞ (Event.firstTime p) (h,z) ∧
    ∀ᶠ w in 𝓝 (h,z), p (w, Event.firstTime p w) = 0 := by
  obtain ⟨ht, hp, hx, hn⟩ := time_spec hh hz
  have hx0 : 0 < x ((h,z),0) := by rw [x_zero]; exact hz.x_pos
  exact (Event.firstTime_smooth (p_smooth h hz 0) (Eventually.of_forall p_zero)
    (dp (h,z) 0) (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr hh.ne') (c_pos _).ne') hx0.ne')
    (p_smooth h hz _) ht hp (dp (h,z) _)
    (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr hh.ne') (c_pos _).ne') hx.ne)
    (fun s _ => (p_smooth h hz s).continuousAt) (fun s hs => (hn s hs).ne)).2

theorem returnMap_smooth (hh : 0 < h 0) (hz : Section.InBox i full z.1 z.2) :
    ContDiffAt ℝ ∞ (fun w : Freq × Point => returnMap w.1 i w.2) (h,z) := by
  have hy : ContDiffAt ℝ ∞ y ((h,z), time h z) :=
    contDiffAt_pi.mp (G_smooth h hz _).fst 1
  have hv : ContDiffAt ℝ ∞ v ((h,z), time h z) :=
    contDiffAt_pi.mp (G_smooth h hz _).snd 1
  exact Event.contDiffAt_signedReturn i.val hy hv (time_smooth hh hz).1 rfl

theorem time_fixed_smooth (hh : 0 < h 0) (hz : Section.InBox i full z.1 z.2) :
    ContDiffAt ℝ ∞ (time h) z ∧ ∀ᶠ w in 𝓝 z, p ((h,w), time h w) = 0 := by
  have hk : ContDiffAt ℝ ∞ (fun w : Point => (h,w)) z :=
    contDiffAt_const.prodMk contDiffAt_id
  have hs := time_smooth hh hz
  exact ⟨hs.1.comp z hk, hk.continuousAt.eventually hs.2⟩

theorem G_fixed_smooth (h : Freq) (hz : Section.InBox i full z.1 z.2) (t : ℝ) :
    ContDiffAt ℝ ∞ (fun w : Point × ℝ => G ((h,w.1),w.2)) (z,t) := by
  have hu : ContDiffAt ℝ ∞ (fun w : Point × ℝ => ((h,w.1),w.2)) (z,t) :=
    (contDiffAt_const.prodMk contDiffAt_fst).prodMk contDiffAt_snd
  exact (G_smooth h hz t).comp (f := fun w : Point × ℝ => ((h,w.1),w.2)) (z,t) hu

/-- Area preservation in the original coordinates, before applying the
two distinct frame changes. -/
theorem returnMap_det_one (hh : 0 < h 0) (hg : h 1 ≠ 0)
    (hz : Section.InBox i full z.1 z.2) :
    (Modal.planarJacobian (returnMap h i) z).det = 1 := by
  have hn (j : Fin 2) : h j ≠ 0 := by
    fin_cases j
    · exact hh.ne'
    · exact hg
  obtain ⟨hτ, hstop⟩ := time_fixed_smooth hh hz
  have hc (w : Point) : Modal.highPair (G ((h,w),0)) = w := by
    rw [G_zero]
    rfl
  have hne : (Modal.field (1 / 2000) h (G ((h,z), time h z))).2 0 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr hh.ne') (c_pos ((h,z),time h z)).ne')
      (time_spec hh hz).2.2.1.ne
  have he : ∀ᶠ w in 𝓝 z, Modal.energy (1 / 2000) (G ((h,w),0)) = 1001 / 2000 := by
    filter_upwards [Physical.energy_near hz] with w hw
    rw [G_zero]
    rwa [Physical.G, Physical.path_zero] at hw
  rw [returnMap_eq]
  exact Modal.planarReturn_det_one (β := 1 / 2000) (a := z)
    (A := fun w => G ((h,w.1),w.2)) (r := time h)
    hn (Physical.signs_sq i) convex_univ (mem_univ _) (mem_univ _)
    (fun s _ => (G_fixed_smooth h hz s).of_le (by simp))
    (fun s _ => Eventually.of_forall fun w => path_deriv (h,w) s)
    he (Eventually.of_forall fun w => p_zero (h,w)) (Eventually.of_forall hc)
    (hτ.differentiableAt (by simp)) hstop hne

theorem energy (h : Freq) (hz : Section.InBox i full z.1 z.2) (t : ℝ) :
    Modal.energy (1 / 2000) (G ((h,z),t)) = 1001 / 2000 :=
  (Modal.energy_flow (1 / 2000) h (Physical.initial z) t).trans hz.phase_energy

/-- An actual first return restores both modal pairs after the prescribed
sign choice, even when neither frequency is rational. -/
theorem path_time (hh : 0 < h 0) (hz : Section.InBox i full z.1 z.2) :
    G ((h,z), time h z) =
      Modal.reflectPairs (Physical.signs i) (Physical.initial (returnMap h i z)) := by
  have ht := time_spec hh hz
  let u := Modal.reflectPairs (Physical.signs i) (G ((h,z), time h z))
  have hu : Modal.energy (1 / 2000) u = 1001 / 2000 :=
    (Modal.energy_reflect (Physical.signs_sq i) _ _).trans (energy h hz _)
  have hp : u.2 0 = 0 := by
    change Physical.signs i 0 * p ((h,z), time h z) = 0
    rw [ht.2.1, mul_zero]
  have hx : 0 < u.1 0 := by
    change 0 < -1 * x ((h,z), time h z)
    rw [neg_one_mul]
    exact neg_pos.mpr ht.2.2.1
  have he : Physical.initial (returnMap h i z) = u := Physical.initial_highPair u hu hp hx
  rw [he]
  exact (Physical.signs_involution i _).symm


end Kirchhoff.Nearby
