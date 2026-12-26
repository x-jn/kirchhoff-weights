module

public import Kirchhoff.Dynamics.Mark
public import Kirchhoff.Dynamics.SmoothFlow
public import Kirchhoff.Certificate.EventDiff

@[expose] public section

/-!
# Smooth flights between marked sections

A return near a specified full period and a connection between different
marked modes are instances of the same construction. The local branch
has an open window of physical times. Earlier section crossings outside
that window are immaterial. Both frequencies and section coordinates
are allowed to vary, as are the constant coefficient and energy.
-/

noncomputable section

open Set Filter
open scoped ContDiff Topology

namespace Kirchhoff.Modal.Mark

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {r k : ι}

/-- The nested pair `(((β, E), h), q)` packages the physical parameters
and the independent section coordinates. -/
abbrev Params (r : ι) := ((ℝ × ℝ) × (ι → ℝ)) × Coords r

/-- Physical initial state in positive section coordinates. -/
def start (p : Params r) : State ι := lift p.1.1.1 p.1.1.2 r p.2

/-- Flow starting on the source section. -/
def arc (p : Params r) (t : ℝ) : State ι := flow p.1.1.1 p.1.2 (start p) t

/-- Height above the receiving section. -/
def height (k : ι) (w : Params r × ℝ) : ℝ := (arc w.1 w.2).1 k

/-- Source points with real, strictly positive recovered velocity. -/
def admissible (r : ι) : Set (Params r) :=
  {p | p.2 ∈ domain p.1.1.1 p.1.1.2 r}

variable {p : Params r} {t : ℝ}

theorem isOpen_admissible (r : ι) : IsOpen (admissible r) := by
  have hp : Continuous (pad r) := (contDiff_pad r 1).continuous
  have hm : Continuous (fun p : Params r => rad p.1.1.1 p.1.1.2 r p.2) := by
    unfold rad margin
    fun_prop
  exact isOpen_lt (show Continuous (fun _ : Params r => (0 : ℝ)) from continuous_const) hm

theorem contDiffAt_start (hp : p ∈ admissible r) : ContDiffAt ℝ ∞ start p := by
  apply contDiffAt_restore (r := r) (b := fun w : Params r => w.1.1.1)
    (e := fun w => w.1.1.2) (d := fun _ => 0) (g := fun _ => 0)
    (w := fun w => pad r w.2)
  · fun_prop
  · fun_prop
  · exact contDiffAt_const
  · exact contDiffAt_const
  · exact (contDiff_pad r ∞).contDiffAt.comp p contDiffAt_snd
  · exact hp

theorem contDiffAt_arc (hp : p ∈ admissible r) (t : ℝ) :
    ContDiffAt ℝ ∞ (fun w : Params r × ℝ => arc w.1 w.2) (p, t) := by
  let g := fun w : Params r × ℝ => (((w.1.1.1.1, w.1.1.2), start w.1), w.2)
  have hg : ContDiffAt ℝ ∞ g (p, t) := by
    have hs := (contDiffAt_start hp).comp (p, t) contDiffAt_fst
    exact (((show ContDiffAt ℝ ∞ (fun w : Params r × ℝ =>
      (w.1.1.1.1, w.1.1.2)) (p, t) by fun_prop).prodMk hs).prodMk contDiffAt_snd)
  exact contDiff_flow_joint.contDiffAt.comp (p, t) hg

theorem contDiffAt_height (hp : p ∈ admissible r) (k : ι) (t : ℝ) :
    ContDiffAt ℝ ∞ (height (r := r) k) (p, t) :=
  contDiffAt_pi.mp (contDiffAt_arc hp t).fst k

theorem hasDerivAt_height (p : Params r) (k : ι) (t : ℝ) :
    HasDerivAt (fun s => height k (p, s)) (p.1.2 k * (arc p t).2 k) t :=
  (hasDerivAt_field_iff.mp (hasDerivAt_flow p.1.1.1 p.1.2 (start p) t)).1 k

theorem arc_energy (hp : p ∈ admissible r) (t : ℝ) :
    energy p.1.1.1 (arc p t) = p.1.1.2 :=
  (energy_flow p.1.1.1 p.1.2 (start p) t).trans (lift_mem_section
    (show p.2 ∈ domain p.1.1.1 p.1.1.2 r from hp)).2.2

/-- A specified time window distinguishes two different crossings.
Smoothness follows from the local uniqueness and positive velocity below.
Time windows of either sign permit reversing a flight. -/
structure Branch (r k : ι) where
  source : Set (Params r)
  window : Set ℝ
  time : Params r → ℝ
  speed : ℝ
  isOpen_source : IsOpen source
  isOpen_window : IsOpen window
  valid : source ⊆ admissible r
  freq : ∀ p ∈ source, 0 < p.1.2 k
  speed_pos : 0 < speed
  speed_lt : ∀ p ∈ source, ∀ s ∈ window, speed < (arc p s).2 k
  time_mem : ∀ p ∈ source, time p ∈ window
  unique : ∀ p ∈ source, ∀ s ∈ window, height k (p, s) = 0 ↔ time p = s

/-- Construct a branch through a given positive-velocity hit with the
window contained in any prescribed neighbourhood of its time. -/
theorem exists_branch (hp : p ∈ admissible r) (hk : 0 < p.1.2 k)
    (hx : (arc p t).1 k = 0) (hv : 0 < (arc p t).2 k)
    {W : Set ℝ} (hW : W ∈ 𝓝 t) :
    ∃ b : Branch r k, p ∈ b.source ∧ b.time p = t ∧ b.window ⊆ W := by
  obtain ⟨τ, ht, hτ, _, hu⟩ := Certificate.Event.exists_time
    (contDiffAt_height hp k t) hx (hasDerivAt_height p k t) (mul_pos hk hv).ne'
  let η := (arc p t).2 k / 2
  have hc : ContinuousAt (fun w : Params r × ℝ => (arc w.1 w.2).2 k) (p, t) :=
    (contDiffAt_pi.mp (contDiffAt_arc hp t).snd k).continuousAt
  have hfreq : ContinuousAt (fun p' : Params r => p'.1.2 k) p := by fun_prop
  have hnear : ∀ᶠ w : Params r × ℝ in 𝓝 (p, t),
      (height k w = 0 ↔ τ w.1 = w.2) ∧ η < (arc w.1 w.2).2 k ∧ w.2 ∈ W :=
    hu.and ((hc.eventually (lt_mem_nhds (half_lt_self hv))).and
      (continuousAt_snd.tendsto.eventually hW))
  obtain ⟨A, V, hoA, hA, hoV, hV, hAV⟩ := mem_nhds_prod_iff'.mp hnear
  have hgood : ∀ᶠ y in 𝓝 p, y ∈ A ∧ y ∈ admissible r ∧ 0 < y.1.2 k ∧ τ y ∈ V := by
    have hm : τ p ∈ V := by rwa [ht]
    filter_upwards [hoA.mem_nhds hA, (isOpen_admissible r).mem_nhds hp,
      hfreq.eventually (lt_mem_nhds hk), hτ.continuousAt.eventually (hoV.mem_nhds hm)]
      with y hyA hy hyk hyt
    exact ⟨hyA, hy, hyk, hyt⟩
  obtain ⟨U, hU, hoU, hpU⟩ := mem_nhds_iff.mp hgood
  refine ⟨⟨U, V, τ, η, hoU, hoV, fun y hy => (hU hy).2.1, fun y hy => (hU hy).2.2.1,
      half_pos hv, ?_, fun y hy => (hU hy).2.2.2, ?_⟩, hpU, ht, ?_⟩
  · exact fun y hy s hs => (hAV (show (y, s) ∈ A ×ˢ V from ⟨(hU hy).1, hs⟩)).2.1
  · exact fun y hy s hs => (hAV (show (y, s) ∈ A ×ˢ V from ⟨(hU hy).1, hs⟩)).1
  · exact fun s hs => (hAV (show (p, s) ∈ A ×ˢ V from ⟨hA, hs⟩)).2.2

namespace Branch

variable (b : Branch r k)

/-- The physical endpoint before deleting the arriving pair. -/
def hit (p : Params r) : State ι := arc p (b.time p)

/-- Section-to-section map in the independent coordinates. -/
def map (p : Params r) : Coords k := read k (b.hit p)

/-- Preserve the parameters when passing to the next chart. -/
def advance (p : Params r) : Params k := (p.1, b.map p)

theorem height_zero (hp : p ∈ b.source) : height k (p, b.time p) = 0 :=
  (b.unique p hp _ (b.time_mem p hp)).mpr rfl

theorem velocity_pos (hp : p ∈ b.source) : 0 < (b.hit p).2 k :=
  b.speed_pos.trans (b.speed_lt p hp _ (b.time_mem p hp))

theorem hit_mem (hp : p ∈ b.source) :
    b.hit p ∈ sectionSet p.1.1.1 p.1.1.2 k :=
  ⟨b.height_zero hp, b.velocity_pos hp, arc_energy (b.valid hp) (b.time p)⟩

theorem advance_mem (hp : p ∈ b.source) : b.advance p ∈ admissible k :=
  read_mem_domain (b.hit_mem hp)

/-- The newly recovered point is precisely the flown endpoint, so no
change of the suppressed coordinate is made at a matched join. -/
theorem start_advance (hp : p ∈ b.source) : start (b.advance p) = b.hit p :=
  lift_read (b.hit_mem hp)

theorem arc_advance (hp : p ∈ b.source) (s : ℝ) :
    arc (b.advance p) s = arc p (b.time p + s) := by
  unfold arc
  rw [b.start_advance hp, flow_add]
  rfl

/-- Smoothness follows at every point of the source. A new implicit
function at that point agrees with the original branch by uniqueness
on the fixed window. -/
theorem contDiffAt_time (hp : p ∈ b.source) : ContDiffAt ℝ ∞ b.time p := by
  obtain ⟨σ, hσ, hs, hz, _⟩ := Certificate.Event.exists_time
    (contDiffAt_height (b.valid hp) k (b.time p)) (b.height_zero hp)
    (hasDerivAt_height p k _) (mul_pos (b.freq p hp) (b.velocity_pos hp)).ne'
  apply hs.congr_of_eventuallyEq
  have hm : σ p ∈ b.window := hσ.symm ▸ b.time_mem p hp
  filter_upwards [b.isOpen_source.mem_nhds hp, hz,
    hs.continuousAt.eventually (b.isOpen_window.mem_nhds hm)] with y hy hyz hyt
  exact (b.unique y hy _ hyt).mp hyz

theorem contDiffAt_hit (hp : p ∈ b.source) : ContDiffAt ℝ ∞ b.hit p :=
  ContDiffAt.comp₂ (g := fun w : Params r × ℝ => arc w.1 w.2)
    (f₁ := id) (f₂ := b.time) (contDiffAt_arc (b.valid hp) (b.time p))
    contDiffAt_id (b.contDiffAt_time hp)

theorem contDiffAt_map (hp : p ∈ b.source) : ContDiffAt ℝ ∞ b.map p :=
  (contDiff_read k ∞).contDiffAt.comp p (b.contDiffAt_hit hp)

theorem contDiffAt_advance (hp : p ∈ b.source) : ContDiffAt ℝ ∞ b.advance p :=
  contDiffAt_fst.prodMk (b.contDiffAt_map hp)

theorem contDiffOn_time : ContDiffOn ℝ ∞ b.time b.source :=
  fun _ hp => (b.contDiffAt_time hp).contDiffWithinAt

theorem contDiffOn_map : ContDiffOn ℝ ∞ b.map b.source :=
  fun _ hp => (b.contDiffAt_map hp).contDiffWithinAt

/-- Unlike the low-velocity event, the defining function here is
position. Its slope is the positive frequency times velocity. -/
theorem fderiv_time (hp : p ∈ b.source) (d : Params r) :
    fderiv ℝ b.time p d =
      -(fderiv ℝ (fun y => height k (y, b.time p)) p d) /
        (p.1.2 k * (b.hit p).2 k) := by
  have hd : (∞ : ℕ∞ω) ≠ 0 := by simp
  have he : ∀ᶠ y in 𝓝 p, height k (y, b.time y) = 0 :=
    (b.isOpen_source.eventually_mem hp).mono fun _ hy => b.height_zero hy
  have ht : HasDerivAt (fun s => height k (p, s)) (-(-p.1.2 k) * (b.hit p).2 k) (b.time p) := by
    rw [neg_neg]
    exact hasDerivAt_height p k (b.time p)
  have hn : -p.1.2 k * (b.hit p).2 k ≠ 0 :=
    mul_ne_zero (neg_ne_zero.mpr (b.freq p hp).ne') (b.velocity_pos hp).ne'
  simpa only [neg_mul, div_neg_eq_neg_div, neg_div] using
    Certificate.Event.time_derivative
      ((contDiffAt_height (b.valid hp) k (b.time p)).differentiableAt hd)
      ht hn ((b.contDiffAt_time hp).differentiableAt hd) rfl he d

/-- Differential of the physical endpoint including the time correction. -/
theorem fderiv_hit (hp : p ∈ b.source) (d : Params r) :
    fderiv ℝ b.hit p d =
      fderiv ℝ (fun y => arc y (b.time p)) p d +
      fderiv ℝ b.time p d • field p.1.1.1 p.1.2 (b.hit p) :=
  Certificate.Event.fderiv_at_time
    ((contDiffAt_arc (b.valid hp) (b.time p)).differentiableAt (by simp))
    (hasDerivAt_flow p.1.1.1 p.1.2 (start p) (b.time p))
    ((b.contDiffAt_time hp).differentiableAt (by simp)) rfl d

/-- The coordinate projection commutes with the derivative of the hit. -/
theorem fderiv_map (hp : p ∈ b.source) (d : Params r) :
    fderiv ℝ b.map p d = read k (fderiv ℝ b.hit p d) := by
  let R : State ι →L[ℝ] Coords k :=
    { toFun := read k
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      cont := (contDiff_read k 1).continuous }
  have hh := ((b.contDiffAt_hit hp).differentiableAt (by simp)).hasFDerivAt
  exact DFunLike.congr_fun (R.hasFDerivAt.comp p hh).fderiv d

/-- At fixed parameters the branch takes independent source coordinates
to independent target coordinates. -/
def flight (a : (ℝ × ℝ) × (ι → ℝ)) (q : Coords r) : Coords k := b.map (a, q)

theorem contDiffAt_flight (hp : p ∈ b.source) :
    ContDiffAt ℝ ∞ (b.flight p.1) p.2 :=
  (b.contDiffAt_map hp).comp p.2 ((contDiffAt_const (c := p.1)).prodMk contDiffAt_id)

theorem fderiv_flight (hp : p ∈ b.source) (v : Coords r) :
    fderiv ℝ (b.flight p.1) p.2 v = fderiv ℝ b.map p (0, v) :=
  DFunLike.congr_fun
    (((b.contDiffAt_map hp).differentiableAt (by simp)).hasFDerivAt.comp p.2
      (hasFDerivAt_prodMk_right p.1 p.2)).fderiv v

variable (c : Branch k r)

/-- Reversing the motion and time lands at the original section. -/
theorem reverse_time (hp : p ∈ b.source) (hc : b.advance p ∈ c.source)
    (ht : -b.time p ∈ c.window) : c.time (b.advance p) = -b.time p := by
  apply (c.unique _ hc _ ht).mp
  unfold height
  rw [b.arc_advance hp, add_neg_cancel]
  simp only [arc, flow_zero, start, lift_x]

theorem reverse_advance (hp : p ∈ b.source) (hc : b.advance p ∈ c.source)
    (ht : -b.time p ∈ c.window) : c.advance (b.advance p) = p := by
  apply Prod.ext
  · rfl
  · change read r (arc (b.advance p) (c.time (b.advance p))) = p.2
    rw [b.reverse_time c hp hc ht, b.arc_advance hp, add_neg_cancel]
    simp only [arc, flow_zero, start, read_lift]

theorem reverse_advance_eventually (hp : p ∈ b.source) (hc : b.advance p ∈ c.source)
    (ht : -b.time p ∈ c.window) : c.advance ∘ b.advance =ᶠ[𝓝 p] id := by
  filter_upwards [b.isOpen_source.mem_nhds hp,
    (b.contDiffAt_advance hp).continuousAt.eventually (c.isOpen_source.mem_nhds hc),
    (b.contDiffAt_time hp).continuousAt.neg.eventually (c.isOpen_window.mem_nhds ht)]
    with y hy hyc hyt
  exact b.reverse_advance c hy hyc hyt

theorem reverse_flight_eventually (hp : p ∈ b.source) (hc : b.advance p ∈ c.source)
    (ht : -b.time p ∈ c.window) :
    c.flight p.1 ∘ b.flight p.1 =ᶠ[𝓝 p.2] id := by
  have hi : Tendsto (fun q => (p.1, q)) (𝓝 p.2) (𝓝 p) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  filter_upwards [hi.eventually (b.reverse_advance_eventually c hp hc ht)] with q hq
  exact congrArg Prod.snd hq

theorem reverse_flight_derivative (hp : p ∈ b.source) (hc : b.advance p ∈ c.source)
    (ht : -b.time p ∈ c.window) :
    (fderiv ℝ (c.flight p.1) (b.map p)).comp (fderiv ℝ (b.flight p.1) p.2) =
      ContinuousLinearMap.id ℝ (Coords r) := by
  have hd₁ := (b.contDiffAt_flight hp).differentiableAt (by simp)
  have hd₂ : DifferentiableAt ℝ (c.flight p.1) (b.flight p.1 p.2) :=
    (c.contDiffAt_flight hc).differentiableAt (by simp)
  have h := (b.reverse_flight_eventually c hp hc ht).fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp p.2 hd₂ hd₁, fderiv_id] at h
  exact h

/-- Physical time reversal gives the inverse branch. -/
theorem exists_reverse (hp : p ∈ b.source) (hr : 0 < p.1.2 r) :
    ∃ c : Branch k r, b.advance p ∈ c.source ∧ -b.time p ∈ c.window := by
  have hx : arc (b.advance p) (-b.time p) = start p := by
    rw [b.arc_advance hp, add_neg_cancel, arc, flow_zero]
  have hs : start p ∈ sectionSet p.1.1.1 p.1.1.2 r :=
    lift_mem_section (show p.2 ∈ domain p.1.1.1 p.1.1.2 r from b.valid hp)
  obtain ⟨c, hc, ht, _⟩ := exists_branch (b.advance_mem hp) hr
    (t := -b.time p) (by rw [hx]; exact hs.1) (by rw [hx]; exact hs.2.1) univ_mem
  exact ⟨c, hc, ht ▸ c.time_mem _ hc⟩

/-- The derivative at fixed physical parameters is invertible in the
actual unpadded source and receiving coordinates. -/
theorem isInvertible_fderiv_flight (hp : p ∈ b.source) (hr : 0 < p.1.2 r) :
    (fderiv ℝ (b.flight p.1) p.2).IsInvertible := by
  obtain ⟨d, hd, ht⟩ := b.exists_reverse hp hr
  have h := b.reverse_advance d hp hd ht
  have hw : -d.time (b.advance p) ∈ b.window := by
    rw [b.reverse_time d hp hd ht, neg_neg]
    exact b.time_mem p hp
  have hc : d.advance (b.advance p) ∈ b.source := by rwa [h]
  have hi := d.reverse_flight_derivative b hd hc hw
  have hq : d.map (b.advance p) = p.2 := congrArg Prod.snd h
  rw [hq] at hi
  exact ContinuousLinearMap.IsInvertible.of_inverse hi (b.reverse_flight_derivative d hp hd ht)

end Branch

/-- A marked full period, chosen in the original physical variables,
is a fixed point of a smooth return branch. The time remains in the
prescribed window even if there are intermediate section crossings. -/
theorem exists_periodic_branch {β P : ℝ} {h : ι → ℝ} {z : State ι}
    (hβ : 0 < β) (hr : 0 < h r) (hP : 0 < P) (hp : flow β h z P = z)
    (hz : ¬ (z.1 r = 0 ∧ z.2 r = 0)) :
    ∃ t ∈ Ico 0 P, ∃ p : Params r, ∃ b : Branch r r,
      p.1 = ((β, energy β z), h) ∧ start p = flow β h z t ∧
      p ∈ b.source ∧ b.time p = P ∧ b.window ⊆ Ioo (P / 2) (3 * P / 2) ∧
      b.map p = p.2 ∧ (fderiv ℝ (b.flight p.1) p.2).IsInvertible := by
  obtain ⟨t, ht, q, hq, hstart, hreturn⟩ := exists_periodic_mark hβ hr hP hp hz rfl
  let p : Params r := (((β, energy β z), h), q)
  have hv : p ∈ admissible r := hq
  have harc : arc p P = start p := hreturn
  have hs := lift_mem_section hq
  have hx : (arc p P).1 r = 0 := by rw [harc]; exact hs.1
  have hv' : 0 < (arc p P).2 r := by rw [harc]; exact hs.2.1
  obtain ⟨b, hb, hbP, hw⟩ := exists_branch hv (k := r) hr hx hv'
    (Ioo_mem_nhds (half_lt_self hP) (by linarith : P < 3 * P / 2))
  refine ⟨t, ht, p, b, rfl, hstart, hb, hbP, hw, ?_, b.isInvertible_fderiv_flight hb hr⟩
  change read r (arc p (b.time p)) = p.2
  rw [hbP, harc]
  exact read_lift _ _ _ _

end Kirchhoff.Modal.Mark
