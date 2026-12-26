module

public import Kirchhoff.Cascade.Bands
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Independent frequency factors

The independent parameters are indexed by the two letters and a generation residue.
A bad test is measurable in all parameters and countable along its spectator axis.
Fubini removes all such tests at once, including coincidences of distinct frequencies.
Periodicity turns pointwise noncoincidence into a uniform relative gap.
-/

noncomputable section

namespace Kirchhoff.Cascade.Factors

open MeasureTheory MeasureTheory.Measure Set Function Filter Letter

/-- Fubini's theorem with one variable parameter. Translating along its axis
lets us avoid choosing an enumeration of the other coordinates. -/
theorem ae_avoid_axis {ι : Type*} [Fintype ι] [DecidableEq ι]
    {s : Set (ι → ℝ)} (i : ι) (hm : MeasurableSet s)
    (hc : ∀ b, Set.Countable {r : ℝ | update b i r ∈ s}) :
    ∀ᵐ b ∂volume, b ∉ s := by
  have hu (b : ι → ℝ) (r : ℝ) : b + Pi.single i r = update b i (b i + r) := by
    ext j
    by_cases h : j = i
    · subst j
      simp
    · simp [Pi.single_eq_of_ne h, update_of_ne h]
  have hcont : Continuous (fun x : (ι → ℝ) × ℝ => x.1 + Pi.single i x.2) :=
    continuous_fst.add ((continuous_single i).comp continuous_snd)
  have hq : ∀ᵐ b : ι → ℝ ∂volume, ∀ᵐ r : ℝ ∂volume, b + Pi.single i r ∉ s := by
    refine Eventually.of_forall fun b => ?_
    rw [ae_iff]
    simp only [not_not, hu]
    exact ((hc b).preimage (add_right_injective (b i))).measure_zero volume
  have hm' : MeasurableSet {x : (ι → ℝ) × ℝ | x.1 + Pi.single i x.2 ∉ s} :=
    hm.compl.preimage hcont.measurable
  obtain ⟨r, hr⟩ := ((ae_ae_comm (p := fun b r => b + Pi.single i r ∉ s) hm').mp hq).exists
  rw [← map_add_right_ae (volume : Measure (ι → ℝ)) (Pi.single i r), eventually_map]
  exact hr

/-- Exactly two independent real parameters per residue. -/
abbrev Values (p : ℕ) := (Fin p × Letter) → ℝ

theorem slot_count (p : ℕ) : Fintype.card (Fin p × Letter) = 2 * p := by
  simp [Nat.mul_comm]

/-- Open admissible box, chosen before making any exclusions. -/
def box {p : ℕ} (lo hi : ℝ) : Set (Values p) := {b | ∀ i, b i ∈ Ioo lo hi}

theorem isOpen_box {p : ℕ} (lo hi : ℝ) : IsOpen (box (p := p) lo hi) := by
  rw [box, ofPred_forall]
  exact isOpen_iInter_of_finite fun i => isOpen_Ioo.preimage (continuous_apply i)

theorem box_pos {p : ℕ} {lo hi : ℝ} (h : lo < hi) :
    0 < volume (box (p := p) lo hi) := by
  obtain ⟨r, hr⟩ := exists_between h
  exact (isOpen_box lo hi).measure_pos volume ⟨fun _ => r, fun _ => hr⟩

variable {p K : ℕ} [NeZero p] {a f g lo hi : ℝ}

/-- The independent slot of a frequency. -/
def slot (p : ℕ) [NeZero p] (i : Label) : Fin p × Letter := (Fin.ofNat p i.1, i.2)

theorem slot_period (i : Label) : slot p (i.1 + p, i.2) = slot p i := by
  exact Prod.ext (Fin.ext (Nat.add_mod_right i.1 p)) rfl

theorem slot_ne_active {m : ℕ} {i j : Label} (hp : 2 * K + 6 < p)
    (hm : m ∈ bands K i) (hj : j ∈ activeAt m) : slot p i ≠ slot p j := by
  intro he
  apply passive_slot_ne hp hm hj
  exact congrArg (fun s : Fin p × Letter => (s.1.val, s.2)) he

/-- The spectral multiplier of the letter. -/
def base (f g : ℝ) : Letter → ℝ
  | F => f
  | G => g

theorem base_bounds (hfg : f < g) (d : Letter) : f ≤ base f g d ∧ base f g d ≤ g := by
  cases d <;> simp [base, hfg.le]

/-- The ideal frequency of label `i`. -/
def Ω (a f g : ℝ) (b : Values p) (i : Label) : ℝ :=
  a ^ i.1 * base f g i.2 * b (slot p i)

theorem measurable_Ω (a f g : ℝ) (i : Label) : Measurable (fun b : Values p => Ω a f g b i) :=
  measurable_const.mul (measurable_pi_apply (slot p i))


theorem continuous_Ω (a f g : ℝ) (i : Label) : Continuous (fun b : Values p => Ω a f g b i) :=
  continuous_const.mul (continuous_apply (slot p i))

theorem Ω_bounds (ha : 0 < a) (hf : 0 < f) (hfg : f < g)
    (hlo : 0 < lo) {b : Values p} (hb : b ∈ box lo hi) (i : Label) :
    f * lo * a ^ i.1 ≤ Ω a f g b i ∧ Ω a f g b i ≤ g * hi * a ^ i.1 := by
  obtain ⟨hd, he⟩ := base_bounds hfg i.2
  obtain ⟨hl, hu⟩ := hb (slot p i)
  rw [Ω, mul_assoc (a ^ i.1), mul_comm (a ^ i.1)]
  exact ⟨mul_le_mul_of_nonneg_right (mul_le_mul hd hl.le hlo.le (hf.le.trans hd))
      (pow_pos ha _).le,
    mul_le_mul_of_nonneg_right (mul_le_mul he hu.le (hlo.trans hl).le (hf.trans hfg).le)
      (pow_pos ha _).le⟩

theorem Ω_pos (ha : 0 < a) (hf : 0 < f) (hfg : f < g)
    (hlo : 0 < lo) {b : Values p} (hb : b ∈ box lo hi) (i : Label) :
    0 < Ω a f g b i :=
  (mul_pos (mul_pos hf hlo) (pow_pos ha i.1)).trans_le (Ω_bounds ha hf hfg hlo hb i).1

/-- Holding the other factors fixed, a collision of different slots determines at
most one value of the factor being varied. -/
theorem ae_Ω_ne_of_slot_ne (ha : 0 < a) (hf : 0 < f) (hfg : f < g)
    {i j : Label} (hij : slot p i ≠ slot p j) :
    ∀ᵐ b : Values p ∂volume, Ω a f g b i ≠ Ω a f g b j := by
  refine ae_avoid_axis (slot p i)
    (measurableSet_eq_fun (measurable_Ω a f g i) (measurable_Ω a f g j)) ?_
  intro b
  apply Set.Subsingleton.countable
  have hd := hf.trans_le (base_bounds hfg i.2).1
  intro x hx y hy
  simp only [Ω, mem_ofPred_eq, update_self, update_of_ne hij.symm] at hx hy
  exact mul_left_cancel₀ (mul_pos (pow_pos ha i.1) hd).ne' (hx.trans hy.symm)

/-- The same slot may recur in different generations, in which case the factor
is common and strict growth already forbids equality. -/
theorem ae_injective (ha : 1 < a) (hf : 0 < f) (hfg : f < g) (hlo : 0 < lo) :
    ∀ᵐ b : Values p ∂volume, b ∈ box lo hi → Injective (Ω a f g b) := by
  have hh : ∀ᵐ b : Values p ∂volume, ∀ i j : Label, slot p i ≠ slot p j →
      Ω a f g b i ≠ Ω a f g b j := by
    refine ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => ae_all_iff.mpr fun hij => ?_
    exact ae_Ω_ne_of_slot_ne (zero_lt_one.trans ha) hf hfg hij
  filter_upwards [hh] with b h
  intro hb i j he
  have hs : slot p i = slot p j := by_contra fun hn => h i j hn he
  have hd : i.2 = j.2 := congrArg (fun s : Fin p × Letter => s.2) hs
  have h1 := hlo.trans (hb (slot p j)).1
  have h2 := hf.trans_le (base_bounds hfg j.2).1
  rw [Ω, Ω, hs, hd] at he
  exact Prod.ext ((pow_right_strictMono₀ ha).injective
    (mul_right_cancel₀ h2.ne' (mul_right_cancel₀ h1.ne' he))) hd


/-- A width depending only on the enclosing box. Enlarging this width keeps
all pairs outside the band separated by a factor greater than two. -/
theorem exists_width {L : ℝ} (ha : 1 < a) (hL : 0 < L) (U : ℝ) :
    ∃ K : ℕ, 1 ≤ K ∧ ∀ i j : ℕ, i + K ≤ j → 2 * (U * a ^ i) < L * a ^ j := by
  have ha0 := zero_lt_one.trans ha
  obtain ⟨r, hr⟩ := pow_unbounded_of_one_lt (2 * U / L) ha
  refine ⟨r+1, Nat.succ_pos _, fun i j hij => ?_⟩
  have hx := (div_lt_iff₀ hL).mp hr
  rw [mul_comm (a ^ r)] at hx
  calc
    2 * (U * a ^ i) = (2 * U) * a ^ i := (mul_assoc ..).symm
    _ < L * a ^ r * a ^ i := mul_lt_mul_of_pos_right hx (pow_pos ha0 _)
    _ = L * a ^ (r+i) := by rw [mul_assoc, pow_add]
    _ ≤ L * a ^ j := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ha.le (by omega)) hL.le

private theorem gap_of_finite {S : Type*} [Fintype S] [Nonempty S]
    (x y : S → ℝ) (hx : ∀ s, 0 < x s) :
    ∃ η : ℝ, 0 < η ∧ η ≤ 1 / 2 ∧
      ∀ s, x s ≠ y s → η * max (x s) (y s) ≤ |x s - y s| := by
  let r (s : S) := if x s = y s then 1 else |x s - y s| / max (x s) (y s)
  have hm (s : S) : 0 < max (x s) (y s) := (hx s).trans_le (le_max_left ..)
  have hr (s : S) : 0 < r s := by
    by_cases he : x s = y s
    · simp [r, he]
    · rw [show r s = _ from ite_eq_right he]
      exact div_pos (abs_sub_pos.mpr he) (hm s)
  obtain ⟨s, _, hs⟩ := Finset.exists_min_image Finset.univ r Finset.univ_nonempty
  refine ⟨min (r s) (1 / 2), lt_min (hr s) (by norm_num), min_le_right .., fun t ht => ?_⟩
  apply (le_div_iff₀ (hm t)).mp
  have hu := hs t (Finset.mem_univ t)
  exact (min_le_left ..).trans (by simpa only [r, ite_eq_right ht] using hu)

/-- Uniform relative separation follows from injectivity and periodic factors.
For a bounded difference of generations the two rescaled frequencies depend
only on two slots and that difference. -/
theorem uniform_gap (ha : 1 < a) (hf : 0 < f) (hfg : f < g) (hlo : 0 < lo)
    {b : Values p} (hb : b ∈ box lo hi) (hinj : Injective (Ω a f g b)) :
    ∃ η : ℝ, 0 < η ∧ ∀ i j : Label, i ≠ j →
      η * max (Ω a f g b i) (Ω a f g b j) ≤ |Ω a f g b i - Ω a f g b j| := by
  have ha0 := zero_lt_one.trans ha
  have hpos := Ω_pos ha0 hf hfg hlo hb
  have hbounds := Ω_bounds ha0 hf hfg hlo hb
  obtain ⟨m, _, hm⟩ := exists_width ha (mul_pos hf hlo) (g * hi)
  let S := (Fin p × Letter) × (Fin p × Letter) × Fin (m+1)
  let : Nonempty S := ⟨(slot p (0,F), slot p (0,F), 0)⟩
  let x (s : S) := base f g s.1.2 * b s.1
  let y (s : S) := a ^ s.2.2.val * base f g s.2.1.2 * b s.2.1
  have hx (s : S) : 0 < x s :=
    mul_pos (hf.trans_le (base_bounds hfg s.1.2).1) (hlo.trans (hb s.1).1)
  obtain ⟨η, hη, hη', hδ⟩ := gap_of_finite x y hx
  have hordered (i j : Label) (hij : i ≠ j) (hle : i.1 ≤ j.1) :
      η * max (Ω a f g b i) (Ω a f g b j) ≤ |Ω a f g b i - Ω a f g b j| := by
    by_cases hn : j.1 < i.1 + m
    · let s : S := (slot p i, slot p j, ⟨j.1-i.1, by omega⟩)
      have hx' : Ω a f g b i = a ^ i.1 * x s := mul_assoc ..
      have hy' : Ω a f g b j = a ^ i.1 * y s := by
        change a ^ j.1 * base f g j.2 * b (slot p j) =
          a ^ i.1 * (a ^ (j.1-i.1) * base f g j.2 * b (slot p j))
        rw [← mul_assoc, ← mul_assoc, ← pow_add, Nat.add_sub_of_le hle]
      have hs : x s ≠ y s := by
        intro he
        exact hinj.ne hij (by rw [hx', hy', he])
      have hp := pow_pos ha0 i.1
      rw [hx', hy', ← mul_max_of_nonneg _ _ hp.le, ← mul_sub, abs_mul, abs_of_pos hp,
        mul_left_comm η]
      exact mul_le_mul_of_nonneg_left (hδ s hs) hp.le
    · have hsep : 2 * Ω a f g b i < Ω a f g b j :=
        (mul_le_mul_of_nonneg_left (hbounds i).2 (by norm_num : (0 : ℝ) ≤ 2)).trans_lt
          ((hm i.1 j.1 (le_of_not_gt hn)).trans_le (hbounds j).1)
      have hlt : Ω a f g b i < Ω a f g b j := by linarith [hpos i]
      rw [max_eq_right hlt.le, abs_of_neg (sub_neg.mpr hlt)]
      exact (mul_le_mul_of_nonneg_right hη' (hpos j).le).trans (by linarith)
  refine ⟨η, hη, fun i j hij => ?_⟩
  rcases le_total i.1 j.1 with h|h
  · exact hordered i j hij h
  · rw [max_comm, abs_sub_comm]
    exact hordered j i hij.symm h


/-- A single passive test. The exceptional set can depend on the parameters of
the active system, but is unchanged when the spectator alone varies. Only
measurability on the admissible box is required. -/
theorem ae_avoid_test (hp : 2 * K + 6 < p) (ha : 0 < a) (hf : 0 < f)
    (hfg : f < g) {m : ℕ} {i : Label} (hm : m ∈ bands K i) {r : ℝ} (hr : 0 < r)
    {bad : Values p → Set ℝ}
    (hc : ∀ b ∈ box lo hi, (bad b).Countable)
    (he : ∀ b ∈ box lo hi, ∀ b' ∈ box lo hi,
      (∀ j ∈ activeAt m, b (slot p j) = b' (slot p j)) → bad b = bad b')
    (hM : MeasurableSet {b : box (p := p) lo hi | r * Ω a f g b.val i ∈ bad b.val}) :
    ∀ᵐ b : Values p ∂volume, b ∈ box lo hi → r * Ω a f g b i ∉ bad b := by
  let s := {b : Values p | r * Ω a f g b i ∈ bad b}
  have hs : MeasurableSet (box lo hi ∩ s) := by
    rw [← Subtype.image_preimage_coe, (MeasurableEmbedding.subtypeVal
      (isOpen_box lo hi).measurableSet).measurableSet_image]
    exact hM
  suffices ht : ∀ᵐ b : Values p ∂volume, b ∉ box lo hi ∩ s from
    ht.mono fun _ hn h1 h2 => hn ⟨h1, h2⟩
  apply ae_avoid_axis (slot p i) hs
  intro b
  let u (t : ℝ) := update b (slot p i) t
  by_cases hx : ∃ x : ℝ, u x ∈ box lo hi
  · obtain ⟨x, hx⟩ := hx
    have hd := hf.trans_le (base_bounds hfg i.2).1
    have hn : r * (a ^ i.1 * base f g i.2) ≠ 0 :=
      (mul_pos hr (mul_pos (pow_pos ha _) hd)).ne'
    refine ((hc (u x) hx).preimage (mul_right_injective₀ hn)).mono ?_
    intro t ht
    change u t ∈ box lo hi ∩ s at ht
    have hb : bad (u t) = bad (u x) := by
      apply he (u t) ht.1 (u x) hx
      intro j hj
      have hh := (slot_ne_active hp hm hj).symm
      simp [u, update_of_ne hh]
    have hρ : r * Ω a f g (u t) i ∈ bad (u t) := ht.2
    rw [hb] at hρ
    simpa only [Ω, u, update_self, mul_assoc, mem_preimage] using hρ
  · refine Set.countable_empty.mono ?_
    exact fun t ht => False.elim (hx ⟨t, ht.1⟩)


/-- Simultaneous choice for a countable family of passive exclusions. A test can
index any sign branch, edge, spectator and choice of return. One parameter vector
works for the entire infinite itinerary and hence for all its truncations. -/
theorem choose {γ : Type*} [Countable γ] (hp : 2 * K + 6 < p)
    (ha : 1 < a) (hf : 0 < f) (hfg : f < g) (hlo : 0 < lo) (hhi : lo < hi)
    (edge : γ → ℕ) (label : γ → Label) (scale : γ → ℝ)
    (bad : γ → Values p → Set ℝ)
    (hband : ∀ t, edge t ∈ bands K (label t)) (hscale : ∀ t, 0 < scale t)
    (hcount : ∀ t, ∀ b ∈ box lo hi, (bad t b).Countable)
    (hactive : ∀ t, ∀ b ∈ box lo hi, ∀ b' ∈ box lo hi,
      (∀ j ∈ activeAt (edge t), b (slot p j) = b' (slot p j)) → bad t b = bad t b')
    (hmeas : ∀ t, MeasurableSet {b : box (p := p) lo hi |
      scale t * Ω a f g b.val (label t) ∈ bad t b.val}) :
    ∃ b : Values p, b ∈ box lo hi ∧
      (∀ t, scale t * Ω a f g b (label t) ∉ bad t b) ∧
      Injective (Ω a f g b) ∧
      (∀ i : Label, f * lo * a ^ i.1 ≤ Ω a f g b i ∧ Ω a f g b i ≤ g * hi * a ^ i.1) ∧
      ∃ η : ℝ, 0 < η ∧ ∀ i j : Label, i ≠ j →
        η * max (Ω a f g b i) (Ω a f g b j) ≤ |Ω a f g b i - Ω a f g b j| := by
  have ha0 := zero_lt_one.trans ha
  have htests : ∀ᵐ b : Values p ∂volume, ∀ t, b ∈ box lo hi →
      scale t * Ω a f g b (label t) ∉ bad t b :=
    ae_all_iff.mpr fun t => ae_avoid_test hp ha0 hf hfg (hband t) (hscale t)
      (hcount t) (hactive t) (hmeas t)
  have hinj := ae_injective (p := p) (hi := hi) ha hf hfg hlo
  obtain ⟨b, hb, ht, h⟩ := exists_mem_of_measure_ne_zero_of_ae (box_pos hhi).ne'
    (ae_restrict_of_ae (htests.and hinj))
  exact ⟨b, hb, fun t => ht t hb, h hb, Ω_bounds ha0 hf hfg hlo hb,
    uniform_gap ha hf hfg hlo hb (h hb)⟩

end Kirchhoff.Cascade.Factors
