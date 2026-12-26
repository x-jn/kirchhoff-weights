module

public import Kirchhoff.Cascade.TrialArc
public import Kirchhoff.Cascade.TrialMargin
public import Kirchhoff.Cascade.BandWidth

@[expose] public section

set_option linter.concreteInstances false

/-!
# Uniform short arc estimates before matching

Starting from any point of the trial box, both passive sums at each node
are close to the fixed terminal offsets. This gives positive restored
velocities. A weighted passive energy argument then bounds the variation
of both coordinates throughout the independently started arc. The resulting
freezing estimate is uniform over the truncation, the choice of a point of
the box and the observation time.
-/

noncomputable section

namespace Kirchhoff.Cascade.TrialArc

open Trial ShortArcs Modal Set Filter
open Gluing (Pair slot)

variable {N J : ℕ} {w : ℕ → ℕ} {D : Data N w Pair} {x : Table N w Pair}
  {β E a α κ T U L C m : ℝ} {s : Node N w}

/-- Extend the mode selector outside the finite table. All occurrences in
sums and inequalities are on retained labels. -/
private def idx (N : ℕ) (i : Label) : Mode N :=
  if h : i.1 ≤ N then Trial.mode i h else Trial.mode (0, Letter.F) (Nat.zero_le _)

private theorem idx_val (i : Mode N) : idx N i.val = i := by
  rw [idx, dite_eq_left (mem_allLabels.mp i.property)]
  rfl

private theorem idx_mem {i : Label} (hi : i ∈ passiveLabels N (edge s)) :
    (idx N i).val = i ∧ idx N i ∉ activeModes s := by
  obtain ⟨hi, hp⟩ := mem_passiveLabels.mp hi
  rw [idx, dite_eq_left hi, mem_activeModes]
  exact ⟨rfl, hp⟩

private theorem input_component (hx : x ∈ D.box) (β E : ℝ) (P : Pair →L[ℝ] ℝ)
    {i : Label} (hi : i ∈ passiveLabels N (edge s)) :
    Data.component P x (edge s) (index s) i =
      P (slot (inputState β E x s) (idx N i)) := by
  have hr := (mem_passiveLabels.mp hi).1
  rw [input_slot _ _ _ _ _ (idx_mem hi).2, Data.component,
    array_node hx (edge_lt s) (index_le s) hr, idx, dite_eq_left hr]
  rfl

private theorem passive_eq (s : Node N w) (f : Mode N → ℝ) :
    ∑ i ∈ (activeModes s)ᶜ, f i ^ 2 =
      Freeze.passive N (edge s) (fun i => f (idx N i)) := by
  unfold Freeze.passive
  rw [← passive_sum s (fun i => f (idx N i) ^ 2)]
  simp only [idx_val]

private theorem input_coords (hx : x ∈ D.box) (β E : ℝ) (s : Node N w)
    (i : Mode N) (hi : i ∈ (activeModes s)ᶜ) :
    |(inputState β E x s).1 i| ≤ D.R i.val.1 ∧
    |(inputState β E x s).2 i| ≤ D.R i.val.1 := by
  have hh := Finset.mem_compl.mp hi
  have h : ‖slot (inputState β E x s) i‖ ≤ D.R i.val.1 := by
    rw [input_slot _ _ _ _ _ hh]
    exact D.passive hx s i (fun h => hh ((mem_activeModes s _).mpr h))
  simpa only [slot, Prod.norm_def, Real.norm_eq_abs, max_le_iff] using h


/-- A bound in the product norm suffices for the initial weighted energy. -/
private theorem initial_W [Kirchhoff.Cascade.Growth] (hβ : 0 < β) (hE : 0 ≤ E) (ha : 0 < a) (hα : 0 < α)
    (hx : x ∈ D.box) (hR : D.R = R α J) (s : Node N w)
    (hb : 0 ≤ β - B x) (hbβ : β - B x ≤ β)
    (he : energy (β - B x) (inputState β E x s) ≤ ceiling β E)
    {ρ : Mode N → ℝ} (hρ : ∀ i : Mode N, |ρ i| ≤ U * a ^ i.val.1) :
    W (β - B x) ρ (activeModes s)ᶜ (inputState β E x s) ≤
      (β + ceiling β E + 2) * ((1 + U ^ 2) *
        (2 * ∑' l : ℕ, (1 + a ^ (2*l)) * R α J l ^ 2)) := by
  have hh := initial_W_bound hb hbβ he (activeModes s)ᶜ ρ
    (r := fun i => D.R i.val.1) (input_coords hx β E s)
  rw [hR] at hh
  have hP : 0 ≤ β + ceiling β E + 2 := by unfold ceiling; positivity
  exact hh.trans (mul_le_mul_of_nonneg_left
    (weighted_input (j₀ := J) (P := (activeModes s)ᶜ) (ρ := ρ) ha hα
      (fun i _ => hρ i)) hP)


private theorem lift_observation {s : Node N w} {r : ℕ → ℝ} {start u z : Label → ℝ}
    (h : Freeze.Observation N (edge s) a (C / 2) (fun l => 2 * r l) z u)
    (he : ∀ i ∈ passiveLabels N (edge s), start i = z i) :
    Freeze.Observation N (edge s) a C r start u where
  bound i hi := (h.bound i hi).trans_eq (by ring)
  step i hi := by
    rw [he i (slow_passive hi le_rfl (edge_lt s)).1]
    exact (h.step i hi).trans_eq (by ring)

variable {ω : Mode N → ℝ} {σ : ℕ → ℝ} {H : ℝ}

/-- The same slow-coordinate estimates hold inside a trial arc. -/
private theorem control_observations [Kirchhoff.Cascade.Growth] (h : Control β E H T ω σ x s)
    (hx : x ∈ D.box) (hR : D.R = R α J) (ha : 0 < a) (hβ : 0 < β)
    (hC : growth (β / 2) β (ceiling β E) H T ≤ C / 2)
    (hCU : (β + ceiling β E + 2) * T * growth (β / 2) β (ceiling β E) H T * U ≤ C / 2)
    (hρ : ∀ i : Mode N, |rates ω σ s i| ≤ U * (a ^ i.val.1 / a ^ gen s))
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    Freeze.Observation N (edge s) a C (R α J)
      (Data.component (ContinuousLinearMap.fst ℝ ℝ ℝ) x (edge s) (index s))
      (fun i => (localArc β E ω σ x s t).1 (idx N i)) ∧
    Freeze.Observation N (edge s) a C (R α J)
      (Data.component (ContinuousLinearMap.snd ℝ ℝ ℝ) x (edge s) (index s))
      (fun i => (localArc β E ω σ x s t).2 (idx N i)) := by
  have hp (i : Label) (hi : i ∈ passiveLabels N (edge s)) :
      ‖pair (inputState β E x s) (idx N i)‖ ≤ 2 * R α J i.1 := by
    obtain ⟨he, hn⟩ := idx_mem hi
    have hh := Data.passive_pair hx β E s (idx N i) hn
    rw [he, hR] at hh
    exact hh
  have hslow (i : Label) (hi : i.1 < edge s / 4) :
      |rates ω σ s (idx N i)| ≤ U * (a ^ i.1 / a ^ (edge s / 4)) := by
    have he := (idx_mem (slow_passive hi le_rfl (edge_lt s)).1).1
    have hh := hρ (idx N i)
    rw [he] at hh
    exact hh
  obtain ⟨hx', hv'⟩ := observations (idx N) (edge_lt s) ha (by positivity : 0 < β / 2)
    h.hb h.hbβ h.he h.hH h.hw hC hCU (r := fun l => 2 * R α J l) hp hslow ht
  exact ⟨lift_observation (s := s) hx' fun _ hi =>
            input_component hx β E (ContinuousLinearMap.fst ℝ ℝ ℝ) hi,
         lift_observation (s := s) hv' fun _ hi =>
            input_component hx β E (ContinuousLinearMap.snd ℝ ℝ ℝ) hi⟩


/-- Uniform control of the physical trajectory, including both passive
observables. The full-arc estimates apply to any time in the window. -/
structure Bounds (β E H m T ν ε : ℝ) (ω : Mode N → ℝ) (σ : ℕ → ℝ)
    (x : Table N w Pair) (s : Node N w) (η : ↥(activeModes s) → ℝ) : Prop where
  control : Control β E H T ω σ x s
  estimates : Estimates β E H m T ν ε ω σ x s η
  frozen : ∀ t ∈ Icc 0 T,
    |(∑ i ∈ (activeModes s)ᶜ, (localArc β E ω σ x s t).1 i ^ 2) - B x| +
    |(∑ i ∈ (activeModes s)ᶜ, (localArc β E ω σ x s t).2 i ^ 2) - G x| ≤ ε

private def Frozen [Kirchhoff.Cascade.Growth] (a α C ε : ℝ) (J : ℕ) (x : Table N w Pair) (s : Node N w) : Prop :=
  ∀ u v : Label → ℝ, Freeze.Observation N (edge s) a C (R α J)
      (Data.component (ContinuousLinearMap.fst ℝ ℝ ℝ) x (edge s) (index s)) u →
    Freeze.Observation N (edge s) a C (R α J)
      (Data.component (ContinuousLinearMap.snd ℝ ℝ ℝ) x (edge s) (index s)) v →
    |Freeze.passive N (edge s) u - B x| + |Freeze.passive N (edge s) v - G x| ≤ ε

variable {ν ε : ℝ} {η : ↥(activeModes s) → ℝ}

private theorem node_freeze [Kirchhoff.Cascade.Growth] (hx : x ∈ D.box) (ha : 0 < a) (hC : 1 ≤ C)
    (hX : Freeze.TrialBounds N (Trial.length w) a C (R α J)
      (Data.component (ContinuousLinearMap.fst ℝ ℝ ℝ) x))
    (hV : Freeze.TrialBounds N (Trial.length w) a C (R α J)
      (Data.component (ContinuousLinearMap.snd ℝ ℝ ℝ) x))
    (hf : Frozen a α C ε J x s) :
    |(∑ i ∈ (activeModes s)ᶜ, (x s i).1 ^ 2) - B x| +
    |(∑ i ∈ (activeModes s)ᶜ, (x s i).2 ^ 2) - G x| ≤ ε := by
  have hh := hf _ _ (hX.observe ha hC (edge_lt s) (index_le s))
    (hV.observe ha hC (edge_lt s) (index_le s))
  rw [← Data.component_passive hx _ s, ← Data.component_passive hx _ s] at hh
  exact hh

/-- A Gaussian majorant for the passive energy multiplied by its largest
possible growth factor on the whole time interval. -/
private def weight [Kirchhoff.Cascade.Growth] (a α β E H U T : ℝ) (J : ℕ) : ℝ :=
  (β + ceiling β E + 2) * ((1 + U ^ 2) *
    (2 * ∑' l : ℕ, (1 + a ^ (2*l)) * R α J l ^ 2)) *
      Real.exp (K (β / 2) (ceiling β E) H * T)

private theorem eventually_weight [Kirchhoff.Cascade.Growth] (ha : 0 < a) (hα : 0 < α) (β E H U T : ℝ)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ J : ℕ in atTop, weight a α β E H U T J < ε := by
  have ht := ((((Gaussian.W_tendsto hα ha).const_mul (2 : ℝ)).const_mul
    (1 + U ^ 2)).const_mul (β + ceiling β E + 2)).mul_const
      (Real.exp (K (β / 2) (ceiling β E) H * T))
  simp only [mul_zero, zero_mul] at ht
  exact ht.eventually_lt_const hε


/-- Uniform little-o bound for the initial passive energy, even after
multiplication by the largest allowed growth on the short time interval.
The initial hypotheses do not assume any estimate on the weighted energy. -/
theorem eventually_weighted [Kirchhoff.Cascade.Growth] (hβ : 0 < β) (hE : 0 ≤ E) (ha : 0 < a) (hα : 0 < α)
    (H U T : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ J : ℕ in atTop, ∀ {N : ℕ} {w : ℕ → ℕ} {D : Data N w Pair}
      {x : Table N w Pair} (s : Node N w) (ρ : Mode N → ℝ),
      x ∈ D.box → D.R = R α J → 0 ≤ β - B x → β - B x ≤ β →
      energy (β - B x) (inputState β E x s) ≤ ceiling β E →
      (∀ i, |ρ i| ≤ U * a ^ i.val.1) →
      W (β - B x) ρ (activeModes s)ᶜ (inputState β E x s) *
        Real.exp (K (β / 2) (ceiling β E) H * T) < ε := by
  filter_upwards [eventually_weight ha hα β E H U T hε]
    with J hw N w D x s ρ hx hR hb hbβ he hρ
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right
    (initial_W hβ hE ha hα hx hR s hb hbβ he hρ) (Real.exp_pos _).le) hw

/-- First freeze at the source, then recover the state, then apply the
weighted estimate to justify freezing throughout the outgoing arc. -/
private theorem bounds_of_frozen [Kirchhoff.Cascade.Growth] (hβ : 0 < β) (hE : 0 ≤ E) (ha : 1 ≤ a) (hα : 0 < α)
    (hU : 0 < U) (hm : 0 < m) (hν : 0 < ν) (hH : 0 ≤ H)
    (hx : x ∈ D.box) (hR : D.R = R α J)
    (hB : 0 ≤ B x ∧ B x < β / 2) (hG : G x ≤ 1)
    (hmargin : m^2 ≤ Mark.margin β E 0 0 (activeMark s) (fun i => x s i.val))
    (hε : ε ≤ 1) (hsmall : (β + E + 3) * ε ≤ m ^ 2 / 2)
    (hw : weight a α β E H U T J < 1)
    (hpos : ∀ i, 0 < rates ω σ s i)
    (hρ : ∀ i : Mode N, |rates ω σ s i| ≤ U * (a ^ i.val.1 / a ^ gen s))
    (hrange : ∀ i ∈ activeModes s, ν ≤ rates ω σ s i ∧ |rates ω σ s i| ≤ H)
    (hρη : ∀ i : ↥(activeModes s), |rates ω σ s i.val - η i| ≤ ε)
    (hC : 1 ≤ C) (hg : growth (β / 2) β (ceiling β E) H T ≤ C / 2)
    (hgu : (β + ceiling β E + 2) * T * growth (β / 2) β (ceiling β E) H T * U ≤ C / 2)
    (hX : Freeze.TrialBounds N (Trial.length w) a C (R α J)
      (Data.component (ContinuousLinearMap.fst ℝ ℝ ℝ) x))
    (hV : Freeze.TrialBounds N (Trial.length w) a C (R α J)
      (Data.component (ContinuousLinearMap.snd ℝ ℝ ℝ) x))
    (hf : Frozen a α C ε J x s) : Bounds β E H m T ν ε ω σ x s η := by
  have ha0 := zero_lt_one.trans_le ha
  have hn := node_freeze hx ha0 hC hX hV hf
  have hpx := (le_add_of_nonneg_right (abs_nonneg _)).trans hn
  have hpv := (le_add_of_nonneg_left (abs_nonneg _)).trans hn
  have hstart := (restore_bound (activeMark s) (x s) hβ.le hm hmargin
    hε hsmall hpx hpv).1
  have hb : β / 2 ≤ β - B x := by linarith only [hB.2]
  have hbβ : β - B x ≤ β := sub_le_self _ hB.1
  have hBb : B x ≤ β := by linarith only [hβ, hB.2]
  have he : energy (β - B x) (inputState β E x s) ≤ ceiling β E :=
    restored_energy_le hB.1 hBb hG hstart.le
  have hρ' (i : Mode N) : |rates ω σ s i| ≤ U * a ^ i.val.1 :=
    (hρ i).trans (mul_le_mul_of_nonneg_left
      (div_le_self (by positivity) (one_le_pow₀ ha)) hU.le)
  have hi := initial_W hβ hE ha0 hα hx hR s (sub_nonneg.mpr hBb) hbβ he hρ'
  have hc : Control β E H T ω σ x s := by
    refine ⟨hb, hbβ, hpos, he, ?_, ?_⟩
    · intro i hii
      exact (hrange i (by simpa using hii)).2
    · exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hi (Real.exp_pos _).le) hw
  have hfull (t : ℝ) (ht : t ∈ Icc 0 T) :
      |(∑ i ∈ (activeModes s)ᶜ, (localArc β E ω σ x s t).1 i ^ 2) - B x| +
      |(∑ i ∈ (activeModes s)ᶜ, (localArc β E ω σ x s t).2 i ^ 2) - G x| ≤ ε := by
    obtain ⟨h₁, h₂⟩ := control_observations hc hx hR ha0 hβ hg hgu hρ ht
    rw [passive_eq, passive_eq]
    exact hf _ _ h₁ h₂
  refine ⟨hc, ⟨activeModes_card s, hB.1, hBb, hG, hH,
    fun i hi => (hrange i hi).2, hρη, hm, hmargin, hε, hsmall, hpx, hpv, ?_,
    hν, fun k => (hrange k.val k.property).1⟩, hfull⟩
  exact fun t ht => (le_add_of_nonneg_right (abs_nonneg _)).trans (hfull t ht)


variable {Ω : Label → ℝ} {S : ℕ}

/-- Integer frequencies with generation times scaled by `S * a^j`. -/
theorem rate_eq (a : ℝ) (hΩ : Frequencies.Admissible S Ω)
    (s : Node N w) (i : Mode N) :
    rates (fun i => freq (hΩ.embedding i.val)) (fun j => S * a ^ j) s i =
      Frequencies.ρ S Ω a (gen s) i.val := by
  rw [rates, hΩ.freq_embedding]
  rfl

private theorem rate_error (ha : 0 < a) (hκ : 0 < κ) (hk : κ = Real.log a / 3)
    {ζ : ℝ} (hζ : Real.exp (-(2 * κ * J)) / 2 ≤ ζ)
    (hS : Real.exp (4 * κ * J) ≤ S) (hΩ : Frequencies.Admissible S Ω)
    (j : ℕ) (i : Label) :
    |Frequencies.ρ S Ω a j i - Ω i / a ^ j| ≤ ζ * δ κ J j ^ 2 :=
  (hΩ.scaled_delta ha hκ hk hS j i).trans
    (mul_le_mul_of_nonneg_right hζ (sq_nonneg _))

private theorem eventually_rate (hκ : 0 < κ) {ζ : ℝ} (hζ : 0 < ζ) :
    ∀ᶠ J : ℕ in atTop, Real.exp (-(2 * κ * J)) / 2 ≤ ζ := by
  have ht : Tendsto (fun J : ℕ => Real.exp (-(2 * κ * J))) atTop (nhds 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp (Tendsto.const_mul_atTop
      (by positivity : 0 < 2 * κ) tendsto_natCast_atTop_atTop)
  filter_upwards [ht.eventually_le_const (show 0 < ζ * 2 by positivity)] with J hJ
  exact (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr hJ

private theorem rounded_coord [Kirchhoff.Cascade.Growth] (hx : x ∈ D.box) (ha : 0 < a) (hU : 0 < U)
    (hR : D.R = R α J) (hc : 0 ≤ D.C) {c : ℝ} (hcc : D.C ≤ c)
    (hC : c * (3 * U / 2) ≤ C) (hρ : D.ρ = Frequencies.ρ S Ω a)
    (hΩ : Frequencies.Admissible S Ω)
    (hl : ∀ i : Label, L * a ^ i.1 ≤ Ω i) (hu : ∀ i : Label, Ω i ≤ U * a ^ i.1)
    {P : Pair →L[ℝ] ℝ} (hP : ∀ y, |P y| ≤ ‖y‖) :
    Freeze.TrialBounds N (Trial.length w) a C (R α J) (Data.component P x) := by
  rw [← hR]
  exact (Data.rounded_trialBounds hP hx ha hc hρ hΩ hl hu).mono ha
    ((mul_le_mul_of_nonneg_right hcc (by positivity)).trans hC)

private theorem eventually_small (hκ : 0 < κ) (hβ : 0 < β) (hE : 0 ≤ E)
    (hm : 0 < m) :
    ∀ᶠ J : ℕ in atTop, ∀ j, δ κ J j ^ 2 ≤ 1 ∧
      (β + E + 3) * δ κ J j ^ 2 ≤ m ^ 2 / 2 := by
  have hc : 0 < β + E + 3 := by positivity
  filter_upwards [eventually_ge_atTop 1, Gaussian.delta_small hκ
    (show 0 < m ^ 2 / 2 / (β + E + 3) by positivity),
      eventually_marginScale hκ hβ.le hE hm] with J hJ hδ hd j
  have hs := sq_le (hd j).nonneg (hd j).unit
  refine ⟨hs.trans (hd j).unit, ?_⟩
  rw [mul_comm]
  exact (le_div_iff₀ hc).mp (hs.trans (hδ j))


/-- All constants are fixed before the truncation, the rounded frequencies,
the table and its node are chosen. The reference margin and slow constant
are uniform properties of the prescribed trial data. The bound on the step
count is the one produced by the waiting window. The relative error is arbitrarily small. -/
theorem eventually_bounds_small [Kirchhoff.Cascade.Growth] [Speed a] (ha : 1 < a) (hα : 0 < α) (hκ : 0 < κ)
    (hk : κ = Real.log a / 3) (hβ : 0 < β) (hE : 0 ≤ E)
    (hm : 0 < m) (hL : 0 < L) (hU : 0 < U) (T c : ℝ) {ζ : ℝ}
    (hζ : 0 < ζ) (hζ₁ : ζ ≤ 1) :
    ∀ᶠ J : ℕ in atTop, ∀ {N S : ℕ} {w : ℕ → ℕ} {Ω : Label → ℝ}
      {D : Data N w Pair} {x : Table N w Pair},
      Real.exp (4 * κ * J) ≤ S →
      ∀ (hΩ : Frequencies.Admissible S Ω),
      (∀ i : Label, L * a ^ i.1 ≤ Ω i) → (∀ i : Label, Ω i ≤ U * a ^ i.1) →
      (∀ p, (Trial.length w p : ℝ) ≤ 11 * Cascade.H J (p / 4)) →
      D.ρ = Frequencies.ρ S Ω a → D.R = R α J → D.δ = δ κ J →
      0 ≤ D.α → 0 ≤ D.C → D.C ≤ c → x ∈ D.box → ∀ s : Node N w,
      2*m^2 ≤ Mark.margin β E 0 0 (activeMark s) (fun i => D.ref s i.val) →
      Bounds β E (3 * U / 2 * a) m T (L / 2) (ζ * δ κ J (gen s) ^ 2)
        (fun i => freq (hΩ.embedding i.val)) (fun j => S * a ^ j) x s
        (fun i => Ω i.val.val / a ^ gen s) := by
  let H₀ := 3 * U / 2 * a
  let V := 3 * U / 2
  let g := growth (β / 2) β (ceiling β E) H₀ T
  let C := max (max 11 (c * V)) (max (2 * g) (2 * ((β + ceiling β E + 2) * T * g * V)))
  have h₁₁ : 11 ≤ C := (le_max_left ..).trans (le_max_left ..)
  have hC : 1 ≤ C := le_trans (by norm_num) h₁₁
  have hcV : c * V ≤ C := (le_max_right ..).trans (le_max_left ..)
  have hCg : 2 * g ≤ C := (le_max_left ..).trans (le_max_right ..)
  have hCgV : 2 * ((β + ceiling β E + 2) * T * g * V) ≤ C :=
    (le_max_right ..).trans (le_max_right ..)
  have ha0 := zero_lt_one.trans ha
  filter_upwards [Freeze.offsets_small hα hβ,
    Freeze.offsets_small hα (show (0 : ℝ) < 2 by norm_num),
    Freeze.uniform_freeze hα ha hκ hk hC hζ, eventually_marginScale hκ hβ.le hE hm,
    eventually_weight ha0 hα β E H₀ V T zero_lt_one, eventually_small hκ hβ hE hm, eventually_rate hκ hζ]
    with J hB hG freeze hmargin hw hsmall hrate N S w Ω D x hS hΩ hl hu hlen hρ hR hδ hαD hc hcc hx s href
  have hX := rounded_coord hx ha0 hU hR hc hcc hcV hρ hΩ hl hu
    (P := ContinuousLinearMap.fst ℝ ℝ ℝ)
    (by intro y; exact (Real.norm_eq_abs y.1) ▸ (norm_fst_le y))
  have hV := rounded_coord hx ha0 hU hR hc hcc hcV hρ hΩ hl hu
    (P := ContinuousLinearMap.snd ℝ ℝ ℝ)
    (by intro y; exact (Real.norm_eq_abs y.2) ▸ (norm_snd_le y))
  have hG' : G x ≤ 1 := by
    have h : G x < 2 / 2 := (hG hV).2
    linarith
  have hD : MarginScale β E m (D.δ (gen s)) := hδ.symm ▸ hmargin (gen s)
  have hM := Data.ideal_margin hx s hβ.le hE hαD hD href
  have hT (p : ℕ) (_ : p < 4 * N) :
      (Trial.length w p : ℝ) ≤ C * Cascade.H J (p / 4) :=
    (hlen p).trans (mul_le_mul_of_nonneg_right h₁₁ (Gaussian.H_nonneg J _))
  have hδζ : ζ * δ κ J (gen s) ^ 2 ≤ δ κ J (gen s) ^ 2 :=
    mul_le_of_le_one_left (sq_nonneg _) hζ₁
  have hsmall' : (β + E + 3) * (ζ * δ κ J (gen s) ^ 2) ≤ m ^ 2 / 2 :=
    (mul_le_mul_of_nonneg_left hδζ (by positivity)).trans (hsmall _).2
  refine bounds_of_frozen hβ hE ha.le hα (by unfold V; positivity : 0 < V) hm
    (by positivity) (by positivity) hx hR (hB hX) hG' hM (hδζ.trans (hsmall _).1) hsmall' hw
    ?_ ?_ ?_ ?_ hC ?_ ?_ hX hV ?_
  · intro i
    rw [rate_eq]
    exact hΩ.rho_pos ha0 _ _
  · intro i
    rw [rate_eq, abs_of_pos (hΩ.rho_pos ha0 _ _)]
    exact (hΩ.scaled_shape ha0 _ _ (hl _) (hu _)).2
  · intro i hi
    rw [rate_eq]
    exact hΩ.active_bound ha.le hL hU (hl _) (hu _) ((mem_activeModes s _).mp hi)
  · intro i
    rw [rate_eq]
    exact rate_error ha0 hκ hk hrate hS hΩ _ _
  · change g ≤ C / 2
    linarith only [hCg]
  · change (β + ceiling β E + 2) * T * g * V ≤ C / 2
    linarith only [hCgV]
  · intro u v h₁ h₂
    have hh := freeze hT hX hV (edge_lt s) (index_le s) h₁ h₂
    exact hh


/-- The square-scale bound used in the matching equations. -/
theorem eventually_bounds [Kirchhoff.Cascade.Growth] [Speed a] (ha : 1 < a) (hα : 0 < α) (hκ : 0 < κ)
    (hk : κ = Real.log a / 3) (hβ : 0 < β) (hE : 0 ≤ E)
    (hm : 0 < m) (hL : 0 < L) (hU : 0 < U) (T c : ℝ) :
    ∀ᶠ J : ℕ in atTop, ∀ {N S : ℕ} {w : ℕ → ℕ} {Ω : Label → ℝ}
      {D : Data N w Pair} {x : Table N w Pair},
      Real.exp (4 * κ * J) ≤ S →
      ∀ (hΩ : Frequencies.Admissible S Ω),
      (∀ i : Label, L * a ^ i.1 ≤ Ω i) → (∀ i : Label, Ω i ≤ U * a ^ i.1) →
      (∀ p, (Trial.length w p : ℝ) ≤ 11 * Cascade.H J (p / 4)) →
      D.ρ = Frequencies.ρ S Ω a → D.R = R α J → D.δ = δ κ J →
      0 ≤ D.α → 0 ≤ D.C → D.C ≤ c → x ∈ D.box → ∀ s : Node N w,
      2*m^2 ≤ Mark.margin β E 0 0 (activeMark s) (fun i => D.ref s i.val) →
      Bounds β E (3 * U / 2 * a) m T (L / 2) (δ κ J (gen s) ^ 2)
        (fun i => freq (hΩ.embedding i.val)) (fun j => S * a ^ j) x s
        (fun i => Ω i.val.val / a ^ gen s) := by
  simpa only [one_mul] using
    eventually_bounds_small ha hα hκ hk hβ hE hm hL hU T c zero_lt_one le_rfl

/-- Quantitative recovery of the omitted velocity and initial active state. -/
theorem Estimates.start (h : Estimates β E H m T ν ε ω σ x s η) :
    m / 2 < (inputState β E x s).2 (markMode s) ∧
    ‖restrict (activeModes s) (inputState β E x s) -
      Mark.restore β E 0 0 (activeMark s) (fun i => x s i.val)‖ ≤
      (β + E + 3) / m * ε :=
  (restore_bound (activeMark s) (x s) (h.hB.trans h.hb) h.hm h.hmargin
    h.hε h.hsmall h.hx h.hv).2

/-- Comparison holds for the entire active solution at equal times, in
addition to the estimate at the variable stopping time. -/
theorem Estimates.active (h : Estimates β E H m T ν ε ω σ x s η)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    let f := localArc β E ω σ x s t
    let g := ideal β E x s η t
    let A := activeFactor β (ceiling β E) H T ((β + E + 3) / m)
    ‖restrict (activeModes s) f - g‖ ≤ A * ε ∧
    |Modal.coeff (β - B x) f - Modal.coeff β g| ≤ (6 * (ceiling β E + 2) * A + 1) * ε := by
  have he := restored_energy_le h.hB h.hb h.hG h.positive.le
  have he' := (ideal_energy ((sq_nonneg m).trans h.hmargin)).le.trans
    (show E ≤ ceiling β E by unfold ceiling; linarith [sq_nonneg β])
  exact active_comparison h.hA h.hB h.hb he he' h.hH h.hρ
    ((abs_nonneg _).trans h.hx) h.hρη h.hfreeze h.start.2 ht

/-- Both the phase norm and the change of a passive phase are controlled
by the prescribed radius, even at an interior time. -/
theorem Control.passive (h : Control β E H T ω σ x s)
    (hβ : 0 < β) (hx : x ∈ D.box) {i : Mode N} (hi : i ∉ activeModes s)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    let f := localArc β E ω σ x s t
    let g := growth (β / 2) β (ceiling β E) H T
    ‖pair f i‖ ≤ 2 * g * D.R i.val.1 ∧
    ‖pair f i - pair (inputState β E x s) i‖ ≤
      (2 * (β + ceiling β E + 2) * T * g) * rates ω σ s i * D.R i.val.1 := by
  have hμ := half_pos hβ
  have hp := Data.passive_pair hx β E s i hi
  have hstep := pair_variation hμ h.hb h.hbβ h.he h.hH h.hw i hp ht
  rw [abs_of_pos (h.hρ i)] at hstep
  exact ⟨(pair_bound hμ h.hb h.hbβ h.he h.hH h.hw i hp ht).trans_eq (by ring),
    hstep.trans_eq (by ring)⟩

/-- First and second derivatives of the common coefficient on each
independently started trial arc. -/
theorem Control.coefficient (h : Control β E H T ω σ x s)
    (hβ : 0 < β) {t : ℝ} (ht : t ∈ Icc 0 T) :
    let f := localArc β E ω σ x s t
    let c := Modal.coeff (β - B x) f
    β / 2 ≤ c ∧ c ≤ β + ceiling β E + 1 ∧
    |dc (rates ω σ s) f| ≤ M (β / 2) (ceiling β E) H ∧
    |ddc (β - B x) (rates ω σ s) f| ≤ 2 * ShortArcs.J (ceiling β E) H :=
  coefficient_bounds (half_pos hβ) h.hb h.hbβ h.he h.hH h.hw ht

end Kirchhoff.Cascade.TrialArc
