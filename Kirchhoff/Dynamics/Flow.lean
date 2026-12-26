module

public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.Calculus.Deriv.Shift
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The finite Kirchhoff flow

The phase space uses the displacement multiplied by its frequency in the
first component and the velocity in the second. The conserved quantity is
twice the mechanical energy. The quartic term bounds every energy level,
even when the constant term of the coefficient is negative.
-/

noncomputable section

open Set Metric Filter
open scoped ContDiff Nat NNReal Topology

namespace Kirchhoff.Modal

/-- Modal coordinates (displacement times frequency, velocity). -/
abbrev State (ι : Type*) := (ι → ℝ) × (ι → ℝ)

variable {ι : Type*} [Fintype ι]

/-- The common coefficient of the finite system. -/
def coeff (β : ℝ) (z : State ι) : ℝ := β + ∑ i, z.1 i ^ 2

/-- Twice the energy. -/
def energy (β : ℝ) (z : State ι) : ℝ :=
  (∑ i, z.2 i ^ 2) + β * (∑ i, z.1 i ^ 2) + (∑ i, z.1 i ^ 2) ^ 2 / 2

/-- The autonomous, unforced right hand side. -/
def field (β : ℝ) (h : ι → ℝ) (z : State ι) : State ι :=
  (fun i => h i * z.2 i, fun i => -h i * coeff β z * z.1 i)

variable {β : ℝ} {h : ι → ℝ} {z : State ι} {u : ℝ → State ι} {t : ℝ}

theorem contDiff_coeff (β : ℝ) (n : WithTop ℕ∞) :
    ContDiff ℝ n (coeff (ι := ι) β) := by
  unfold coeff
  fun_prop

theorem contDiff_energy (β : ℝ) (n : WithTop ℕ∞) :
    ContDiff ℝ n (energy (ι := ι) β) := by
  unfold energy
  fun_prop

theorem contDiff_field (β : ℝ) (h : ι → ℝ) (n : WithTop ℕ∞) :
    ContDiff ℝ n (field β h) := by
  unfold field coeff
  fun_prop

theorem contDiff_field_joint (n : WithTop ℕ∞) :
    ContDiff ℝ n (fun p : (ℝ × (ι → ℝ)) × State ι => field p.1.1 p.1.2 p.2) := by
  unfold field coeff
  fun_prop

/-- The vector equation and the individual modal equations are equivalent. -/
theorem hasDerivAt_field_iff :
    HasDerivAt u (field β h (u t)) t ↔
      (∀ i, HasDerivAt (fun s => (u s).1 i) (h i * (u t).2 i) t) ∧
      (∀ i, HasDerivAt (fun s => (u s).2 i) (-h i * coeff β (u t) * (u t).1 i) t) := by
  constructor
  · intro hu
    have hx : HasDerivAt (fun s => (u s).1) (field β h (u t)).1 t :=
      (ContinuousLinearMap.fst ℝ (ι → ℝ) (ι → ℝ)).hasFDerivAt.comp_hasDerivAt t hu
    have hv : HasDerivAt (fun s => (u s).2) (field β h (u t)).2 t :=
      (ContinuousLinearMap.snd ℝ (ι → ℝ) (ι → ℝ)).hasFDerivAt.comp_hasDerivAt t hu
    exact ⟨hasDerivAt_pi.mp hx, hasDerivAt_pi.mp hv⟩
  · rintro ⟨hx, hv⟩
    have hx' : HasDerivAt (fun s => (u s).1) (field β h (u t)).1 t := hasDerivAt_pi.mpr hx
    have hv' : HasDerivAt (fun s => (u s).2) (field β h (u t)).2 t := hasDerivAt_pi.mpr hv
    exact hx'.prodMk hv'

/-- The cancellation between the kinetic and potential terms is pointwise. -/
theorem hasDerivAt_energy (hu : HasDerivAt u (field β h (u t)) t) :
    HasDerivAt (fun s => energy β (u s)) 0 t := by
  obtain ⟨hx, hv⟩ := hasDerivAt_field_iff.mp hu
  let d := ∑ i, 2 * (u t).1 i * (h i * (u t).2 i)
  have hS : HasDerivAt (fun s => ∑ i, (u s).1 i ^ 2) d t := by
    simpa [d] using HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => (hx i).fun_pow 2)
  have hV : HasDerivAt (fun s => ∑ i, (u s).2 i ^ 2) (-coeff β (u t) * d) t := by
    dsimp only [d]
    rw [Finset.mul_sum]
    apply HasDerivAt.fun_sum
    intro i _
    convert (hv i).fun_pow 2 using 1
    norm_num
    ring
  convert (hV.add (hS.const_mul β)).add ((hS.fun_pow 2).div_const 2) using 1
  · rfl
  norm_num [coeff]
  ring

/-- A common bound for all coordinates on an energy level. -/
theorem norm_le_energy_bound (β : ℝ) (z : State ι) :
    ‖z‖ ≤ energy β z + β ^ 2 + (β - 1) ^ 2 + 1 := by
  let X := ∑ i, z.1 i ^ 2
  let V := ∑ i, z.2 i ^ 2
  let R := energy β z + β ^ 2 + (β - 1) ^ 2 + 1
  have hv : 0 ≤ V := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hV : V + 1 ≤ R := by
    change V + 1 ≤ V + β * X + X ^ 2 / 2 + β ^ 2 + (β - 1) ^ 2 + 1
    nlinarith [sq_nonneg (X + β), sq_nonneg (β - 1)]
  have hX : X + 1 ≤ R := by
    change X + 1 ≤ V + β * X + X ^ 2 / 2 + β ^ 2 + (β - 1) ^ 2 + 1
    nlinarith [sq_nonneg (X + β - 1), sq_nonneg (β - 1)]
  have hR : 0 ≤ R := by linarith
  have aux (f : ι → ℝ) (hf : (∑ i, f i ^ 2) + 1 ≤ R) : ‖f‖ ≤ R := by
    apply (pi_norm_le_iff_of_nonneg hR).mpr
    intro i
    have hi : f i ^ 2 ≤ ∑ j, f j ^ 2 :=
      Finset.single_le_sum (fun j _ => sq_nonneg (f j)) (Finset.mem_univ i)
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> nlinarith [sq_nonneg (f i - 1), sq_nonneg (f i + 1)]
  exact max_le (aux z.1 hX) (aux z.2 hV)

/-- Energy conservation on any interval, including a partial trajectory. -/
theorem energy_eqOn_open {s : Set ℝ} (hs : IsOpen s) (hc : IsPreconnected s)
    (hu : ∀ t ∈ s, HasDerivAt u (field β h (u t)) t)
    {t₀ : ℝ} (ht : t ∈ s) (h₀ : t₀ ∈ s) : energy β (u t) = energy β (u t₀) := by
  exact hs.is_const_of_deriv_eq_zero hc (f := fun s => energy β (u s))
    (fun t h => (hasDerivAt_energy (hu t h)).differentiableAt.differentiableWithinAt)
    (fun t h => (hasDerivAt_energy (hu t h)).deriv) ht h₀

section Continuation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : E → E} {f g : ℝ → E} {s : Set ℝ} {t₀ : ℝ}

/-- A locally Lipschitz autonomous field has at most one integral curve
with a given initial value on a time interval. Compactness of the two
arcs gives the required common Lipschitz constant. -/
theorem eqOn_of_locallyLipschitz (hF : LocallyLipschitz F) (hs : OrdConnected s)
    (hf : ∀ t ∈ s, HasDerivAt f (F (f t)) t)
    (hg : ∀ t ∈ s, HasDerivAt g (F (g t)) t)
    (ht₀ : t₀ ∈ s) (heq : f t₀ = g t₀) : EqOn f g s := by
  have aux {a b : ℝ} (hab : Icc a b ⊆ s) (h : f a = g a ∨ f b = g b) :
      EqOn f g (Icc a b) := by
    have hfc : ContinuousOn f (Icc a b) :=
      HasDerivAt.continuousOn fun t ht => hf t (hab ht)
    have hgc : ContinuousOn g (Icc a b) :=
      HasDerivAt.continuousOn fun t ht => hg t (hab ht)
    let C := f '' Icc a b ∪ g '' Icc a b
    have hc : IsCompact C := (isCompact_Icc.image_of_continuousOn hfc).union
      (isCompact_Icc.image_of_continuousOn hgc)
    obtain ⟨K, hK⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hc
      hF.locallyLipschitzOn
    rcases h with ha | hb
    · exact ODE_solution_unique_of_mem_Icc_right (v := fun _ => F) (s := fun _ => C)
        (fun _ _ => hK) hfc
        (fun t ht => (hf t (hab (Ico_subset_Icc_self ht))).hasDerivWithinAt)
        (fun _ ht => Or.inl (mem_image_of_mem _ (Ico_subset_Icc_self ht))) hgc
        (fun t ht => (hg t (hab (Ico_subset_Icc_self ht))).hasDerivWithinAt)
        (fun _ ht => Or.inr (mem_image_of_mem _ (Ico_subset_Icc_self ht))) ha
    · exact ODE_solution_unique_of_mem_Icc_left (v := fun _ => F) (s := fun _ => C)
        (fun _ _ => hK) hfc
        (fun t ht => (hf t (hab (Ioc_subset_Icc_self ht))).hasDerivWithinAt)
        (fun _ ht => Or.inl (mem_image_of_mem _ (Ioc_subset_Icc_self ht))) hgc
        (fun t ht => (hg t (hab (Ioc_subset_Icc_self ht))).hasDerivWithinAt)
        (fun _ ht => Or.inr (mem_image_of_mem _ (Ioc_subset_Icc_self ht))) hb
  intro t ht
  rcases le_total t₀ t with h | h
  · exact aux (hs.out ht₀ ht) (Or.inl heq) (right_mem_Icc.mpr h)
  · exact aux (hs.out ht ht₀) (Or.inr heq) (left_mem_Icc.mpr h)

variable [FiniteDimensional ℝ E]

/-- A uniform local existence time over an entire closed ball. -/
theorem uniform_local_trajectories (hF : ContDiff ℝ 1 F) {R : ℝ} (hR : 0 ≤ R) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ, ∀ y : E, ‖y‖ ≤ R →
      ∃ g : ℝ → E, g t = y ∧ ∀ s ∈ ball t ε, HasDerivAt g (F (g s)) s := by
  let a : ℝ≥0 := ⟨R + 1, by linarith⟩
  let r : ℝ≥0 := ⟨R, hR⟩
  have hc : IsCompact (closedBall (0 : E) a) := isCompact_closedBall _ _
  obtain ⟨K, hK⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hc
    hF.locallyLipschitz.locallyLipschitzOn
  obtain ⟨C, hC⟩ := hc.exists_bound_of_continuousOn hF.continuous.continuousOn
  let L : ℝ≥0 := ⟨max C 0, le_max_right _ _⟩
  let ε : ℝ := 1 / (L + 1 : ℝ)
  have hε : 0 < ε := by unfold ε; positivity
  refine ⟨ε, hε, fun t y hy => ?_⟩
  let τ : Icc (t - ε) (t + ε) := ⟨t, by constructor <;> linarith⟩
  have hpl : IsPicardLindelof (fun _ => F) τ 0 a r L K := by
    refine IsPicardLindelof.of_time_independent
      (fun x hx => le_trans (hC x hx) (le_max_left _ _)) hK ?_
    change (L : ℝ) * max (t + ε - t) (t - (t - ε)) ≤ R + 1 - R
    rw [add_sub_cancel_left, sub_sub_cancel, max_self, add_sub_cancel_left]
    rw [show ε = 1 / (L + 1 : ℝ) from rfl, ← mul_div_assoc, mul_one,
      div_le_one (by positivity : (0 : ℝ) < ↑L + 1)]
    linarith
  obtain ⟨g, hgt, hg⟩ := hpl.exists_eq_forall_mem_Icc_hasDerivWithinAt
    (show y ∈ closedBall 0 (r : ℝ) from mem_closedBall_zero_iff.mpr hy)
  refine ⟨g, hgt, fun s hs => ?_⟩
  rw [Real.ball_eq_Ioo] at hs
  exact (hg s (Ioo_subset_Icc_self hs)).hasDerivAt (Icc_mem_nhds hs.1 hs.2)

/-- Extend a finite-dimensional trajectory by showing that its reachable
times form a nonempty open and closed set. A common a priori bound on
the arcs through the initial value gives a uniform extension time. -/
theorem exists_global_of_bounded (hF : ContDiff ℝ 1 F) {x : E} {R : ℝ} (hx : ‖x‖ ≤ R)
    (hB : ∀ (s : Set ℝ) (u : ℝ → E), IsOpen s → IsPreconnected s → 0 ∈ s →
      u 0 = x → (∀ t ∈ s, HasDerivAt u (F (u t)) t) → ∀ t ∈ s, ‖u t‖ ≤ R) :
    ∃ u : ℝ → E, u 0 = x ∧ ∀ t, HasDerivAt u (F (u t)) t := by
  classical
  let A := {t : ℝ | ∃ (s : Set ℝ) (u : ℝ → E), IsOpen s ∧ IsPreconnected s ∧
      0 ∈ s ∧ t ∈ s ∧ u 0 = x ∧ ∀ t ∈ s, HasDerivAt u (F (u t)) t}
  obtain ⟨ε, hε, hloc⟩ := uniform_local_trajectories hF ((norm_nonneg x).trans hx)
  have hc (t : ℝ) : IsPreconnected (ball t ε) := by
    rw [Real.ball_eq_Ioo]
    exact isPreconnected_Ioo
  have hne : 0 ∈ A := by
    obtain ⟨u, hu0, hu⟩ := hloc 0 x hx
    exact ⟨_, u, isOpen_ball, hc 0, mem_ball_self hε, mem_ball_self hε, hu0, hu⟩
  have hop : IsOpen A := by
    apply isOpen_iff_mem_nhds.mpr
    rintro t ⟨s, u, hs, hsc, hs0, hst, hu0, hu⟩
    exact mem_of_superset (hs.mem_nhds hst) fun t ht =>
      ⟨s, u, hs, hsc, hs0, ht, hu0, hu⟩
  have hcl : IsClosed A := by
    apply isClosed_of_closure_subset
    intro r hr
    obtain ⟨t, ⟨s, u, hs, hsc, hs0, hst, hu0, hu⟩, hrt⟩ :=
      Metric.mem_closure_iff.mp hr ε hε
    obtain ⟨v, hvt, hv⟩ := hloc t (u t) (hB s u hs hsc hs0 hu0 hu t hst)
    have hm : t ∈ ball t ε := mem_ball_self hε
    have heq : EqOn u v (s ∩ ball t ε) :=
      eqOn_of_locallyLipschitz hF.locallyLipschitz
        (hsc.ordConnected.inter (hc t).ordConnected)
        (fun t ht => hu t ht.1) (fun t ht => hv t ht.2) ⟨hst, hm⟩ hvt.symm
    let w := s.piecewise u v
    have heqw : EqOn w u s := piecewise_eqOn _ _ _
    have heqw' : EqOn w v (ball t ε) := by
      intro y hy
      by_cases hys : y ∈ s
      · exact (heqw hys).trans (heq ⟨hys, hy⟩)
      · exact piecewise_eq_of_notMem _ _ _ hys
    refine ⟨s ∪ ball t ε, w, hs.union isOpen_ball, hsc.union t hst hm (hc t),
      Or.inl hs0, Or.inr hrt, (heqw hs0).trans hu0, ?_⟩
    rintro y (hy | hy)
    · rw [heqw hy]
      exact (hu y hy).congr_of_eventuallyEq (heqw.eventuallyEq_of_mem (hs.mem_nhds hy))
    · rw [heqw' hy]
      exact (hv y hy).congr_of_eventuallyEq
        (heqw'.eventuallyEq_of_mem (isOpen_ball.mem_nhds hy))
  have hall : ∀ t, t ∈ A := by
    rw [(show IsClopen A from ⟨hcl, hop⟩).eq_univ ⟨0, hne⟩]
    exact fun _ => mem_univ _
  dsimp only [A, Set.mem_ofPred_eq] at hall
  choose s u hs hsc hs0 hst hu0 hu using hall
  let U := fun t => u t t
  refine ⟨U, hu0 0, fun t => ?_⟩
  have hlocEq : EqOn U (u t) (s t) := by
    intro y hy
    exact eqOn_of_locallyLipschitz hF.locallyLipschitz
      ((hsc y).ordConnected.inter (hsc t).ordConnected)
      (fun v hv => hu y v hv.1) (fun v hv => hu t v hv.2)
      ⟨hs0 y, hs0 t⟩ ((hu0 y).trans (hu0 t).symm) ⟨hst y, hy⟩
  exact (hu t t (hst t)).congr_of_eventuallyEq
    (hlocEq.eventuallyEq_of_mem ((hs t).mem_nhds (hst t)))

end Continuation

/-- Every finite collection of modes has a unique global integral curve
through every phase point. There is no sign restriction on the frequencies. -/
theorem existsUnique_solution (β : ℝ) (h : ι → ℝ) (z : State ι) :
    ∃! u : ℝ → State ι, u 0 = z ∧ ∀ t, HasDerivAt u (field β h (u t)) t := by
  have hf := contDiff_field β h 1
  obtain ⟨v, hv0, hv⟩ := exists_global_of_bounded hf (norm_le_energy_bound β z)
    (by
      intro s u hs hc h₀ hu₀ hu t ht
      have hE := energy_eqOn_open hs hc hu ht h₀
      rw [hu₀] at hE
      exact (norm_le_energy_bound β (u t)).trans (by rw [hE]))
  refine ⟨v, ⟨hv0, hv⟩, fun u hu => ?_⟩
  exact funext fun t => eqOn_of_locallyLipschitz hf.locallyLipschitz ordConnected_univ
    (fun t _ => hu.2 t) (fun t _ => hv t) (mem_univ 0) (hu.1.trans hv0.symm) (mem_univ t)

/-- The finite Kirchhoff flow, with initial time zero. -/
def flow (β : ℝ) (h : ι → ℝ) (z : State ι) : ℝ → State ι :=
  (existsUnique_solution β h z).exists.choose

@[simp] theorem flow_zero (β : ℝ) (h : ι → ℝ) (z : State ι) : flow β h z 0 = z :=
  (existsUnique_solution β h z).exists.choose_spec.1

theorem hasDerivAt_flow (β : ℝ) (h : ι → ℝ) (z : State ι) (t : ℝ) :
    HasDerivAt (flow β h z) (field β h (flow β h z t)) t :=
  (existsUnique_solution β h z).exists.choose_spec.2 t

theorem flow_unique (hu₀ : u 0 = z) (hu : ∀ t, HasDerivAt u (field β h (u t)) t) :
    u = flow β h z :=
  (existsUnique_solution β h z).unique ⟨hu₀, hu⟩ ⟨flow_zero β h z, hasDerivAt_flow β h z⟩

/-- Uniqueness holds on any interval on which a comparison curve is given. -/
theorem eqOn_flow {s : Set ℝ} (hs : OrdConnected s) (hs0 : 0 ∈ s)
    (hu₀ : u 0 = z) (hu : ∀ t ∈ s, HasDerivAt u (field β h (u t)) t) :
    EqOn u (flow β h z) s :=
  eqOn_of_locallyLipschitz (contDiff_field β h 1).locallyLipschitz hs
    hu (fun t _ => hasDerivAt_flow β h z t) hs0 (hu₀.trans (flow_zero β h z).symm)

@[simp] theorem energy_flow (β : ℝ) (h : ι → ℝ) (z : State ι) (t : ℝ) :
    energy β (flow β h z t) = energy β z := by
  simpa using energy_eqOn_open isOpen_univ isPreconnected_univ
    (fun t _ => hasDerivAt_flow β h z t) (mem_univ t) (mem_univ 0)

theorem flow_add (β : ℝ) (h : ι → ℝ) (z : State ι) (s t : ℝ) :
    flow β h z (s + t) = flow β h (flow β h z s) t := by
  exact congrFun (flow_unique (u := fun t => flow β h z (s + t))
    (by simp) fun t => (hasDerivAt_flow β h z (s + t)).comp_const_add s t) t

theorem contDiff_flow (β : ℝ) (h : ι → ℝ) (z : State ι) :
    ContDiff ℝ ∞ (flow β h z) := by
  have hd : Differentiable ℝ (flow β h z) :=
    fun t => (hasDerivAt_flow β h z t).differentiableAt
  rw [contDiff_infty]
  intro n
  induction n with
  | zero => simpa using hd.continuous
  | succ n ih =>
    rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_deriv]
    refine ⟨hd, by simp, ?_⟩
    rw [show deriv (flow β h z) = field β h ∘ flow β h z from
      funext fun t => (hasDerivAt_flow β h z t).deriv]
    exact (contDiff_field β h n).comp ih

/-- The flow map at fixed time is inverted by changing the sign of time. -/
theorem flow_neg (β : ℝ) (h : ι → ℝ) (z : State ι) (t : ℝ) :
    flow β h (flow β h z t) (-t) = z := by
  rw [← flow_add, add_neg_cancel, flow_zero]

/-- A mode with zero initial amplitude remains identically zero. Freeze
its frequency, apply uniqueness and then undo the freezing. -/
theorem flow_pair_zero (β : ℝ) (h : ι → ℝ) (z : State ι) (i : ι)
    (hz : z.1 i = 0 ∧ z.2 i = 0) (t : ℝ) :
    (flow β h z t).1 i = 0 ∧ (flow β h z t).2 i = 0 := by
  classical
  let k : ι → ℝ := fun j => if j = i then 0 else h j
  let v := flow β k z
  have hk : k i = 0 := ite_eq_left rfl
  have hx (s : ℝ) : HasDerivAt (fun r => (v r).1 i) 0 s := by
    simpa [v, hk] using (hasDerivAt_field_iff.mp (hasDerivAt_flow β k z s)).1 i
  have hy (s : ℝ) : HasDerivAt (fun r => (v r).2 i) 0 s := by
    simpa [v, hk] using (hasDerivAt_field_iff.mp (hasDerivAt_flow β k z s)).2 i
  have hconst (s : ℝ) : (v s).1 i = 0 ∧ (v s).2 i = 0 := by
    constructor
    · exact (is_const_of_deriv_eq_zero (fun s => (hx s).differentiableAt)
        (fun s => (hx s).deriv) s 0).trans (by simpa [v] using hz.1)
    · exact (is_const_of_deriv_eq_zero (fun s => (hy s).differentiableAt)
        (fun s => (hy s).deriv) s 0).trans (by simpa [v] using hz.2)
  have heq : v = flow β h z := by
    apply flow_unique (flow_zero β k z)
    intro s
    have hf : field β h (v s) = field β k (v s) := by
      ext j <;> by_cases hj : j = i
      all_goals simp [field, hj, k, (hconst s).1, (hconst s).2]
    rw [hf]
    exact hasDerivAt_flow β k z s
  rw [← heq]
  exact hconst t

/-- No initially nonzero modal pair can hit the origin, including at
crossings of either coordinate axis. -/
theorem flow_pair_zero_iff (β : ℝ) (h : ι → ℝ) (z : State ι) (i : ι) (t : ℝ) :
    (flow β h z t).1 i = 0 ∧ (flow β h z t).2 i = 0 ↔ z.1 i = 0 ∧ z.2 i = 0 := by
  constructor
  · intro hp
    simpa only [flow_neg] using flow_pair_zero β h (flow β h z t) i hp (-t)
  · exact fun hz => flow_pair_zero β h z i hz t

/-- The integral identity holds with either orientation of the time interval. -/
theorem integral_field_flow (β : ℝ) (h : ι → ℝ) (z : State ι) (a b : ℝ) :
    (∫ t in a..b, field β h (flow β h z t)) = flow β h z b - flow β h z a :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => hasDerivAt_flow β h z t)
    (((contDiff_field β h 1).continuous.comp
      (contDiff_flow β h z).continuous).intervalIntegrable a b)

/-- Componentwise integral equations for passing to a limit in each mode. -/
theorem integral_flow_coordinates (β : ℝ) (h : ι → ℝ) (z : State ι) (i : ι) (a b : ℝ) :
    (∫ t in a..b, h i * (flow β h z t).2 i) =
      (flow β h z b).1 i - (flow β h z a).1 i ∧
    (∫ t in a..b, -h i * coeff β (flow β h z t) * (flow β h z t).1 i) =
      (flow β h z b).2 i - (flow β h z a).2 i := by
  have hc := (contDiff_flow β h z).continuous
  have hcoef : Continuous (fun t => coeff β (flow β h z t)) :=
    (contDiff_coeff β 1).continuous.comp hc
  constructor
  · refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ => (hasDerivAt_field_iff.mp (hasDerivAt_flow β h z t)).1 i) ?_
    apply Continuous.intervalIntegrable
    fun_prop
  · refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ => (hasDerivAt_field_iff.mp (hasDerivAt_flow β h z t)).2 i) ?_
    apply Continuous.intervalIntegrable
    fun_prop

end Kirchhoff.Modal
