module

public import Damping.ArcsDelta

@[expose] public section

/-!
# Input distance and the section constraint

The low coordinate is omitted from the metric on a section. We use
the exact energy identity and the sign of the low velocity to recover
the missing coordinate. This avoids entering the velocity difference
as an independent hypothesis in the two-arc estimate.
-/

noncomputable section

namespace Damping.Arcs

open Set

variable {ι : Type*} {I B A : Finset ι} {β H T r t s X Y D m : ℝ} {W ρ d L : ι → ℝ}
  {x v y w : ι → ℝ → ℝ}

theorem Bounded.amp_le (h : Bounded I β H T r W ρ d x v)
    {i : ι} (hi : i ∈ I) (ht : t ∈ Icc 0 T) : amp (x i t) (v i t) ≤ H := by
  refine (sq_le_sq₀ (amp_nonneg _ _) h.toWindow.pos.le).mp ?_
  have hx : x i t ^ 2 ≤ mass I x t := Finset.single_le_sum
    (f := fun j => x j t ^ 2) (fun _ _ => sq_nonneg _) hi
  have hv : v i t ^ 2 ≤ mass I v t := Finset.single_le_sum
    (f := fun j => v j t ^ 2) (fun _ _ => sq_nonneg _) hi
  rw [sq H]
  exact (amp_sq_le _ _).trans ((add_le_add hx hv).trans (h.phase_le ht))

theorem Bounded.envelope_le (h : Bounded I β H T r W ρ d x v)
    (h' : Bounded I β H T r W ρ d y w) {i : ι} (hi : i ∈ I) :
    envelope x v y w i ≤ 2 * H := by
  rw [two_mul]
  exact add_le_add (h.amp_le hi (left_mem_Icc.mpr h.time))
    (h'.amp_le hi (left_mem_Icc.mpr h'.time))

theorem mass_distance (hL : ∀ i ∈ B, 1 ≤ L i) (x v y w : ι → ℝ → ℝ) :
    |mass B x 0 - mass B y 0| ≤ distance B L x v y w ∧
    |mass B v 0 - mass B w 0| ≤ distance B L x v y w := by
  have hi (i : ι) := phase_sq_sub
    (le_refl (amp (x i 0) (v i 0) + amp (y i 0) (w i 0)))
    (le_refl (amp (x i 0 - y i 0) (v i 0 - w i 0)))
  have hd := distance_dominates hL x v y w
  unfold mass
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  exact ⟨(Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum fun i _ => (hi i).1).trans hd),
    (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum fun i _ => (hi i).2).trans hd)⟩

theorem potential_change (hβ : 0 ≤ β) (hX : 0 ≤ X) (hY : 0 ≤ Y)
    (hx : β + X ≤ H) (hy : β + Y ≤ H) (hd : |X-Y| ≤ D) :
    |potential β X - potential β Y| ≤ H * D := by
  rw [show potential β X - potential β Y = (β + (X+Y)/2) * (X-Y) by
    unfold potential; ring, abs_mul]
  have hu : |β + (X+Y)/2| ≤ H := by
    rw [abs_of_nonneg (by positivity)]
    linarith only [hx, hy]
  exact mul_le_mul hu hd (abs_nonneg _) ((abs_nonneg _).trans hu)


theorem Bounded.sub_coeff (h : Bounded I β H T r W ρ d x v)
    (hB : B ⊆ I) (ht : t ∈ Icc 0 T) : β + mass B x t ≤ ceiling H :=
  (add_le_add le_rfl (mass_subset_le hB x t)).trans (h.control.upper t ht)

theorem Bounded.parameter_initial (h : Bounded I β H T r W ρ d x v)
    (h' : Bounded I β H T r W ρ d y w) (hB : B ⊆ I)
    (hL : ∀ i ∈ B, 1 ≤ L i) :
    ‖parameter I B β x v 0 - parameter I B β y w 0‖ ≤
      |energy I β x v 0 - energy I β y w 0| + (1 + ceiling H) * distance B L x v y w := by
  have h₀ := left_mem_Icc.mpr h.time
  obtain ⟨hx, hv⟩ := mass_distance hL x v y w
  have hd := (abs_nonneg _).trans hx
  have hC := h.control.pos.le
  have hp := potential_change h.beta.le (mass_nonneg _ _ _) (mass_nonneg _ _ _)
    (h.sub_coeff hB h₀) (h'.sub_coeff hB h₀) hx
  apply Arcs.amp_le
  · change |β + mass B x 0 - (β + mass B y 0)| ≤ _
    rw [add_sub_add_left_eq_sub]
    exact hx.trans ((le_mul_of_one_le_left hd (le_add_of_nonneg_right hC)).trans
      (le_add_of_nonneg_left (abs_nonneg _)))
  · change |activeEnergy I B β x v 0 - activeEnergy I B β y w 0| ≤ _
    rw [activeEnergy, activeEnergy, sub_sub_sub_comm,
      sub_sub_sub_comm (energy I β x v 0) (mass B v 0) (energy I β y w 0)]
    exact (abs_sub _ _).trans ((add_le_add
      ((abs_sub _ _).trans (add_le_add le_rfl hv)) hp).trans_eq (by ring))


section Erase

variable [DecidableEq ι] {i : ι}

theorem mass_erase (hi : i ∈ I) (x : ι → ℝ → ℝ) (t : ℝ) :
    mass (I.erase i) x t + x i t ^ 2 = mass I x t :=
  Finset.sum_erase_add _ _ hi

theorem distance_erase (hi : i ∈ I) (L : ι → ℝ) (x v y w : ι → ℝ → ℝ) :
    distance (I.erase i) L x v y w +
      L i * envelope x v y w i * deviation x v y w i = distance I L x v y w :=
  Finset.sum_erase_add _ _ hi

theorem low_identity (hi : i ∈ I) (hx : x i 0 = 0) (hy : y i 0 = 0)
    (v w : ι → ℝ → ℝ) (β : ℝ) :
    v i 0 ^ 2 - w i 0 ^ 2 =
      (energy I β x v 0 - energy I β y w 0) -
        (mass (I.erase i) v 0 - mass (I.erase i) w 0) -
        (potential β (mass (I.erase i) x 0) - potential β (mass (I.erase i) y 0)) := by
  rw [energy, energy, ← mass_erase hi x, ← mass_erase hi v, ← mass_erase hi y,
    ← mass_erase hi w, hx, hy]
  norm_num
  ring

theorem Bounded.low_delta (h : Bounded I β H T r W ρ d x v)
    (h' : Bounded I β H T r W ρ d y w) (hL : ∀ j ∈ I, 1 ≤ L j)
    (hi : i ∈ I) (hx : x i 0 = 0) (hy : y i 0 = 0)
    (hm : 0 < m) (hv : m ≤ |v i 0 + w i 0|) :
    deviation x v y w i ≤
      (|energy I β x v 0 - energy I β y w 0| +
        (1 + ceiling H) * distance (I.erase i) L x v y w) / m := by
  have h₀ := left_mem_Icc.mpr h.time
  have hsub := Finset.erase_subset i I
  obtain ⟨hX, hV⟩ := mass_distance (fun j hj => hL j (hsub hj)) x v y w
  have hp := potential_change h.beta.le (mass_nonneg _ _ _) (mass_nonneg _ _ _)
    (h.sub_coeff hsub h₀) (h'.sub_coeff hsub h₀) hX
  rw [deviation, amp_eq, hx, hy, sub_self, abs_zero, max_eq_right (abs_nonneg _),
    le_div_iff₀ hm, mul_comm]
  refine (mul_le_mul_of_nonneg_right hv (abs_nonneg _)).trans ?_
  rw [← abs_mul, ← sq_sub_sq, low_identity hi hx hy]
  exact (abs_sub _ _).trans ((add_le_add
    ((abs_sub _ _).trans (add_le_add le_rfl hV)) hp).trans_eq (by ring))


theorem distance_union (hBA : Disjoint B A) (L : ι → ℝ)
    (x v y w : ι → ℝ → ℝ) :
    distance (B ∪ A) L x v y w = distance B L x v y w + distance A L x v y w :=
  Finset.sum_union hBA

omit [DecidableEq ι] in
theorem Bounded.active_distance (h : Bounded I β H T r W ρ d x v)
    (h' : Bounded I β H T r W ρ d y w) (hA : A ⊆ I) (hc : A.card ≤ 3)
    (hL : ∀ j ∈ A, L j = 1) (hD : 0 ≤ D)
    (ha : ∀ j ∈ A, deviation x v y w j ≤ D) :
    distance A L x v y w ≤ 6 * H * D := by
  have hH := h.toWindow.pos.le
  have hsum : distance A L x v y w ≤ ∑ _ ∈ A, 2 * H * D := by
    refine Finset.sum_le_sum ?_
    intro j hj
    rw [hL j hj, one_mul]
    exact mul_le_mul (h.envelope_le h' (hA hj)) (ha j hj)
      (deviation_nonneg _ _ _ _ _) (by positivity)
  rw [Finset.sum_const, nsmul_eq_mul] at hsum
  have hcard : (A.card : ℝ) ≤ 3 := by exact_mod_cast hc
  exact hsum.trans ((mul_le_mul_of_nonneg_right hcard
    (show 0 ≤ 2 * H * D by positivity)).trans_eq (by ring))

/-- The quantity Δ from the paper. D bounds the chart distance in the
max norm. The low coordinate is omitted. -/
def sectionDelta (I B : Finset ι) (β : ℝ) (L : ι → ℝ)
    (x v y w : ι → ℝ → ℝ) (D : ℝ) :=
  D + |energy I β x v 0 - energy I β y w 0| + distance B L x v y w

def rootLip (H m : ℝ) := 1 + (1 + (1 + ceiling H) * (1 + 6 * H)) / m

def initialLip (H m : ℝ) := 1 + 6 * H * rootLip H m

/-- Local section hypotheses on actual pairs. The orientation enters
through the lower bound on the sum of the two low velocities. -/
structure OnSection (B A : Finset ι) (L : ι → ℝ) (x v y w : ι → ℝ → ℝ)
    (i : ι) (m D : ℝ) : Prop where
  disjoint : Disjoint B A
  card : A.card ≤ 3
  low : i ∈ A
  weight : ∀ j ∈ A, L j = 1
  positive : 0 < m
  position : x i 0 = 0
  position' : y i 0 = 0
  speed : m ≤ |v i 0 + w i 0|
  nonneg : 0 ≤ D
  chart : ∀ j ∈ A.erase i, deviation x v y w j ≤ D

theorem OnSection.parts (p : OnSection B A L x v y w i m D)
    (hL : ∀ j ∈ B, 0 ≤ L j) (β : ℝ) :
    D ≤ sectionDelta (B ∪ A) B β L x v y w D ∧
    |energy (B ∪ A) β x v 0 - energy (B ∪ A) β y w 0| ≤
      sectionDelta (B ∪ A) B β L x v y w D ∧
    distance B L x v y w ≤ sectionDelta (B ∪ A) B β L x v y w D := by
  have hp := distance_nonneg hL x v y w
  unfold sectionDelta
  exact ⟨(le_add_of_nonneg_right (abs_nonneg _)).trans (le_add_of_nonneg_right hp),
    (le_add_of_nonneg_left p.nonneg).trans (le_add_of_nonneg_right hp),
    le_add_of_nonneg_left (add_nonneg p.nonneg (abs_nonneg _))⟩


theorem OnSection.erased (p : OnSection B A L x v y w i m D)
    (h : Bounded (B ∪ A) β H T r W ρ d x v)
    (h' : Bounded (B ∪ A) β H T r W ρ d y w)
    (hL : Scale (B ∪ A) H r W ρ d L) :
    distance ((B ∪ A).erase i) L x v y w ≤
      (1 + 6 * H) * sectionDelta (B ∪ A) B β L x v y w D := by
  have hB : i ∉ B := fun hi => Finset.disjoint_left.mp p.disjoint hi p.low
  have he : (B ∪ A).erase i = B ∪ (A.erase i) := by
    ext j
    by_cases hj : j = i
    · simp [hj, hB]
    · simp [hj]
  rw [he, distance_union (Disjoint.mono_right (Finset.erase_subset _ _) p.disjoint)]
  have hsub : A.erase i ⊆ B ∪ A := (Finset.erase_subset _ _).trans Finset.subset_union_right
  have hc : (A.erase i).card ≤ 3 :=
    (Finset.card_le_card (Finset.erase_subset _ _)).trans p.card
  have ha := h.active_distance h' hsub hc
    (fun j hj => p.weight j (Finset.erase_subset _ _ hj)) p.nonneg p.chart
  obtain ⟨h₁, _, h₃⟩ := p.parts (fun j hj => hL.nonneg j (Finset.subset_union_left hj)) β
  have hH := h.toWindow.pos
  exact (add_le_add h₃ (ha.trans (mul_le_mul_of_nonneg_left h₁
    (by positivity : 0 ≤ 6 * H)))).trans_eq (by ring)

theorem OnSection.active (p : OnSection B A L x v y w i m D)
    (h : Bounded (B ∪ A) β H T r W ρ d x v)
    (h' : Bounded (B ∪ A) β H T r W ρ d y w)
    (hL : Scale (B ∪ A) H r W ρ d L) :
    ∀ j ∈ A, deviation x v y w j ≤
      rootLip H m * sectionDelta (B ∪ A) B β L x v y w D := by
  obtain ⟨h₁, h₂, _⟩ := p.parts (fun j hj => hL.nonneg j (Finset.subset_union_left hj)) β
  have hΔ := p.nonneg.trans h₁
  have hm := p.positive
  have hH := h.toWindow.pos
  have hC := h.control.pos
  intro j hj
  by_cases hji : j = i
  · subst j
    have hb := h.low_delta h' hL.one (Finset.subset_union_right p.low)
      p.position p.position' hm p.speed
    refine hb.trans ?_
    have hu := div_le_div_of_nonneg_right (add_le_add h₂ (mul_le_mul_of_nonneg_left
      (p.erased h h' hL) (by positivity : 0 ≤ 1 + ceiling H))) hm.le
    exact hu.trans ((le_add_of_nonneg_left hΔ).trans_eq (by unfold rootLip; ring))
  · refine (p.chart j (Finset.mem_erase.mpr ⟨hji, hj⟩)).trans (h₁.trans ?_)
    exact le_mul_of_one_le_left hΔ (by unfold rootLip; exact le_add_of_nonneg_right (by positivity))


theorem OnSection.full (p : OnSection B A L x v y w i m D)
    (h : Bounded (B ∪ A) β H T r W ρ d x v)
    (h' : Bounded (B ∪ A) β H T r W ρ d y w)
    (hL : Scale (B ∪ A) H r W ρ d L) :
    distance (B ∪ A) L x v y w ≤
      initialLip H m * sectionDelta (B ∪ A) B β L x v y w D := by
  obtain ⟨_, _, h₃⟩ := p.parts (fun j hj => hL.nonneg j (Finset.subset_union_left hj)) β
  have hactive := p.active h h' hL
  have ht := (deviation_nonneg _ _ _ _ _).trans (hactive i p.low)
  rw [distance_union p.disjoint]
  exact (add_le_add h₃ (h.active_distance h' Finset.subset_union_right p.card p.weight
    ht hactive)).trans_eq (by unfold initialLip; ring)

theorem OnSection.coeff (p : OnSection B A L x v y w i m D)
    (h : Bounded (B ∪ A) β H T r W ρ d x v)
    (h' : Bounded (B ∪ A) β H T r W ρ d y w)
    (hL : Scale (B ∪ A) H r W ρ d L) (ht : t ∈ Icc 0 T) :
    |stiffness (B ∪ A) β x t - stiffness (B ∪ A) β y t| ≤
      coeffLip H T * initialLip H m * sectionDelta (B ∪ A) B β L x v y w D :=
  (h.coeff_delta h' hL ht).trans
    ((mul_le_mul_of_nonneg_left (p.full h h' hL)
      (coeffLip_nonneg h.toWindow.pos.le T)).trans_eq (mul_assoc _ _ _).symm)

end Erase

end Damping.Arcs
