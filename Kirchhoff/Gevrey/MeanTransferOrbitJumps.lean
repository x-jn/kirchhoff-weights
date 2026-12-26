module

public import Kirchhoff.Gevrey.MeanTransferOrbit

@[expose] public section

/-!
# The jumps of the coefficient on a capped orbit

The slow change of any passive input is enough to match its squared position
up to a small error. A high label may fail to obey the passive recurrence at
a switch, where the prescribed radius alone controls its squared position.
-/

noncomputable section

namespace Kirchhoff.Gevrey.Orbit

open Real Set Finset Filter Cascade Trial
open Gluing (Pair slot)
open Trial.ArcTable (fixedInput fixedArc)
open scoped Topology

variable {B : Box} {K : ℕ} {p : Pattern B K} {o : Orbit p}

namespace Jump

def growth (B : Box) := ShortArcs.growth (B.β/2) B.β (ShortArcs.ceiling B.β B.E)
  (Far.activeMax B.a B.U) B.D

def slow (B : Box) := Far.slowBound B.β B.E B.a B.U B.D

def motion (B : Box) := 2 * (B.β + ShortArcs.ceiling B.β B.E + 2) * B.D * growth B

def cost (B : Box) := 2 * (1+2*growth B) *
  ((2 + slow B * (3*B.U/2)) + motion B * (3*B.U/2))

theorem growth_nonneg (B : Box) : 0 ≤ growth B := Real.sqrt_nonneg _

theorem slow_nonneg (B : Box) : 0 ≤ slow B :=
  add_nonneg (Far.slow_pos B.β B.E (Far.activeMax B.a B.U) B.hD B.U).le zero_le_one

theorem motion_nonneg (B : Box) : 0 ≤ motion B := by
  have hβ := B.hβ.1
  have he := B.hE.1
  have hd := B.hD
  have hg := growth_nonneg B
  unfold motion ShortArcs.ceiling
  positivity

theorem cost_nonneg (B : Box) : 0 ≤ cost B := by
  have hg := growth_nonneg B
  have hm := motion_nonneg B
  have hs := slow_nonneg B
  have hu := B.hU
  unfold cost
  positivity

theorem first_le (x : Pair) : |x.1| ≤ ‖x‖ := (Real.norm_eq_abs x.1) ▸ norm_fst_le x

theorem first_le' (x : EuclideanSpace ℝ (Fin 2)) : |x 0| ≤ ‖x‖ := by
  rw [← Real.norm_eq_abs]
  exact PiLp.norm_apply_le _ _

variable {s t : Node o.N o.w} {i : Mode o.N}

theorem active_position (hst : Step s t) (hi : i.val ∈ activeAt (edge s)) :
    (o.input t).1 i = (o.arc s (o.time s)).1 i := by
  by_cases he : i = markMode t
  · subst i
    have hz : (o.arc s (o.time s)).1 (markMode t) = 0 := (o.short.flight s t hst).zero
    rw [hz]
    simp [Orbit.input,fixedInput,Gluing.restore,Modal.Mark.restore]
  · exact congrArg Prod.fst ((Gluing.slot_restore B.β B.E 0 0 (o.x t) he).trans
      (o.active s t hst i hi he).symm)

theorem passive_position {u : Node o.N o.w} (hi : i.val ∉ activeAt (edge u)) :
    (o.input u).1 i = (o.x u i).1 := by
  have hv : i ∉ activeModes u := fun h => hi ((mem_activeModes u i).mp h)
  exact congrArg Prod.fst (ShortFixed.fixedInput_slot B.β B.E o.x u i hv)

theorem passive_size {u : Node o.N o.w} (hi : i.val ∉ activeAt (edge u)) :
    ‖o.x u i‖ ≤ B.rad o.J i.val.1 := o.data.passive o.mem u i hi

theorem rate_bound (o : Orbit p) (s : Node o.N o.w) (i : Mode o.N) :
    rates o.ω o.σ s i ≤ 3*B.U/2 * (B.a^i.val.1/B.a^gen s) := by
  have h := (o.he.scaled_shape B.ha₀ (gen s) i.val (p.bounds _).1 (p.bounds _).2).2
  unfold rates Orbit.ω Orbit.σ Pattern.ω Pattern.σ
  rw [o.he.freq_embedding]
  exact h

/-- A high label is estimated just by its cap at both ends. For a slow
label the same inequality follows from the increments in the raw box. -/
theorem chart_increment (hst : Step s t) (hi : i.val ∉ activeAt (edge s)) :
    ‖o.x t i - o.x s i‖ ≤
      (2 + slow B * (3*B.U/2)) * (B.a^i.val.1/B.a^gen s) * B.rad o.J i.val.1 := by
  have ha := B.ha₀
  have hu := B.hU
  have hs := slow_nonneg B
  have hr : 0 < B.rad o.J i.val.1 := Scale.rad_pos ..
  rcases lt_or_ge i.val.1 (gen s) with hlo | hhi
  · have h₁ : ‖o.x t i - o.x s i‖ ≤
        slow B * Frequencies.ρ o.R p.freq B.a (gen s) i.val * B.rad o.J i.val.1 :=
      o.mem.2.2.1 s t hst i hlo
    apply h₁.trans
    refine mul_le_mul_of_nonneg_right ?_ hr.le
    apply (mul_le_mul_of_nonneg_left
      (o.he.scaled_shape ha _ _ (p.bounds _).1 (p.bounds _).2).2 hs).trans
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by norm_num)) (by positivity)
  · have ht : i.val ∉ activeAt (edge t) := hst.1 ▸ hi
    apply (norm_sub_le _ _).trans
    apply (add_le_add (passive_size ht) (passive_size hi)).trans
    rw [← two_mul]
    refine mul_le_mul_of_nonneg_right ?_ hr.le
    exact (le_add_of_nonneg_right (by positivity : 0 ≤ slow B * (3*B.U/2))).trans
      (le_mul_of_one_le_right (by positivity) ((one_le_div (by positivity)).mpr
        (pow_le_pow_right₀ B.ha.le hhi)))

theorem passive_end (hst : Step s t) (hi : i.val ∉ activeAt (edge s)) :
    |(o.arc s (o.time s)).1 i| ≤ 2 * growth B * B.rad o.J i.val.1 ∧
    |(o.arc s (o.time s)).1 i - (o.x s i).1| ≤
      motion B * (3*B.U/2) * (B.a^i.val.1/B.a^gen s) * B.rad o.J i.val.1 := by
  have hv : i ∉ activeModes s := fun h => hi ((mem_activeModes s i).mp h)
  have hd := (o.short.flight s t hst).duration
  have ht : o.time s ∈ Icc 0 B.D := ⟨(half_pos B.hd).le.trans hd.1,hd.2⟩
  have hh := (o.short.bounds s).control.passive B.hβ.1 o.mem hv ht
  let z := ShortArcs.pair (o.arc s (o.time s)) i
  let y := ShortArcs.pair (o.input s) i
  refine ⟨(first_le' z).trans hh.1,?_⟩
  rw [← passive_position hi]
  have hm := motion_nonneg B
  have hr : 0 < B.rad o.J i.val.1 := Scale.rad_pos ..
  apply ((first_le' (z-y)).trans hh.2).trans
  rw [mul_assoc (motion B)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (rate_bound o s i) hm) hr.le

theorem position_square (hst : Step s t) (i : Mode o.N) :
    |(o.input t).1 i ^ 2 - (o.arc s (o.time s)).1 i ^ 2| ≤
      cost B * ((B.a^i.val.1/B.a^gen s) * B.rad o.J i.val.1 ^ 2) := by
  have ha := B.ha₀
  have hc := cost_nonneg B
  have hr : 0 < B.rad o.J i.val.1 := Scale.rad_pos ..
  by_cases hi : i.val ∈ activeAt (edge s)
  · rw [active_position hst hi,sub_self,abs_zero]
    positivity
  have ht : i.val ∉ activeAt (edge t) := hst.1 ▸ hi
  have hg := growth_nonneg B
  rw [passive_position ht]
  obtain ⟨h₀,h₁⟩ := passive_end hst hi
  have hs : |(o.x t i).1| ≤ (1+2*growth B) * B.rad o.J i.val.1 :=
    ((first_le _).trans (passive_size ht)).trans
      (le_mul_of_one_le_left hr.le (le_add_of_nonneg_right (by positivity)))
  have he := h₀.trans (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_left (by norm_num : (0:ℝ) ≤ 1)) hr.le)
  apply (Freeze.abs_sq_sub_bound hs he).trans
  have hx : |(o.x t i).1 - (o.x s i).1| ≤ _ :=
    (first_le (o.x t i-o.x s i)).trans (chart_increment hst hi)
  rw [abs_sub_comm] at h₁
  apply (mul_le_mul_of_nonneg_left
    ((abs_sub_le _ (o.x s i).1 _).trans (add_le_add hx h₁))
    (by positivity : 0 ≤ 2 * ((1+2*growth B)*B.rad o.J i.val.1))).trans
  exact le_of_eq (by unfold cost; ring)

/-- The summation is over the full label set, independent of the cut or
the active support. -/
def Small (o : Orbit p) :=
  ∀ j, (∑ i : Mode o.N, (B.a^i.val.1 / B.a^j) * B.rad o.J i.val.1 ^ 2) ≤ B.tol o.J j

theorem eventually_small (p : Pattern B K) : ∀ᶠ o in large p, Small o := by
  filter_upwards [(tendsto_J p).eventually
    (Scale.eventually_slow B.ha B.hshift B.hratio B.hr zero_lt_one)] with o ho j
  simpa only [one_mul] using ho (univ : Finset (Mode o.N)) j

theorem coefficient_step (h : Small o) (hst : Step s t) :
    |Modal.coeff B.β (o.input t) - Modal.coeff B.β (o.arc s (o.time s))| ≤
      cost B * B.tol o.J (gen s) := by
  rw [Modal.coeff,Modal.coeff,add_sub_add_left_eq_sub,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  apply (sum_le_sum (s := univ) (fun i _ => position_square hst i)).trans
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (h _) (cost_nonneg B)

theorem input_eq (h : stamp s = stamp t) : o.input s = o.input t := by
  unfold Orbit.input fixedInput
  rw [← markedAt_stamp s,← markedAt_stamp t,← Data.descend_eq o.mem s,
    ← Data.descend_eq o.mem t,h]

theorem observed (h : Small o) (hst : Step s t)
    (hk : stamp s+1 < offset o.w (4*o.N)) :
    MeanTransfer.Raw.jump o.observedArcs B.β (stamp s) ≤ cost B * B.tol o.J (gen s) := by
  obtain ⟨u,v,huv,he⟩ := step_at (w := o.w) (N := o.N) hk
  rw [MeanTransfer.Raw.jump, ← he,observedArcs,
    MeanTransfer.Fixed.arcs_step _ _ _ huv,MeanTransfer.Fixed.arcs_step _ _ _ hst,
    Far.Arc.coeffAt, Modal.flow_zero]
  have hx := input_eq (o := o) (he.trans hst.stamp_eq.symm)
  change |Modal.coeff B.β (o.input u) - Modal.coeff B.β (o.arc s (o.time s))| ≤ _
  rw [hx]
  exact coefficient_step h hst

open Kirchhoff.Gevrey.MeanTransfer.Path (count cut factor)
theorem generation (h : Small o) {j : ℕ} (hj : j < o.N)
    (ht : factor B.a * cost B * B.H o.J j * B.tol o.J j ≤ 1)
    (hn : (count o.w j : ℝ) ≤ factor B.a * B.H o.J j) :
    (∑ k ∈ range (count o.w j-1), MeanTransfer.Raw.jump o.observedArcs B.β (cut o.w j+k)) ≤ 1 := by
  have hp := MeanTransfer.Path.Piece.full o.w hj
  have hc := cost_nonneg B
  have hz : 0 < B.tol o.J j := Scale.tol_pos B.ha₀ ..
  calc
    _ ≤ ∑ _k ∈ range (count o.w j-1), cost B * B.tol o.J j := by
      apply sum_le_sum
      intro k hk
      have hk' := mem_range.mp hk
      obtain ⟨s,t,hst,he⟩ := Trial.step_at (hp.valid hk'.le)
      have hg := hp.generation_eq hk'.le
      rw [pathEdge,← he,hst.outgoing_eq] at hg
      have hnext := hp.valid (k := k+1) hk'
      rw [← Nat.add_assoc,← he] at hnext
      rw [← he,← hg]
      exact observed h hst hnext
    _ ≤ (factor B.a * B.H o.J j) * (cost B * B.tol o.J j) := by
      rw [sum_const,card_range,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right
        ((Nat.cast_le.mpr (Nat.sub_le _ _)).trans hn) (by positivity)
    _ ≤ _ := le_trans (le_of_eq (by ring)) ht

end Jump

theorem eventually_jumpVariation (p : Pattern B K) :
    ∀ᶠ o in large p, o.JumpVariation 1 := by
  filter_upwards [Jump.eventually_small p, (tendsto_J p).eventually
    (Scale.eventually_H_tol B.ha B.hshift B.hratio
      (MeanTransfer.Path.factor B.a * Jump.cost B) zero_lt_one),
    (tendsto_J p).eventually (tendsto_natCast_atTop_atTop.eventually
      (eventually_ge_atTop (FarSum.profileFactor B.a B.shift))),
    (tendsto_J p).eventually (MeanTransfer.Raw.eventual_factor B.a B.shift (Causal.budget K))]
    with o ho ht hj hW j h
  exact Jump.generation ho h (ht j j le_rfl)
    (MeanTransfer.Path.count_bound B.ha B.hshift hj hW
      (fun m _ => Scale.window_nat_upper o.hw m) h)

theorem eventually_far_of_means (B : Box) :
    ∀ᶠ K : ℕ in atTop, ∀ p : Pattern B K, ∀ V ≥ (0:ℝ),
      ∀ᶠ o in large p, o.MeanVariation V → o.FarBounds := by
  filter_upwards [eventually_far_of_observed B] with K hK
  intro p V hV
  filter_upwards [hK p 1 zero_le_one V hV,eventually_jumpVariation p] with o ho hj
  exact ho hj

end Kirchhoff.Gevrey.Orbit

#print axioms Kirchhoff.Gevrey.Orbit.Jump.active_position
#print axioms Kirchhoff.Gevrey.Orbit.Jump.position_square
#print axioms Kirchhoff.Gevrey.Orbit.Jump.coefficient_step
#print axioms Kirchhoff.Gevrey.Orbit.eventually_jumpVariation
#print axioms Kirchhoff.Gevrey.Orbit.eventually_far_of_means
