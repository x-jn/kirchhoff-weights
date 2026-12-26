module

public import Unified.PacketArcDrive
public import Weights.ClusterOffsetBudget

@[expose] public section

/-!
# Variation of the stiffness offset at fixed spectral errors

Only active packets are compared to the marked oscillator.  All
passive packets have identical data on the two flights, so their
contribution involves the first weighted position and velocity mass.
-/

noncomputable section

namespace Kirchhoff.Weights.Cluster

open Set MeasureTheory Finset
open Damping.Arcs (Control factor factor_nonneg le_amp_fst phase_sq_sub packetSquare
  packet_square)
open scoped Classical

variable {ι : Type*} [Fintype ι] {σ : ι → Param} {r : ι → ℝ}
  {ν : ∀ j, Measure (Band (σ j) (r j))} [∀ j, IsProbabilityMeasure (ν j)]
  {β H T t a D R : ℝ} {p : Packets σ r} {Z Y : ℝ → Packets σ r} {j : ι}

/-- A bound for the displacement and the spectral correction at a
single parameter. -/
def Marked (H T a : ℝ) (Z : ℝ → Packets σ r) (j : ι) (q : Band (σ j) (r j)) : Prop :=
  ∀ t ∈ Icc 0 T, ‖Z t j q‖ ≤ H ∧ ‖Z t j q - central (Z t) j‖ ≤ a

theorem OnArc.position_mixed (h : OnArc ν β p Z (Icc 0 T))
    (g : OnArc ν β p Y (Icc 0 T)) (hc : Control H T (rigidity ν β Z))
    (hp : ∀ᵐ q ∂ν j, 0 ≤ (p j q).2)
    (hr : ∀ᵐ q ∂ν j, |(p j q).1| ≤ H)
    (ha : ∀ᵐ q ∂ν j, ‖p j q - central p j‖ ≤ a)
    (hz : ∀ᵐ q ∂ν j, Marked H T a Z j q)
    (hy : ∀ᵐ q ∂ν j, Marked H T a Y j q)
    (hY : ∀ u ∈ Icc 0 T, ‖central (Y u) j‖ ≤ H)
    (hb : ∀ u ∈ Icc 0 T, |rigidity ν β Z u - rigidity ν β Y u| ≤ D)
    (hx : ∀ u ∈ Icc 0 T, ‖central (Z u) j - central (Y u) j‖ ≤ D)
    (h0 : ∀ q, Z 0 j q - Y 0 j q = central (Z 0) j - central (Y 0) j)
    (ht : t ∈ Icc 0 T) :
    |(position2 ν (Z t) j - (central (Z t) j).1^2) -
      (position2 ν (Y t) j - (central (Y t) j).1^2)| ≤ packetSquare H T * a * D := by
  have hD := (abs_nonneg _).trans (hb t ht)
  let X := (central (Z t) j).1^2
  let W := (central (Y t) j).1^2
  have he (v : ℝ) : average (ν j) (ContinuousMap.const _ v) = v := by
    rw [average_apply]
    simp
  change |(position2 ν (Z t) j - X) - (position2 ν (Y t) j - W)| ≤ _
  rw [position2,position2,← he X,← he W,← map_sub,← map_sub,← map_sub]
  apply average_ae_bound
  filter_upwards [hp,hr,ha,hz,hy] with q hq hR hu hv hw
  have h1 : |(p j q).1 - (central p j).1| ≤ a := (le_amp_fst _ _).trans hu
  have h2 : 2 * |(p j q).2/2 - (central p j).2/2| ≤ a := by
    have hv' : |(p j q).2 - (central p j).2| ≤ a := (Damping.Arcs.le_amp_snd _ _).trans hu
    rw [← sub_div,abs_div,abs_of_pos (show (0:ℝ) < 2 by norm_num)]
    linarith only [hv']
  have h3 : ‖Z 0 j q - Y 0 j q - (central (Z 0) j - central (Y 0) j)‖ ≤ a*D := by
    rw [h0 q,sub_self,norm_zero]
    exact mul_nonneg ((norm_nonneg _).trans hu) hD
  have hm := hc.packet_difference (h.damped j q) (g.damped j q)
    (h.damped j (centre σ r j)) (g.damped j (centre σ r j)) hR (div_nonneg hq zero_le_two)
    h1 h2 hD hb (fun u htu => (le_amp_fst _ _).trans (hw u htu).2)
    (fun u htu => (le_amp_fst _ _).trans (hY u htu)) hx h3 ht
  change |((Z t j q).1 * (Z t j q).1 - X) - ((Y t j q).1 * (Y t j q).1 - W)| ≤ _
  rw [← sq,← sq]
  exact packet_square (X := (central (Z t) j).1) (Y := (central (Y t) j).1)
    ((le_amp_fst _ _).trans (hv t ht).1) ((le_amp_fst _ _).trans (hw t ht).1)
    ((le_amp_fst _ _).trans (hv t ht).2) ((le_amp_fst _ _).trans (hw t ht).2)
    ((le_amp_fst _ _).trans (hx t ht)) ((le_amp_fst _ _).trans hm)


def passivePacket (H T : ℝ) := 2 * factor H T ^ 3 * T

theorem passivePacket_nonneg (hH : 0 ≤ H) (hT : 0 ≤ T) : 0 ≤ passivePacket H T := by
  have := factor_nonneg hH T
  unfold passivePacket
  positivity

theorem OnArc.passive_mixed (h : OnArc ν β p Z (Icc 0 T))
    (g : OnArc ν β p Y (Icc 0 T)) (hc : Control H T (rigidity ν β Z))
    (hd : Control H T (rigidity ν β Y))
    (hp : ∀ᵐ q ∂ν j, 0 ≤ (p j q).2)
    (hr : ∀ᵐ q ∂ν j, |(p j q).1| ≤ R)
    (hb : ∀ u ∈ Icc 0 T, |rigidity ν β Z u - rigidity ν β Y u| ≤ D)
    (h0 : Z 0 j = Y 0 j) (ht : t ∈ Icc 0 T) :
    |position2 ν (Z t) j - position2 ν (Y t) j| ≤
      passivePacket H T * (R * ‖Y 0 j‖^2) * D := by
  have hD := (abs_nonneg _).trans (hb t ht)
  have hF := factor_nonneg hc.pos.le T
  have hT := hc.time
  rw [position2,position2,← map_sub]
  apply average_ae_bound
  filter_upwards [hp,hr] with q hq hR
  have hq' := div_nonneg hq zero_le_two
  have h1 : ‖Z t j q‖ + ‖Y t j q‖ ≤ 2 * (factor H T * ‖Y 0 j‖) := by
    rw [two_mul]
    refine (add_le_add (h.amplitude hc hq ht) (g.amplitude hd hq ht)).trans ?_
    rw [h0]
    exact add_le_add (mul_le_mul_of_nonneg_left ((Y 0 j).norm_coe_le_norm q) hF)
      (mul_le_mul_of_nonneg_left ((Y 0 j).norm_coe_le_norm q) hF)
  have h2 : ‖Z t j q - Y t j q‖ ≤ factor H T * (R * D * (factor H T * ‖Y 0 j‖) * T) := by
    have hm := hc.compare hd hq' hq' (h.damped j q) (g.damped j q) hD hb ht
    simp only [h0,sub_self,abs_zero,zero_mul,mul_zero,add_zero] at hm
    rw [show Damping.Arcs.amp 0 0 = 0 by simp [Damping.Arcs.amp_eq],zero_add] at hm
    refine hm.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ hT) hF)
    exact mul_le_mul (mul_le_mul_of_nonneg_right hR hD)
      (mul_le_mul_of_nonneg_left ((Y 0 j).norm_coe_le_norm q) hF)
      (mul_nonneg hF (norm_nonneg _)) (mul_nonneg ((abs_nonneg _).trans hR) hD)
  change |(Z t j q).1*(Z t j q).1 - (Y t j q).1*(Y t j q).1| ≤ _
  rw [← sq, ← sq]
  exact (phase_sq_sub (X := (Z t j q).1) (V := (Z t j q).2) (Y := (Y t j q).1)
    (W := (Y t j q).2) h1 h2).1.trans_eq (by unfold passivePacket; ring)

end Kirchhoff.Weights.Cluster
