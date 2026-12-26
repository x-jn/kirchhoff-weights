module

public import Unified.PacketArcOffset

@[expose] public section

/-!
# Producing the offset comparison from launch data

The dependence on the passive family is through one quadratic
moment of its measured norms. Initial corrections may have a
nonzero mean. They are fixed as functions on the entire packet.
-/

noncomputable section

namespace Kirchhoff.Weights.Cluster

open Set MeasureTheory Finset
open Damping.Arcs (Control factor factor_nonneg packetSquare packetSquare_nonneg le_amp_fst)
open scoped Classical

variable {ι : Type*} [Fintype ι] {σ : ι → Param} {r : ι → ℝ}
  {ν : ∀ j, Measure (Band (σ j) (r j))} [∀ j, IsProbabilityMeasure (ν j)]
  {β H T t P : ℝ} {p : Packets σ r} {Z Y : ℝ → Packets σ r}
  {A : Finset ι} {R : ι → ℝ} {z y : ι → Pair} {f : Packets σ r}

def offsetRate (H T : ℝ) (r : ι → ℝ) (M : ℝ) :=
  packetSquare (packetCeiling H T) T * (packetWidth H T * (∑ j, tolerance (r j))) +
    passivePacket (packetCeiling H T) T * M

theorem packetCeiling_rate (hH : 1 ≤ H) (hT : 0 ≤ T) :
    H + 2 ≤ packetCeiling H T := by
  have hh := zero_le_one.trans hH
  have hf : 1 ≤ factor H T := by
    unfold factor
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
      (by linarith only [hH]) (by linarith only [hH]))
      (Real.one_le_exp (by positivity))
  exact add_le_add le_rfl ((le_add_of_nonneg_left hh).trans
    (le_mul_of_one_le_left (by positivity) hf))

omit [Fintype ι] in
theorem marked_frequency {j : ι} (hH : 1 ≤ H) (hT : 0 ≤ T)
    (hr : |(central p j).1| ≤ H) (q : Band (σ j) (r j))
    (hb : ‖p j q - central p j‖ ≤ 2*tolerance (r j)) :
    |(p j q).1| ≤ packetCeiling H T := by
  have hd : |(p j q).1 - (central p j).1| ≤ 2 :=
    ((le_amp_fst _ _).trans hb).trans (mul_le_of_le_one_right zero_le_two (tolerance_le_one _))
  have ha := (abs_add_le _ _).trans (add_le_add hd hr)
  rw [sub_add_cancel,add_comm] at ha
  exact ha.trans (packetCeiling_rate hH hT)


theorem OnArc.offset_fixed (h : OnArc ν β p Z (Icc 0 T))
    (g : OnArc ν β p Y (Icc 0 T)) (hc : Control H T (rigidity ν β Z))
    (hd : Control H T (rigidity ν β Y))
    (hp : dissipative ν p)
    (hr : ∀ j ∈ A, |(central p j).1| ≤ H)
    (hs : ∀ j ∈ A, 0 ≤ (central p j).2)
    (hR : ∀ j ∉ A, ∀ᵐ q ∂ν j, |(p j q).1| ≤ R j)
    (ha : ∀ j ∈ A, ∀ q, ‖p j q - central p j‖ ≤ 2*tolerance (r j))
    (hz : ∀ j ∈ A, ‖central (Z 0) j‖ ≤ H)
    (hy : ∀ j ∈ A, ‖central (Y 0) j‖ ≤ H)
    (h0 : Z 0 = assemble z f) (h₀ : Y 0 = assemble y f) (hf : f ∈ Candidate.Tube σ r)
    (hP : ∀ j ∉ A, z j = y j)
    (hb : ∀ u ∈ Icc 0 T, |rigidity ν β Z u - rigidity ν β Y u| ≤ P)
    (hx : ∀ j ∈ A, ∀ u ∈ Icc 0 T, ‖central (Z u) j - central (Y u) j‖ ≤ P)
    (ht : t ∈ Icc 0 T) :
    |packetOffset ν β A Z t - packetOffset ν β A Y t| ≤
      offsetRate H T r (∑ j ∈ Aᶜ, R j * ‖Y 0 j‖^2) * P := by
  let a := fun j => packetWidth H T * tolerance (r j)
  have hH := hc.pos.le
  have hT := hc.time
  have hu := packetCeiling_ge hH T
  have hw := packetWidth_ge hH hT
  have hk (j) : 2 * tolerance (r j) ≤ a j :=
    mul_le_mul_of_nonneg_right hw (tolerance_pos _).le
  have h₁ (j) : ‖oscillation (Z 0) j‖ ≤ 2*tolerance (r j) := by
    rw [h0]
    exact (oscillation_bound z f j).trans (mul_le_mul_of_nonneg_left (hf j) zero_le_two)
  have h₂ (j) : ‖oscillation (Y 0) j‖ ≤ 2*tolerance (r j) := by
    rw [h₀]
    exact (oscillation_bound y f j).trans (mul_le_mul_of_nonneg_left (hf j) zero_le_two)

  have h₃ (j) (_hj : j ∈ A) (q) : Z 0 j q - Y 0 j q = central (Z 0) j - central (Y 0) j := by
    simp only [h0,h₀,central,assemble_apply,add_sub_add_right_eq_sub]
  have h₄ (j) (hj : j ∉ A) : Z 0 j = Y 0 j := by
    ext q <;> simp only [h0,h₀,assemble_apply,hP j hj]
  have h₅ (j) (hj : j ∈ A) (u) (ht' : u ∈ Icc 0 T) :
      ‖central (Y u) j‖ ≤ packetCeiling H T :=
    (g.marked_packet hd (q := centre σ r j) (hs j hj) (hs j hj) (hy j hj) (h₂ j)
      (ha j hj _) u ht').1
  have h₆ : (∑ j ∈ A, a j) ≤ packetWidth H T * (∑ j, tolerance (r j)) := by
    unfold a
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun j _ _ => (tolerance_pos _).le)) (zero_le_two.trans hw)
  have h₇ := h.offset_mixed g (hc.enlarge hu) (hd.enlarge hu) hp
    (fun j hj => Filter.Eventually.of_forall fun q =>
      marked_frequency hc.one hT (hr j hj) q (ha j hj q)) hR
    (fun j hj => Filter.Eventually.of_forall fun q => (ha j hj q).trans (hk j))
    (fun j hj => (hp j).mono fun q hq => h.marked_packet hc hq (hs j hj) (hz j hj)
      (h₁ j) (ha j hj q))
    (fun j hj => (hp j).mono fun q hq => g.marked_packet hd hq (hs j hj) (hy j hj)
      (h₂ j) (ha j hj q)) h₅ hb hx h₃ h₄ ht
  exact h₇.trans (mul_le_mul_of_nonneg_right (add_le_add (mul_le_mul_of_nonneg_left h₆
    (packetSquare_nonneg (hH.trans hu) hT)) le_rfl) ((abs_nonneg _).trans (hb t ht)))

end Kirchhoff.Weights.Cluster
