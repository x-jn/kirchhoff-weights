module

public import Weights.ClusterFlatInput
public import Weights.ClusterOffsetBudget
public import Weights.ClusterTrim

@[expose] public section

/-!
# The active envelope before the stopping clock is chosen

The only unknown in a single launch is an arbitrary correction in the
prescribed tube. The energy identity holds at that launch. Both the
coefficient control and the passive offset bound are uniform in the
correction and use no matching assumption.
-/

noncomputable section

namespace Kirchhoff.Unified.Stage.Restore.Clock.PacketSystem

open Set MeasureTheory Cascade Weights.Cluster
open Damping.Arcs (Active Aligned Control factor)

variable {σ : Type} {p M : ℕ} [NeZero p] {c : Clock σ p M}
  {D : support M → Param} {r : support M → ℝ}
  {ν : ∀ j, Measure (Band (D j) (r j))} [∀ j, IsProbabilityMeasure (ν j)]
  (a : c.PacketSystem D r ν) {H δ : ℝ} {L : ℕ → support M → ℝ}
  {z : c.Path} {κ : ℕ → Packets D r → ℝ} {i : ℕ} {g : Packets D r}
  {A : Finset Label} {ε : support M → ℝ}

def labelRate (i : ℕ) := byLabel (rate (phase D r (a.ρ i)))

def labelDrag (i : ℕ) := byLabel (Weights.Cluster.drag (phase D r (a.ρ i)))

def signalX (z : c.Path) (i : ℕ) (g : Packets D r) := byLabel (Weights.Cluster.position (a.curve z i g))

def signalV (z : c.Path) (i : ℕ) (g : Packets D r) := byLabel (Weights.Cluster.velocity (a.curve z i g))

def signalField (z : c.Path) (i : ℕ) (g : Packets D r) := rigidity ν a.β (a.curve z i g)

def offsetLimit (H T : ℝ) (r ε : support M → ℝ) :=
  let K := Damping.Arcs.ceiling H
  markError K T 2 K 2 * (∑ j, tolerance (r j)) + 4 * factor K T ^ 2 * ∑ j, ε j ^ 2

theorem envelope
    (m : (c.packetPath z κ).Window (ν := ν) (β := a.β) (T := a.T)
      (ρ := a.ρ) (c.marked a.start) c.N H L)
    (hi : i < c.N) (hθ : |a.θ i| = 1)
    (hr : δ^2 + energyFactor a.β H * (∑ j, tolerance (r j)) ≤ c.margin a.β z i)
    (hg : g ∈ Candidate.Tube D r)
    (hH : 2 ≤ H) (hA : A ⊆ support M) (hc : A.card ≤ 3)
    (hl : (c.marked a.start i).val ∈ A)
    (hρ : |a.ρ i| ≤ 1)
    (hp : ∀ l ∈ A, |a.labelRate i l| ≤ H)
    (hd : ∀ l ∈ A, a.labelDrag i l ∈ Icc 0 H)
    (hz : ∀ j : support M, j.val ∉ A → ‖c.read i j.val z‖ ≤ ε j)
    (he : ∀ j, tolerance (r j) ≤ ε j) :
    Active A (Damping.Arcs.ceiling H) a.T (a.labelRate i) (a.labelDrag i)
        (a.signalField z i g) (a.signalX z i g) (a.signalV z i g) ∧
      ∀ t ∈ Icc 0 a.T, |a.signalField z i g t - Damping.Arcs.mass A (a.signalX z i g) t -
        a.β| ≤ offsetLimit H a.T r ε := by
  let P := phase D r (a.ρ i)
  let y := a.restoredAt z i g
  let K := Damping.Arcs.ceiling H
  have b := m.profile i hi
  have h0 : a.curve z i g 0 = assemble y g := a.curve_initial z i g
  have hu : energy ν a.β y g ≤ H :=
    (a.signed_energy m hi hθ hr hg).1.trans_le (m.energy i hi)
  have hs : Damping.Arcs.boost H a.T * (K *
      (4 * initialBudget (L i) (fun j => tolerance (r j)) y)) ≤ 1 := by
    unfold y
    rw [restoredAt,restored,initialBudget_replaceV _ (m.active i hi)]
    exact m.small i hi
  have h₁ (j : support M) (hj : j ∈ retained M A) : |rate P j| ≤ H := by
    simpa only [labelRate,byLabel_apply] using hp j.val ((mem_retained j).mp hj)
  have h₂ (j : support M) (hj : j ∈ retained M A) :
      Weights.Cluster.drag P j ∈ Icc 0 H := by
    simpa only [labelDrag,byLabel_apply] using hd j.val ((mem_retained j).mp hj)
  have h := a.curve_solves z i g
  constructor
  · exact active_labels hA (h.active b hH (m.unit i hi) h0 hu hg hs
      ((retained_card hA).trans_le hc) h₁ h₂)
  intro t ht
  have hb := b.control h (by rwa [h0,energy_assemble])
    (by rw [h0]; exact b.initial_load hu hg (m.unit i hi) hs)
  have hs' (j : support M) (hj : j ∈ retained M A) : 0 ≤ (central P j).2 := by
    have hd' : 0 ≤ (central P j).2 / 2 := (h₂ j hj).1
    linarith only [hd']
  have hpass (j : support M) (hj : j ∉ retained M A) : ‖y j‖ ≤ ε j := by
    have hn := mt (mem_retained j).mpr hj
    have hn' : j ≠ c.marked a.start i := by rintro rfl; exact hn hl
    simpa only [y,restoredAt,restored,replaceV,ite_eq_right hn'] using hz j hn
  have hv := h.offset hb b.damp (width := fun j => Weights.Cluster.radius (r j) * |a.ρ i|) hs'
    (fun j _ => Filter.Eventually.of_forall (phase_oscillation D r (a.ρ i) j)) ht
  rw [h0] at hv
  rw [signalX,mass_labels hA]
  refine hv.trans ((offsetCost_le hb.pos.le a.time hb.pos.le hρ hg
    (fun j _ => b.initial_marked hH (m.unit i hi) hu hg hs j) hpass he).trans ?_)
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun j _ _ => sq_nonneg (ε j))) (by positivity))

end Kirchhoff.Unified.Stage.Restore.Clock.PacketSystem
