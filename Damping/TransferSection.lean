module

public import Damping.TransferReading
public import Damping.TransferLow

@[expose] public section

/-!
# Passive jumps from section data

Both states are read at the target of step u. The only dynamical
comparison supplied at the target is for the non-low active chart.
The low velocity and all passive contributions follow from the
admissible input states and the modal equations.
-/

noncomputable section
namespace Damping.Transfer

open Damping.Arcs Finset Real

theorem gapPrice_nonneg {C H D E : ℝ} (hc : 0 ≤ C) (hh : 0 ≤ H) (hd : 0 ≤ D) (he : 0 ≤ E) :
    0 ≤ gapPrice C H D E := by unfold gapPrice; positivity

theorem gapPrice_mul (C H D E e : ℝ) :
    gapPrice C H (D*e) (E*e) = gapPrice C H D E * e := by unfold gapPrice; ring

namespace ModalPath

variable {ι : Type*} [DecidableEq ι] {P : ModalPath ι} {U : ℕ → ℝ}
variable {C B M e : ℝ} {u n : ℕ}

def param (P : ModalPath ι) (u w : ℕ) (s : ℝ) :=
  parameter P.modes (P.passive u) P.base (P.x w) (P.v w) s

def driftPrice (C M : ℝ) := 1 + (C^2 + driftFactor C)*M

def sectionPrice (C B M : ℝ) := gapPrice C (Arcs.ceiling C) B (driftPrice C M)

theorem sectionPrice_nonneg (hC : 0 ≤ C) (hB : 0 ≤ B) (hM : 0 ≤ M) :
    0 ≤ sectionPrice C B M := by
  have h := hC.trans (ceiling_ge hC)
  exact gapPrice_nonneg hC h hB (by unfold driftPrice driftFactor; positivity)

structure SectionRead (P : ModalPath ι) (U : ℕ → ℝ) (C B e : ℝ) (u : ℕ) (i : ι) : Prop where
  scale : P.perturbation u ≤ e
  small : ∀ j ∈ P.passive u, |P.osc U u j| ≤ C * P.perturbation u * P.weight u j
  phase : P.targetPhase u ≤ C
  change : ‖P.param u (u+1) 0 - P.param u u 0‖ ≤ e
  low : i ∈ P.active u
  prescribed : P.x (u+1) i 0 = 0
  attained : P.x u i (P.duration u) = 0
  sign : 1 ≤ C*|P.v (u+1) i 0 + P.v u i (P.duration u)|
  nonlow : activeGap ((P.active u).erase i) (P.x (u+1)) (P.v (u+1)) (P.x u) (P.v u)
    0 (P.duration u) ≤ B*e

variable {i : ι}

theorem Local.parameter_bound (h : P.Local U C n) (hu : u < n)
    (ht : P.duration u ≤ M) (hr : P.SectionRead U C B e u i) :
    ‖P.param u (u+1) 0 - P.param u u (P.duration u)‖ ≤ driftPrice C M*e := by
  have ha := h.arc u hu
  have hC := ha.control.pos
  have hc : 0 ≤ C^2 + driftFactor C := by unfold driftFactor; positivity
  have hp := ha.parameter_drift (h.passive_subset hu) hr.small (Set.right_mem_Icc.mpr ha.time)
  have hb := hp.trans (mul_le_mul (mul_le_mul_of_nonneg_left ht hc) hr.scale
    ha.scale (mul_nonneg hc (ha.time.trans ht)))
  have hk := dist_triangle (P.param u (u+1) 0) (P.param u u 0) (P.param u u (P.duration u))
  simp only [dist_eq_norm] at hk
  rw [norm_sub_rev (P.param u u 0)] at hk
  exact hk.trans ((add_le_add hr.change hb).trans_eq (by unfold driftPrice; ring))

theorem Local.read (h : P.Local U C n) (hu : u+1 < n)
    (ht : P.duration u ≤ M) (hr : P.SectionRead U C B e u i) :
    P.Read U C (sectionPrice C B M) e u := by
  have hu₀ := Nat.lt_of_succ_lt hu
  have ha := h.arc u hu₀
  have hb := h.arc (u+1) hu
  have hC := ha.toWindow.pos.le
  have hs := h.passive_subset hu₀
  refine ⟨fun j hj => (hr.small j hj).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr.scale hC) (ha.weight j (hs hj))),
    hr.phase, ?_, ?_⟩
  · have hp := (norm_fst_le _).trans hr.change
    rw [Real.norm_eq_abs] at hp
    change |P.base + mass (P.passive u) (P.x (u+1)) 0 -
      (P.base + mass (P.passive u) (P.x u) 0)| ≤ e at hp
    rw [add_sub_add_left_eq_sub] at hp
    exact hp

  · have hβ := ha.beta.le
    have ha' := Set.right_mem_Icc.mpr ha.time
    have hb' := Set.left_mem_Icc.mpr hb.time
    have hp := h.parameter_bound hu₀ ht hr
    have hq := (norm_fst_le _).trans hp
    have he := (norm_snd_le _).trans hp
    simp only [param, parameter, Prod.fst_sub, Prod.snd_sub, Real.norm_eq_abs] at hq he
    have hA : ∀ j ∈ P.active u, j ∈ P.modes :=
      fun j hj => by rw [h.split u hu₀]; exact mem_union_left _ hj
    have hBA : P.modes = P.passive u ∪ P.active u :=
      (h.split u hu₀).trans (union_comm ..)
    have hdis := (h.disjoint u hu₀).symm
    have hc (z : ι → ℝ → ℝ) (t : ℝ) :
        stiffness (P.active u) (stiffness (P.passive u) P.base z t) z t =
          stiffness P.modes P.base z t := by
      rw [hBA, stiffness, stiffness, stiffness, mass_union hdis, add_assoc]
    rw [hBA, activeEnergy_eq hdis, activeEnergy_eq hdis] at he
    have hl := low_recovery hr.low hr.prescribed hr.attained hr.sign hC
      (fun j hj => h.coordinates hu (hA j hj) hb')
      (fun j hj => h.coordinates hu₀ (hA j hj) ha')
      (hβ.trans (stiffness_ge _ _ _ _)) (hβ.trans (stiffness_ge _ _ _ _))
      ((hc _ _).trans_le (hb.control.upper _ hb')) ((hc _ _).trans_le (ha.control.upper _ ha'))
      hq he hr.nonlow
    exact hl.trans_eq (gapPrice_mul ..)

end ModalPath
end Damping.Transfer
