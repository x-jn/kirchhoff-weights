module

public import Damping.TransferTime
public import Damping.TransferSigned
public import Damping.TransferConstants

@[expose] public section

/-!
# Uniform period range at any displaced frequency in the cut box

Each return or flight starts on its own section of the same frozen
energy. The active comparison bound therefore controls its whole
coefficient curve. No closeness to an asymptotic periodic end is
needed at the flight.
-/

noncomputable section
namespace Damping.Transfer.Modal

open Kirchhoff Kirchhoff.Cascade Kirchhoff.Cascade.MarkTemplates
open Kirchhoff.Weights.CutReference Kirchhoff.Weights.Old
open Kirchhoff.Gevrey.Averaging (Admissible)
open Metric Set

variable {a f g β E D δ C T J V N : ℝ} {U : Set Key} {B : Fin 4 → MarkTemplates.Return}
    {y : Key → MarkTemplates.Pair} {L : Key → ℝ} {m : MovingMarks β E B U y L}
    {P : CutAssembly.System a f g β E y L} {Z : Four m P}

theorem modal_valid {ι : Type} [Fintype ι] {d μ : ℝ} {r : ι → ℝ}
    {z : Kirchhoff.Modal.State ι} (h : View.Conditions β C T r)
    (hc : Constants C T μ J V N) (he : Kirchhoff.Modal.energy β z ≤ C)
    (hd : Admissible N d) (ht : d ≤ T) :
    Period.Valid N (modalPeriod β r z d) := by
  let j := Function.Embedding.refl ι
  let x := Kirchhoff.Modal.flow β r z
  have hb := (h.bounded (j := j) (ρ := r) rfl (fun _ => rfl) he).control.enlarge hc.bound
  refine Period.Valid.of_physical (Hill.profile_continuous ..) hd hc.large ?_
  intro t ht'
  have ht₀ : t ∈ Icc 0 T := ⟨ht'.1,ht'.2.trans ht⟩
  have hx := hb.upper t ht₀
  have hy := hb.lower t ht₀
  rw [View.project_stiffness (j := j) rfl _ (View.vel j x), View.project_lift] at hx hy
  exact ⟨by rw [← one_div,div_le_iff₀' hc.pos];exact hy,hx⟩


theorem Calibrated.visit_valid (hc : Calibrated Z δ D C T J)
    (hn : Constants C T (C⁻¹*δ/2) J V N) (hN : N⁻¹ ≤ δ)
    (d : Fin 4) {p : MovingMarks.Base d} (hp : p ∈ inputs a f g β E d δ) (i : ℤ) :
    Period.Valid N (visitPeriod Z d p i) := by
  have h₁ := hc.margin.boxes d
  have hβ := h₁.beta _ hp
  have hh : View.Conditions p.1.1 C T p.2 := by
    refine ⟨h₁.one,hn.time,inputs_positive hc.room d _ hp,hβ.2,?_,
      h₁.rate _ hp,h₁.square _ hp⟩
    rw [mul_comm]
    exact (inv_le_iff_one_le_mul₀ (zero_lt_one.trans_le h₁.one)).mp hβ.1
  have ht : (P d).b.time (Cut.tag i) (p,(Z d).x p i) ∈ Icc δ D := by
    rcases hp with ⟨⟨q,z⟩,⟨hq,hz⟩,rfl⟩
    exact hc.room.duration d hq hz i
  have hx := ((Z d).continued _ (inputs_inside hc.room d hp)).toOrbit
  rw [visitPeriod,cut_period,← state_launch]
  exact modal_valid hh hn ((cut_section hx i).2.2.trans_le (h₁.energy _ hp))
    ⟨hN.trans ht.1,ht.2.trans (hc.margin.time.le.trans hn.stop)⟩
    (ht.2.trans hc.margin.time.le)

end Damping.Transfer.Modal
