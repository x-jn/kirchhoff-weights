module

public import Damping.TransferTime
public import Damping.TransferSmallGate
public import Damping.TransferNative

@[expose] public section

/-!
# Order of the uniform choices for old-mode transport

The transfer constants can be fixed on the original parameter box.
A smaller ball around the nominal reading and a lower tolerance for
the tame sum may be chosen after fixing the width of the actual gate.
Neither change affects the range constant or the permitted bandwidth.
-/

noncomputable section
namespace Damping.Transfer.Modal

open Kirchhoff.Cascade Kirchhoff.Cascade.MarkTemplates Kirchhoff.Cascade.Factors
open Kirchhoff.Weights.CutReference Kirchhoff.Weights.Coupled
open Kirchhoff.Weights.Old (EdgeBox four_boxes)
open Metric Set Filter
open scoped Topology

variable {a f g β E D δ C T J Y : ℝ} {V : Set Key} {B : Fin 4 → MarkTemplates.Return}
    {y : Key → MarkTemplates.Pair} {L : Key → ℝ} {m : MovingMarks β E B V y L}
    {P : CutAssembly.System a f g β E y L} {Z : Four m P}

theorem Calibrated.margin_pos (h : Calibrated Z δ D C T J) : 0 < C⁻¹*δ/2 := by
  have h₁ := h.room.positive
  have h₂ := zero_lt_one.trans_le (h.margin.boxes 0).one
  positivity

theorem Calibrated.gates (h : Calibrated Z δ D C T J) {d : ℝ} (hd : 0 < d) :
    (∀ᶠ η : ℝ in 𝓝[>] 0, 0 < η ∧ η ≤ δ ∧
      ∀ q ∈ closedBall (β,E) η, J * dist q (β,E) ≤ d/4) ∧
    (∀ᶠ κ : ℝ in 𝓝[>] 0, Tiny C T J (C⁻¹*δ/2) δ d κ) := by
  refine ⟨?_,tiny C T J h.margin_pos h.room.positive hd⟩
  have hj := zero_lt_one.trans_le h.one
  have hu : ∀ᶠ η : ℝ in 𝓝[>] 0, η ≤ d/4/J :=
    mem_nhdsWithin_of_mem_nhds (ge_mem_nhds (by positivity))
  filter_upwards [self_mem_nhdsWithin,hu,mem_nhdsWithin_of_mem_nhds
    (ge_mem_nhds h.room.positive)] with η hp hu' hδ
  refine ⟨hp,hδ,fun q hq => ?_⟩
  rw [mul_comm]
  exact (le_div_iff₀ hj).mp ((mem_closedBall.mp hq).trans hu')


theorem Calibrated.constants (h : Calibrated Z δ D C T J) :
    ∀ᶠ Y : ℝ in atTop, (∀ d, EdgeBox Z d δ Y) ∧
      ∀ᶠ M : ℝ in atTop, Constants C T (C⁻¹*δ/2) J Y M ∧ M⁻¹ ≤ δ := by
  have ht := (h.room.bound.trans h.margin.time).le
  filter_upwards [four_boxes h.room,eventually_ge_atTop 1,
    eventually_ge_atTop (alignmentPrice (Arcs.ceiling C) T (C⁻¹*δ/2) * J)] with Y hx hy he
  refine ⟨hx,?_⟩
  filter_upwards [eventually_ge_atTop (Y^2), eventually_ge_atTop (Real.exp 1),
    eventually_ge_atTop T, eventually_ge_atTop (Arcs.ceiling C),
    eventually_ge_atTop (2*(Arcs.ceiling C+1)*Arcs.ceiling C),
    eventually_ge_atTop δ⁻¹] with M h₁ h₂ h₃ h₄ h₅ h₆
  exact ⟨⟨(h.margin.boxes 0).one,ht,h.margin_pos,h.error,hy,he,h₁,h₂,h₃,h₄,h₅⟩,
    (inv_anti₀ (inv_pos.mpr h.room.positive) h₆).trans_eq (inv_inv _)⟩

section Joint

open Kirchhoff.Slow Kirchhoff.Slow.Chain Kirchhoff.Slow.Chain.Pattern
open Kirchhoff.Certificate.Symbolic

variable {w : AllRows} {ε : ℝ} {H : Paired w ε} {M₀ : Marks w ε H.endpoints}
    {X : Set ℝ} {Q : Set Physical} {F : (M₀.B 0).Family}

theorem reference_smaller {p : ℕ} [NeZero p] {z : Param p} {Q' : Set Physical}
    (h : (reference F Q a z).Regular Y) (hs : Q' ⊆ Q) :
    (reference F Q' a z).Regular Y :=
  ⟨fun q => h.valid ⟨q.val,hs q.property⟩,
    fun q q' => h.smooth ⟨q.val,hs q.property⟩ ⟨q'.val,hs q'.property⟩,h.out,h.inc⟩


theorem Calibrated.reference_constants (h : Calibrated Z δ D C T J) (ha : 0 < a)
    (hf : LongFamily M₀ F Q X) :
    ∀ᶠ Y : ℝ in atTop, (∀ d, EdgeBox Z d δ Y) ∧
      (∀ (Q' : Set Physical), Q' ⊆ Q →
        ∀ (p : ℕ) [NeZero p], ∀ z : Param p, Real.exp (z none) ∈ X →
          (∀ j, χ z j ∈ X) → (reference F Q' a z).Regular Y) ∧
      ∀ᶠ M : ℝ in atTop, Constants C T (C⁻¹*δ/2) J Y M ∧ M⁻¹ ≤ δ := by
  filter_upwards [h.constants,hf.regular ha] with Y hc hy
  exact ⟨hc.1,fun _ hs p _ z hv hj => reference_smaller (M₀ := M₀) (hy p z hv hj) hs,hc.2⟩

end Joint
end Damping.Transfer.Modal

