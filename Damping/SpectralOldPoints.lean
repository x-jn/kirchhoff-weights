module

public import Damping.SpectralOldOutput

@[expose] public section

/-!
# Endpoint input differences in the enlarged support

The low velocity need not be specified at the initial section.
The prescribed energy, the retained coordinates and the packet
errors control every actual central input, including that velocity.
-/

noncomputable section
namespace Kirchhoff.Unified.Stage.Restore.Clock.PacketSystem

open MeasureTheory Set Cascade Weights.Cluster
open Weights.Cluster.Extension (law lift base)
open Damping.Arcs (Hit)

variable {σ σ₀ : Type} {p p₀ M M₀ : ℕ} [NeZero p] [NeZero p₀]
  {c : Clock σ p M} {c₀ : Clock σ₀ p₀ M₀}
  {D : Label → Param} {r : Label → ℝ} {ν : ∀ i, Measure (Band (D i) (r i))}
  [∀ i, IsProbabilityMeasure (ν i)]
  {a : c.PacketSystem (fun j => D j.val) (fun j => r j.val) (law ν (support M))}
  {a₀ : c₀.PacketSystem (fun j => D j.val) (fun j => r j.val) (law ν (support M₀))}
  {X X₀ : Type*} [TopologicalSpace X] [TopologicalSpace X₀]
  {z : X → c.Path} {z₀ : X₀ → c₀.Path}
  {κ : X → ℕ → Extension.Family (fun j => Band (D j) (r j)) (support M) → ℝ}
  {κ₀ : X₀ → ℕ → Extension.Family (fun j => Band (D j) (r j)) (support M₀) → ℝ}
  {L : ℕ → support M → ℝ} {L₀ : ℕ → support M₀ → ℝ}
  {B B₀ C C₀ H d η δ e : ℝ} {i : ℕ} {A : Finset (support M)}
  {τ w m : ℕ → ℝ}

namespace CommonFlight

variable (u : CommonFlight a₀ a i)

set_option maxHeartbeats 350000 in
include u in
theorem points
    (q₀ : a₀.Trials z₀ κ₀ L₀ H B₀ C₀) (q : a.Trials z κ L H B C)
    (x₀ : X₀) (x : X)
    (hl : c.marked a.start i ∈ A)
    (ha : ∀ j ∈ A, ‖base (support M₀) (support M) ((c₀.packetPath (z₀ x₀) (κ₀ x₀)).base i) j -
      c.read i j.val (z x)‖ ≤ d)
    (hδ : 0 < δ)
    (hr : δ^2 + energyFactor a₀.β H * (∑ j : support M₀, tolerance (r j.val)) ≤
      c₀.margin a₀.β (z₀ x₀) i)
    (hsmall : Damping.Arcs.boost H a.T * (Damping.Arcs.ceiling H *
      (4 * initialBudget (L i) (fun j => tolerance (r j.val))
        (base (support M₀) (support M) (a₀.point (z₀ x₀) (κ₀ x₀) i)))) ≤ 1)
    (j : support M) (hj : j ∈ A) :
    ‖base (support M₀) (support M) (a₀.point (z₀ x₀) (κ₀ x₀) i) j -
      a.point (z x) (κ x) i j‖ ≤
      markedFactor A a.β (chartMoment H) δ * oldGap a₀ a A (L i) d (z₀ x₀) (z x) (κ₀ x₀) (κ x) i := by
  let h := lift (Ω := fun j => Band (D j) (r j)) (support M₀) (support M) (a₀.error (z₀ x₀) (κ₀ x₀) i)
  let g := a.error (z x) (κ x) i
  let Z := base (support M₀) (support M) (a₀.point (z₀ x₀) (κ₀ x₀) i)
  let Y := a.point (z x) (κ x) i
  let ℓ := c.marked a.start i
  let μ := law ν (support M)
  have he : energy μ a.β Z h ≤ H := by
    unfold μ Z h
    rw [Extension.lift_energy ν u.inclusion,← u.beta]
    exact (q₀.section_energy x₀ u.old).trans_le ((q₀.window x₀).energy i u.old)
  have hu : energy μ a.β Y g ≤ H :=
    (q.section_energy x u.step).trans_le ((q.window x).energy i u.step)
  have hf (l : support M) : ‖h l‖ ≤ tolerance (r l.val) := by
    unfold h
    by_cases hi : l.val ∈ support M₀
    · rw [Extension.lift_in _ _ hi]
      exact q₀.inside x₀ i u.old.le ⟨_,hi⟩
    rw [Extension.lift_out _ _ hi,norm_zero]
    exact (tolerance_pos _).le
  have hg (l : support M) : ‖g l‖ ≤ tolerance (r l.val) := q.inside x i u.step.le l
  have ha' (l : support M) (hj : l ∈ A) : ‖replaceV ℓ Z 0 l - replaceV ℓ Y 0 l‖ ≤ d := by
    unfold ℓ Z Y
    rw [u.trimmed x₀,a.trimmed _ _ u.step.le]
    exact ha l hj
  have hz : δ ≤ a.θ i * ((Z ℓ).2 + meanV μ ℓ h) := by
    unfold Z ℓ h μ
    rw [Extension.base_in _ _ u.old_low,meanV,Extension.lift_in _ _ u.old_low]
    exact u.old_orientation q₀ x₀ hr
  have hy : 0 ≤ a.θ i * ((Y ℓ).2 + meanV μ ℓ g) :=
    q.orientation x u.step (δ := 0) (by simpa using q.reserve x i u.step)
  have hv := (q.window x).profile i u.step
  have hL := (q.window x).unit i u.step
  have hm := hv.initial_pair he hu hf hg hL
    (initialBudget_le_one hv.one hv.time hL hsmall)
    (initialBudget_le_one hv.one hv.time hL (q.small x u.step))
  have hc := initialGap_chart (ν := μ) (z := Z) (y := Y) (f := h) (g := g) (M := chartMoment H)
    hl hj ha' (by rw [← sq_abs,q.sign i u.step.le,one_pow]) hδ hz hy hf hg hL
    (by unfold chartMoment; positivity) hm a.β
  refine (le_add_of_nonneg_right (norm_nonneg (h j - g j))).trans (hc.trans_eq ?_)
  apply congrArg (markedFactor A a.β (chartMoment H) δ * ·)
  rw [← u.distance q₀ q x₀ x hl]
  unfold chartGap μ Z h
  rw [Extension.lift_energy ν u.inclusion]
  rfl

end CommonFlight
end Kirchhoff.Unified.Stage.Restore.Clock.PacketSystem

