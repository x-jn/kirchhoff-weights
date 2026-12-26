module

public import Damping.SpectralOldTrial
public import Damping.SpectralOldExtend

@[expose] public section

/-!
# An unchanged flight in the two actual trials

The old trial is allowed to have fewer labels. At a common signed
section the trial energy and retained coordinates, together with
the packet errors, control all changes of period and dissipation.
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

theorem phaseField_eq (a : c.PacketSystem (fun j => D j.val)
    (fun j => r j.val) (law ν (support M)))
    (z : c.Path) (κ : ℕ → Extension.Family (fun j => Band (D j) (r j)) (support M) → ℝ)
    (i : ℕ) {t : ℝ} (ht : t ∈ Icc 0 a.T) :
    a.phaseField z κ i t = rigidity (law ν (support M)) a.β (a.arc z κ i) t :=
  Damping.Arcs.extend_eq _ ht

namespace CommonFlight

variable (u : CommonFlight a₀ a i)

theorem old_orientation (q₀ : a₀.Trials z₀ κ₀ L₀ H B₀ C₀) (x₀ : X₀)
    (hr : δ^2 + energyFactor a₀.β H * (∑ j : support M₀, tolerance (r j.val)) ≤
      c₀.margin a₀.β (z₀ x₀) i) :
    δ ≤ a.θ i * (((a₀.point (z₀ x₀) (κ₀ x₀) i) ⟨_,u.old_low⟩).2 +
      meanV (law ν (support M₀)) ⟨_,u.old_low⟩ (a₀.error (z₀ x₀) (κ₀ x₀) i)) := by
  have he : (⟨_,u.old_low⟩ : support M₀) = c₀.marked a₀.start i := Subtype.ext u.low.symm
  rw [he,← u.launch]
  exact q₀.orientation x₀ u.old hr

theorem old_hit (q₀ : a₀.Trials z₀ κ₀ L₀ H B₀ C₀) (s₀ : a₀.Stops z₀ τ w m κ₀) (x₀ : X₀) :
    let j := c.marked a.start (i+1)
    let q := centre (fun l : support M => D l.val) (fun l => r l.val) j
    let Z := a₀.arc (z₀ x₀) (κ₀ x₀) i
    Hit a.T (τ i) (w i) (a.θ (i+1)) (m i) (phase D r (a.ρ i) j.val q).1
      (fun t => (Z t ⟨_,u.old_high⟩ q).1) (fun t => (Z t ⟨_,u.old_high⟩ q).2)
      (a₀.phaseTime (z₀ x₀) (κ₀ x₀) i) := by
  let j₀ : support M₀ := ⟨_,u.old_high⟩
  have he : j₀ = c₀.marked a₀.start (i+1) := Subtype.ext u.high.symm
  change Hit a.T (τ i) (w i) (a.θ (i+1)) (m i) ((D j₀.val).1 * a.ρ i)
    (fun t => (central (a₀.arc (z₀ x₀) (κ₀ x₀) i t) j₀).1)
    (fun t => (central (a₀.arc (z₀ x₀) (κ₀ x₀) i t) j₀).2) _
  rw [he,← u.duration,← u.arrive,← u.scale]
  exact q₀.hit s₀ x₀ u.old

include u in
theorem output
    (q₀ : a₀.Trials z₀ κ₀ L₀ H B₀ C₀) (q : a.Trials z κ L H B C)
    (s₀ : a₀.Stops z₀ τ w m κ₀) (s : a.Stops z τ w m κ)
    (x₀ : X₀) (x : X)
    (hscale : ParameterScale (law ν (support M)) H e (fun j => phase D r (a.ρ i) j.val) (L i))
    (hl : c.marked a.start i ∈ A) (hj : c.marked a.start (i+1) ∈ A)
    (ha : ∀ j ∈ A, ‖base (support M₀) (support M) ((c₀.packetPath (z₀ x₀) (κ₀ x₀)).base i) j -
      c.read i j.val (z x)‖ ≤ d)
    (hδ : 0 < δ)
    (hr : δ^2 + energyFactor a₀.β H * (∑ j : support M₀, tolerance (r j.val)) ≤
      c₀.margin a₀.β (z₀ x₀) i)
    (hsmall : Damping.Arcs.boost H a.T * (Damping.Arcs.ceiling H *
      (4 * initialBudget (L i) (fun j => tolerance (r j.val))
        (base (support M₀) (support M) (a₀.point (z₀ x₀) (κ₀ x₀) i)))) ≤ 1)
    (hp : 0 ≤ (D (c.marked a.start (i+1)).val).2 * a.ρ i)
    (hspeed : |a.speed i| ≤ η) :
    let K := Damping.Arcs.ceiling H
    let M₁ := chartMoment H
    let Δ := oldGap a₀ a A (L i) d (z₀ x₀) (z x) (κ₀ x₀) (κ x) i
    let t := a₀.phaseTime (z₀ x₀) (κ₀ x₀) i
    let v := a.phaseTime (z x) (κ x) i
    (∀ u ∈ Icc 0 a.T, |a₀.phaseField (z₀ x₀) (κ₀ x₀) i u - a.phaseField (z x) (κ x) i u| ≤
      oldStiffness A a.β H a.T δ * Δ) ∧
      |t-v| ≤ oldTiming A a.β H a.T δ η (m i) * Δ ∧
      |a₀.cost (z₀ x₀) (κ₀ x₀) i - a.cost (z x) (κ x) i| ≤
        e * (lossConstant K a.T M₁ * (chartFactor A a.β M₁ δ * Δ) * t +
          durationConstant K a.T M₁ * |t-v|) := by
  have he : energy (law ν (support M₀)) a.β
      (a₀.point (z₀ x₀) (κ₀ x₀) i) (a₀.error (z₀ x₀) (κ₀ x₀) i) ≤ H := by
    rw [← u.beta]
    exact (q₀.section_energy x₀ u.old).trans_le ((q₀.window x₀).energy i u.old)
  have ha' (j : support M) (hj : j ∈ A) :
      ‖replaceV (c.marked a.start i)
        (base (support M₀) (support M) (a₀.point (z₀ x₀) (κ₀ x₀) i)) 0 j -
        replaceV (c.marked a.start i) (a.point (z x) (κ x) i) 0 j‖ ≤ d := by
    rw [u.trimmed x₀,a.trimmed _ _ u.step.le]
    exact ha j hj
  have hY : OnArc (law ν (support M)) a.β (fun j => phase D r (a.ρ i) j.val)
      (a.arc (z x) (κ x) i) (Icc 0 a.T) :=
    (c.packetPath (z x) (κ x)).trajectory_solves a.elastic a.damping a.time
      (c.marked a.start) a.θ i
  have hv := Extension.lift_output ν (phase D r (a.ρ i)) (d := d)
    (z := a₀.point (z₀ x₀) (κ₀ x₀) i) (y := a.point (z x) (κ x) i)
    (f := a₀.error (z₀ x₀) (κ₀ x₀) i) (g := a.error (z x) (κ x) i)
    (κ := fun j : support M => tolerance (r j.val))
    (q := centre (fun j : support M => D j.val) (fun j => r j.val) (c.marked a.start (i+1)))
    u.inclusion (u.arc_old x₀) hY ((q.window x).profile i u.step) hscale
    ((c₀.packetPath (z₀ x₀) (κ₀ x₀)).trajectory_initial a₀.elastic a₀.damping a₀.time
      (c₀.marked a₀.start) a₀.θ i)
    ((c.packetPath (z x) (κ x)).trajectory_initial a.elastic a.damping a.time
      (c.marked a.start) a.θ i) he
    ((q.section_energy x u.step).trans_le ((q.window x).energy i u.step))
    (fun _ hi => q₀.inside x₀ i u.old.le ⟨_,hi⟩) (q.inside x i u.step.le)
    hsmall (q.small x u.step) hl hj u.old_low u.old_high ha'
    (by rw [← sq_abs,q.sign i u.step.le,one_pow]) hδ (u.old_orientation q₀ x₀ hr)
    (q.orientation x u.step (δ := 0) (by simpa using q.reserve x i u.step)) hp hspeed
    (u.old_hit q₀ s₀ x₀) (q.hit s x u.step)
  rw [u.distance q₀ q x₀ x hl,u.old_cost x₀] at hv
  refine ⟨?_,hv.2⟩
  intro t ht
  have ht₀ := ht
  rw [← u.duration] at ht₀
  rw [a₀.phaseField_eq _ _ _ ht₀,a.phaseField_eq _ _ _ ht,u.beta]
  exact hv.1 t ht

end CommonFlight

end Kirchhoff.Unified.Stage.Restore.Clock.PacketSystem

