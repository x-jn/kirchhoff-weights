module

public import Damping.SpectralOldExtend
public import Damping.SpectralTrialCompare
public import Weights.ClusterLaunch

@[expose] public section

/-!
# Reading the common old section in two different trial boxes

The set of passive labels may grow. The scales and the two
distinguished labels are matched one flight at a time. No ambient
bound on the number of added labels is required.
-/

noncomputable section
namespace Kirchhoff.Weights.Cluster.Extension

theorem base_replace {ι : Type*} {I J : Finset ι} (z : I → Pair)
    {i : I} {j : J} (h : i.val = j.val) :
    replaceV j (base I J z) 0 = base I J (replaceV i z 0) := by
  funext u
  by_cases hu : u.val ∈ I
  · have he : (⟨_,hu⟩ : I) = i ↔ u = j := by
      rw [Subtype.ext_iff,Subtype.ext_iff,h]
    by_cases hj : u = j
    · rw [base_in _ _ hu,replaceV,base_in _ _ hu,replaceV,ite_eq_left hj,ite_eq_left (he.mpr hj)]
    rw [base_in _ _ hu,replaceV,base_in _ _ hu,replaceV,ite_eq_right hj,ite_eq_right (mt he.mp hj)]
  rw [base_out _ _ hu,replaceV,base_out _ _ hu]
  simp

end Kirchhoff.Weights.Cluster.Extension
end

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

structure CommonFlight
    (a₀ : c₀.PacketSystem (fun j => D j.val) (fun j => r j.val) (law ν (support M₀)))
    (a : c.PacketSystem (fun j => D j.val) (fun j => r j.val) (law ν (support M)))
    (i : ℕ) : Prop where
  old : i < c₀.N
  step : i < c.N
  inclusion : support M₀ ⊆ support M
  beta : a₀.β = a.β
  duration : a₀.T = a.T
  scale : a₀.ρ i = a.ρ i
  launch : a₀.θ i = a.θ i
  arrive : a₀.θ (i+1) = a.θ (i+1)
  low : (c₀.marked a₀.start i).val = (c.marked a.start i).val
  high : (c₀.marked a₀.start (i+1)).val = (c.marked a.start (i+1)).val

def oldGap
    (a₀ : c₀.PacketSystem (fun j => D j.val) (fun j => r j.val) (law ν (support M₀)))
    (a : c.PacketSystem (fun j => D j.val) (fun j => r j.val) (law ν (support M)))
    (A : Finset (support M)) (L : support M → ℝ) (d : ℝ)
    (z₀ : c₀.Path) (z : c.Path)
    (κ₀ : ℕ → Extension.Family (fun j => Band (D j) (r j)) (support M₀) → ℝ)
    (κ : ℕ → Extension.Family (fun j => Band (D j) (r j)) (support M) → ℝ)
    (i : ℕ) : ℝ :=
  |c₀.energyAt z₀ i - c.energyAt z i| + d +
    passiveGap A L (fun j => tolerance (r j.val))
      (base (support M₀) (support M) ((c₀.packetPath z₀ κ₀).base i))
      ((c.packetPath z κ).base i)
      (lift (Ω := fun j => Band (D j) (r j)) (support M₀) (support M) (a₀.error z₀ κ₀ i))
      (a.error z κ i)

namespace CommonFlight

variable (u : CommonFlight a₀ a i)
include u

omit [∀ i, IsProbabilityMeasure (ν i)] in
theorem old_low : (c.marked a.start i).val ∈ support M₀ :=
  u.low ▸ (c₀.marked a₀.start i).property

omit [∀ i, IsProbabilityMeasure (ν i)] in
theorem old_high : (c.marked a.start (i+1)).val ∈ support M₀ :=
  u.high ▸ (c₀.marked a₀.start (i+1)).property

omit [TopologicalSpace X₀] in
theorem trimmed (x₀ : X₀) :
    replaceV (c.marked a.start i)
      (base (support M₀) (support M) (a₀.point (z₀ x₀) (κ₀ x₀) i)) 0 =
    base (support M₀) (support M) ((c₀.packetPath (z₀ x₀) (κ₀ x₀)).base i) := by
  rw [Extension.base_replace _ u.low,a₀.trimmed _ _ u.old.le]

theorem distance (q₀ : a₀.Trials z₀ κ₀ L₀ H B₀ C₀) (q : a.Trials z κ L H B C)
    (x₀ : X₀) (x : X) (hl : c.marked a.start i ∈ A) :
    Extension.gap ν (support M₀) (support M) A (L i) (fun j => tolerance (r j.val)) a.β d
      (a₀.point (z₀ x₀) (κ₀ x₀) i) (a.point (z x) (κ x) i)
      (a₀.error (z₀ x₀) (κ₀ x₀) i) (a.error (z x) (κ x) i) =
    oldGap a₀ a A (L i) d (z₀ x₀) (z x) (κ₀ x₀) (κ x) i := by
  rw [Extension.gap,← passiveGap_trimmed hl,u.trimmed x₀,a.trimmed _ _ u.step.le]
  have he : energy (law ν (support M₀)) a.β (a₀.point (z₀ x₀) (κ₀ x₀) i)
      (a₀.error (z₀ x₀) (κ₀ x₀) i) = c₀.energyAt (z₀ x₀) i := by
    rw [← u.beta]
    exact q₀.section_energy x₀ u.old
  rw [he]
  unfold point error
  rw [q.section_energy x u.step]
  rfl

omit [TopologicalSpace X₀] in
theorem arc_old (x₀ : X₀) :
    OnArc (law ν (support M₀)) a.β (fun j => phase D r (a.ρ i) j.val)
      (a₀.arc (z₀ x₀) (κ₀ x₀) i) (Icc 0 a.T) := by
  rw [← u.beta,← u.scale,← u.duration]
  exact (c₀.packetPath (z₀ x₀) (κ₀ x₀)).trajectory_solves a₀.elastic a₀.damping a₀.time
    (c₀.marked a₀.start) a₀.θ i

omit [TopologicalSpace X₀] in
theorem old_cost (x₀ : X₀) :
    loss (law ν (support M₀)) (fun j => phase D r (a.ρ i) j.val)
      (a₀.arc (z₀ x₀) (κ₀ x₀) i) 0 (a₀.phaseTime (z₀ x₀) (κ₀ x₀) i) =
    a₀.cost (z₀ x₀) (κ₀ x₀) i := by
  rw [← u.scale]
  rfl

end CommonFlight

end Kirchhoff.Unified.Stage.Restore.Clock.PacketSystem

