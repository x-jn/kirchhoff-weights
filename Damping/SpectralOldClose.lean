module

public import Damping.SpectralOldDistance
public import Damping.SpectralOldRate

@[expose] public section

/-!
# The old time, field, cost and all central coordinates

Each estimate is conditional only on the packet discrepancy at
the given section. This is the input for the simultaneous induction.
-/

noncomputable section
namespace Kirchhoff.Unified.Stage.Restore.Clock.PacketSystem
open MeasureTheory Set Cascade Weights.Cluster
open Weights.Cluster.Extension (law lift base)
open Damping.Waits (cutoff)

variable {σ σ₀ : Type} {p p₀ M M₀ N n : ℕ} [NeZero p] [NeZero p₀]
  {c : Clock σ p M} {c₀ : Clock σ₀ p₀ M₀}
  {b R : ℝ} {D : Label → Param}
  {ν : ∀ i, Measure (Band (D i) (Damping.Waits.freq R b i.1))}
  [∀ i, IsProbabilityMeasure (ν i)]

variable {a : c.PacketSystem (fun j => D j.val) (fun j => Damping.Waits.freq R b j.val.1) (law ν (support M))}
  {a₀ : c₀.PacketSystem (fun j => D j.val) (fun j => Damping.Waits.freq R b j.val.1) (law ν (support M₀))}
  {V : ℕ → ℝ} {k i : ℕ} {α E J w : ℝ} {A : Finset (support M)}
  {H B C B₀ C₀ δ η e m : ℝ}
  {X X₀ : Type*} [TopologicalSpace X] [TopologicalSpace X₀]
  {z : X → c.Path} {z₀ : X₀ → c₀.Path}
  {κ : X → ℕ → Extension.Family (fun j => Band (D j) (Damping.Waits.freq R b j.1)) (support M) → ℝ}
  {κ₀ : X₀ → ℕ → Extension.Family (fun j => Band (D j) (Damping.Waits.freq R b j.1)) (support M₀) → ℝ}
  {L : ℕ → support M → ℝ} {L₀ : ℕ → support M₀ → ℝ}
  {τ τ₀ v : ℕ → ℝ} {x : X} {x₀ : X₀}

structure OldStep
    (a₀ : c₀.PacketSystem (fun j => D j.val) (fun j => Damping.Waits.freq R b j.val.1) (law ν (support M₀)))
    (a : c.PacketSystem (fun j => D j.val) (fun j => Damping.Waits.freq R b j.val.1) (law ν (support M)))
    (A : Finset (support M)) (L : support M → ℝ)
    (H α E J w δ η e : ℝ)
    (z₀ : c₀.Path) (z : c.Path)
    (κ₀ : ℕ → Extension.Family (fun j => Band (D j) (Damping.Waits.freq R b j.1)) (support M₀) → ℝ)
    (i : ℕ) : Prop extends CommonFlight (D := D) (r := fun j => Damping.Waits.freq R b j.1) (ν := ν) a₀ a i where
  read : Reading c₀ c A α E J w z₀ z i
  card : A.card ≤ 3
  first : c.marked a.start i ∈ A
  last : c.marked a.start (i+1) ∈ A
  weights : ∀ j, L j ≤ Damping.Waits.freq R b j.val.1
  bounds : ParameterScale (law ν (support M)) H e
    (fun j => phase D (fun l => Damping.Waits.freq R b l.1) (a.ρ i) j.val) L
  reserve : δ^2 + energyFactor a₀.β H *
    (∑ j : support M₀, tolerance (Damping.Waits.freq R b j.val.1)) ≤
      c₀.margin a₀.β z₀ i
  small : Damping.Arcs.boost H a.T * (Damping.Arcs.ceiling H *
    (4 * initialBudget L (fun j => tolerance (Damping.Waits.freq R b j.val.1))
      (base (support M₀) (support M) (a₀.point z₀ κ₀ i)))) ≤ 1
  dissipative : 0 ≤ (D (c.marked a.start (i+1)).val).2 * a.ρ i
  speed : |a.speed i| ≤ η

structure OldClose
    (a₀ : c₀.PacketSystem (fun j => D j.val) (fun j => Damping.Waits.freq R b j.val.1) (law ν (support M₀)))
    (a : c.PacketSystem (fun j => D j.val) (fun j => Damping.Waits.freq R b j.val.1) (law ν (support M)))
    (e w : ℝ) (z₀ : c₀.Path) (z : c.Path)
    (κ₀ : ℕ → Extension.Family (fun j => Band (D j) (Damping.Waits.freq R b j.1)) (support M₀) → ℝ)
    (κ : ℕ → Extension.Family (fun j => Band (D j) (Damping.Waits.freq R b j.1)) (support M) → ℝ)
    (i : ℕ) : Prop where
  arc : ∀ t ∈ Icc 0 a.T, |a₀.phaseTime z₀ κ₀ i - a.phaseTime z κ i| +
    |a₀.phaseField z₀ κ₀ i t - a.phaseField z κ i t| ≤ w
  points : ∀ j : support M, ‖base (support M₀) (support M) (a₀.point z₀ κ₀ i) j -
    a.point z κ i j‖ ≤ w
  cost : |a₀.cost z₀ κ₀ i - a.cost z κ i| ≤ e*w

omit [TopologicalSpace X] in
theorem Stops.change_reference (h : a.Stops z τ₀ v (fun _ => m) κ)
    (he : ∀ i < c.N, τ₀ i = τ i) : a.Stops z τ v (fun _ => m) κ := by
  refine ⟨?_,h.2⟩
  intro i hi
  rw [← he i hi]
  exact h.1 i hi

set_option maxHeartbeats 400000 in
theorem OldStep.close
    (t : OldStep a₀ a A (L i) H α E J w δ η e (z₀ x₀) (z x) (κ₀ x₀) i)
    (q₀ : a₀.Trials z₀ κ₀ L₀ H B₀ C₀) (q : a.Trials z κ L H B C)
    (s₀ : a₀.Stops z₀ τ v (fun _ => m) κ₀) (s : a.Stops z τ v (fun _ => m) κ)
    (hr : Ready b R α V c.short c.long k) (hm : Loss.Moments b R α 2 c.short)
    (hα : α ≤ R) (hw : 0 ≤ w) (hδ : 0 < δ)
    (hd : oldMass a₀ a (z₀ x₀) (z x) (κ₀ x₀) (κ x) i ≤ w) :
    OldClose a₀ a e (oldRate a.β H a.T δ η m E J * w) (z₀ x₀) (z x) (κ₀ x₀) (κ x) i := by
  have hg := t.read.gap hr hm hα hw (fun j => ⟨t.bounds.one j,t.weights j⟩) hd
  have hΔ : 0 ≤ oldGap a₀ a A (L i) (J*w) (z₀ x₀) (z x) (κ₀ x₀) (κ x) i :=
    add_nonneg (add_nonneg (abs_nonneg _) ((norm_nonneg _).trans (t.read.active _ t.first)))
      (passiveGap_nonneg _ _ _ _ _ (fun _ => (tolerance_pos _).le) t.bounds.one)
  have hb := oldPrice_bound (β := a.β) (H := H) (T := a.T) (δ := δ) (η := η) (m := m)
    t.card hw hΔ hg
  have u := t.toCommonFlight
  have hv := u.output q₀ q s₀ s x₀ x t.bounds t.first t.last (t.read.chart (κ₀ := κ₀ x₀))
    hδ t.reserve t.small t.dissipative t.speed
  refine ⟨?_,?_,?_⟩
  · intro y hy
    refine (add_le_add hv.2.1 (hv.1 y hy)).trans ?_
    rw [← add_mul]
    exact (mul_le_mul_of_nonneg_right (oldPrice_arc ..) hΔ).trans hb
  · intro j
    by_cases hj : j ∈ A
    · have hu := u.points q₀ q x₀ x t.first (t.read.chart (κ₀ := κ₀ x₀))
        hδ t.reserve t.small j hj
      exact hu.trans ((mul_le_mul_of_nonneg_right (oldPrice_mark ..) hΔ).trans hb)
    have hn : j ≠ c.marked a.start i := fun he => hj (he ▸ t.first)
    have hp := t.read.passive j (Finset.mem_compl.mpr hj)
    have he : cutoff α c.short j.val.1 ≤ 1 := by simpa using hm.speed {j.val.1}
    apply le_trans (b := w) _ (le_mul_of_one_le_left hw (oldRate_one ..))
    have hl := congrFun (u.trimmed (z₀ := z₀) (κ₀ := κ₀) x₀) j
    have hy := congrFun (a.trimmed (z x) (κ x) u.step.le) j
    rw [replaceV,ite_eq_right hn,RetainedClock.base_read] at hl
    rw [replaceV,ite_eq_right hn] at hy
    change base (support M₀) (support M) (a₀.point (z₀ x₀) (κ₀ x₀) i) j = _ at hl
    change a.point (z x) (κ x) i j = _ at hy
    rw [hl,hy]
    exact hp.trans (mul_le_of_le_one_left hw (Real.sqrt_le_one.mpr he))
  have ht := a₀.phaseTime_mem (z₀ x₀) (κ₀ x₀) i
  exact (oldPrice_loss hΔ t.bounds.scale ht.1 (ht.2.trans_eq u.duration) hv.2.1 hv.2.2).trans
    (mul_le_mul_of_nonneg_left hb t.bounds.scale)

end Kirchhoff.Unified.Stage.Restore.Clock.PacketSystem

