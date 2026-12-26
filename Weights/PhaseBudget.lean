module

public import Weights.PhaseCalendar
public import Weights.PhasePhysical
public import Weights.PhaseReserve
public import Unified.StageRows

@[expose] public section

/-!
# The common edge budget for the scalar tests

The row includes both endpoints. The score estimate uses a subinterval
of this row. Maximizing over all prefixes is done separately at every
stage, before choosing the next outgoing count.
-/

noncomputable section

namespace Kirchhoff.Weights.Phase

open Cascade Cascade.Directions Unified.Stage Finset Filter
open scoped Topology

variable {a R α B C A η : ℝ} {V S H : ℕ → ℝ} {K M b m s : ℕ}
    {i : Label} {r : HalfStay.Route} {e : ℕ → ℕ}
    {T U : Label → ℕ → Op}

def cost (K : ℕ) (A B C : ℝ) := (max B (testCost K A))^4 * C

def budget (a R α : ℝ) (V S H : ℕ → ℝ) (K : ℕ) (A B C : ℝ) (M : ℕ) :=
  cost K A B C * prefixSup a R α V S H K (width K) M

def Budgeted (η : ℝ) (D : ℕ → ℝ) : Prop :=
  (∀ m, 0 ≤ D m) ∧ Summable D ∧ ∑' m, D m ≤ η

theorem Budgeted.bounds {D : ℕ → ℝ} (h : Budgeted η D) (M : ℕ) :
    η ≤ reserve η D M ∧ reserve η D M ≤ 2*η :=
  reserve_bounds h.1 h.2.1 h.2.2 M

theorem cost_nonneg (K : ℕ) (A B : ℝ) (hC : 0 ≤ C) : 0 ≤ cost K A B C :=
  mul_nonneg (by positivity) hC

theorem stage_budget {𝒱 𝒮 ℋ : ℝ → ℕ → ℝ} (h : Family a 𝒱 𝒮 ℋ)
    (hα : 0 < α) (K : ℕ) (A B : ℝ) (hC : 0 ≤ C) (hη : 0 < η) :
    ∀ᶠ R : ℝ in atTop, Budgeted η (budget a R α (𝒱 R) (𝒮 R) (ℋ R) K A B C) := by
  have hu := (h.maxima_tendsto hα K (width K)).const_mul (cost K A B C)
  rw [mul_zero] at hu
  filter_upwards [h.ready hα K,hu.eventually (ge_mem_nhds hη)] with R hw hR
  refine ⟨fun m => mul_nonneg (cost_nonneg K A B hC) (hw.prefixSup_nonneg α K (width K) m),
    (hw.summable (width K)).mul_left _,?_⟩
  unfold budget
  rw [tsum_mul_left]
  exact hR

theorem MarkTest.locate (h : MarkTest K r.H i m b) (hb : b ≤ M)
    (hl : outCut S H e m ≤ s) (hu : s < inCut S H e b) :
    ∃ k ∈ retained K M i, middle S H e k ≤ s ∧ s < middle S H e (k+1) := by
  have hex : ∃ k, s < middle S H e k := ⟨b,hu.trans_le (in_le_middle ..)⟩
  have hn := Nat.find_spec hex
  have h₁ : m < Nat.find hex :=
    (middle_strict S H e).lt_iff_lt.mp (((middle_le_out ..).trans hl).trans_lt hn)
  have h₂ : Nat.find hex ≤ b := Nat.find_min' hex (hu.trans_le (in_le_middle ..))
  refine ⟨Nat.find hex-1,mem_retained.mpr ⟨h.edges _ (by omega) (by omega),by omega⟩,
    le_of_not_gt (Nat.find_min hex (by omega : Nat.find hex-1 < Nat.find hex)),?_⟩
  rwa [Nat.sub_add_cancel (show 1 ≤ Nat.find hex by omega)]

/-- The local comparison needed after stage correction concerns only
steps on edges retained for the respective label. -/
def StepClose (a R α : ℝ) (V S H : ℕ → ℝ) (e : ℕ → ℕ) (K M : ℕ)
    (T U : Label → ℕ → Op) (C : ℝ) : Prop :=
  ∀ i m, m ∈ retained K (M+1) i → ∀ s, middle S H e m ≤ s → s < middle S H e (m+1) →
    ‖T i s - U i s‖ ≤ C * weight a R α V S H (outgoing S H e) K M s

def scores (r : HalfStay.Route) (S H : ℕ → ℝ) (e : ℕ → ℕ) (T : Label → ℕ → Op) :=
  pathScore S H e (beforeFlight r) (incoming r) T

theorem StepClose.scores (h : StepClose a R α V S H e K M T U C)
    (hw : Schedule a R V S H) (he : ∀ m, e m ≤ width K)
    (hA : 1 ≤ A) (hC : 0 ≤ C) (hend : EndpointBounds r K B)
    (ht : LocalBounds r S H e K (M+1) T A) (hu : LocalBounds r S H e K (M+1) U A) :
    Close K r.H (M+1) (Phase.scores r S H e T) (Phase.scores r S H e U)
      (budget a R α V S H K A B C M) := by
  let w := weight a R α V S H (outgoing S H e) K M
  have hw' (s : ℕ) : 0 ≤ w s := (hw.weight_pos ..).le
  have hc := prepared_close (w := w) hA hC hend ht hu (fun s _ => hw' s)
    (fun i _ _ t hb s hl hx => by
      obtain ⟨k,hk,ha,hb'⟩ := t.locate hb hl hx
      exact h i k hk s ha hb')
  have hr : ∑ s ∈ range (middle S H e (M+1)), w s ≤
      row a R α V S H (outgoing S H e) K M :=
    sum_le_sum_of_subset_of_nonneg (range_mono (Nat.le_succ _)) (fun _ _ _ => hw' _)
  have hb := hr.trans (row_le_prefixSup a R α V K M (common_allowed S H he))
  exact fun i x y t hy => (hc i x y t hy).trans
    (mul_le_mul_of_nonneg_left hb (cost_nonneg K A B hC))

theorem StepClose.pass {D : ℕ → ℝ} (h : StepClose a R α V S H e K M T U C)
    (hw : Schedule a R V S H) (he : ∀ m, e m ≤ width K)
    (hA : 1 ≤ A) (hC : 0 ≤ C) (hend : EndpointBounds r K B)
    (ht : LocalBounds r S H e K (M+1) T A) (hu : LocalBounds r S H e K (M+1) U A)
    (hd : D = budget a R α V S H K A B C)
    (hp : RoutePass r S H e T K (M+1) (reserve η D M))
    (hn : NewPass K r.H M (Phase.scores r S H e T) (3*η)) :
    RoutePass r S H e U K (M+1) (reserve η D (M+1)) ∧
    NewPass K r.H M (Phase.scores r S H e U) (3*η - D M) := by
  rw [reserve_succ]
  have hx := h.scores hw he hA hC hend ht hu
  rw [← hd] at hx
  exact ⟨Pass.perturb hp hx,hn.perturb hx⟩

end Kirchhoff.Weights.Phase
