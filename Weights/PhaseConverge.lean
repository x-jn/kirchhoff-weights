module

public import Weights.PhaseCell
public import Weights.PhaseDrift
public import Weights.PhaseLimit
public import Weights.PhaseParameters

@[expose] public section

/-!
# Passage of the preparation estimates to an infinite path

A finite half can be read on every sufficiently long approximation.
Once its factors have converged, the period and error arrays of one
late approximation remain valid at the limit with any fixed positive
slack. This argument needs no compactness of the auxiliary arrays.
-/

noncomputable section
namespace Kirchhoff.Weights.Phase

open Cascade Cascade.Directions Cascade.Products Finset Filter
open scoped Topology Classical

variable {r : HalfStay.Route} {K M j k : ℕ} {S H D : ℕ → ℝ}
    {e : ℕ → ℕ} {T : ℕ → Label → ℕ → Op} {U : Label → ℕ → Op}
    {A B q δ δ' η C c θ μ : ℝ} {i : Label}

def BandLimitAt (S H : ℕ → ℝ) (e : ℕ → ℕ) (K : ℕ)
    (T : ℕ → Label → ℕ → Op) (U : Label → ℕ → Op) : Prop :=
  ∀ i s, Seen S H e K i s → Tendsto (fun M => T M i s) atTop (𝓝 (U i s))

theorem BandLimitAt.sample (h : BandLimitAt S H e K T U) (r : HalfStay.Route)
    (hj : j/2 ∈ bands K i) (hk : k < blockLength S H e j) :
    Tendsto (fun M => (observed r S H e (T M) i j).A k)
      atTop (𝓝 ((observed r S H e U i j).A k)) := by
  let d := r.data i j
  let m := halfCut S H e j
  let n := blockLength S H e j
  have ht : m + timeAt d n k < halfEnd S H e j :=
    (Nat.add_lt_add_left (timeAt_lt d hk) m).trans_eq (block_end ..)
  have hs : Seen S H e K i (m + timeAt d n k) :=
    ⟨j/2,hj,(edge_le_half ..).trans (Nat.le_add_right ..),
      ht.trans_le (half_end_le _ _ _ (Nat.lt_succ_self _))⟩
  have hc : Continuous (fun X => orient d X) := by
    by_cases ho : d.out
    · simpa only [orient,ite_eq_left ho] using
        (show Continuous (fun x => adjugate x) from continuous_adjugate)
    simp only [orient,ite_eq_right ho]
    exact continuous_id
  simp only [observed,sample_time _ _ _ hk]
  exact hc.continuousAt.tendsto.comp (h i _ hs)

theorem BandLimitAt.flight (h : BandLimitAt S H e K T U) (r : HalfStay.Route)
    (hj : j/2 ∈ bands K i) (ho : (r.data i j).out) :
    Tendsto (fun M => (observed r S H e (T M) i j).flight)
      atTop (𝓝 (observed r S H e U i j).flight) := by
  simp only [observed,Phase.sample,block_end]
  exact h i _ ⟨j/2,hj,(edge_le_half ..).trans (block_order ..).1,
    flight_lt_middle S H e (Nat.lt_succ_self _) ho⟩

theorem BandLimitAt.regular (h : BandLimitAt S H e K T U)
    (ht : ∀ M, RegularPath r S H e K M (T M) B q δ')
    (hd : ∀ i j, (U i j).det = 1) (hδ : δ' < δ) (N : ℕ) :
    RegularPath r S H e K N U B q δ := by
  refine ⟨hd,?_⟩
  intro i j hj
  have hx := (mem_retained.mp hj).1
  let X := fun M => observed r S H e (T M) i j
  let Y := observed r S H e U i j
  have hsum : Tendsto (fun M => ∑ k ∈ range Y.count, ‖(X M).A k - Y.A k‖)
      atTop (𝓝 0) := by
    have hw (k : ℕ) (hk : k ∈ range Y.count) :
        Tendsto (fun M => ‖(X M).A k - Y.A k‖) atTop (𝓝 0) := by
      have hh : Tendsto (fun M => (X M).A k) atTop (𝓝 (Y.A k)) :=
        h.sample r hx (mem_range.mp hk)
      simpa only [sub_self,norm_zero] using (hh.sub_const (Y.A k)).norm
    simpa only [sum_const_zero] using tendsto_finsetSum (range Y.count) hw
  have hflight : ∀ᶠ M in atTop, (r.data i j).out → ‖(X M).flight - Y.flight‖ ≤ δ-δ' := by
    by_cases ho : (r.data i j).out
    · have hf : Tendsto (fun M => (X M).flight) atTop (𝓝 Y.flight) := h.flight r hx ho
      have hf' : Tendsto (fun M => ‖(X M).flight - Y.flight‖) atTop (𝓝 0) := by
        simpa only [sub_self,norm_zero] using (hf.sub_const Y.flight).norm
      exact (hf'.eventually (ge_mem_nhds (sub_pos.mpr hδ))).mono fun _ h _ => h
    exact Eventually.of_forall fun _ h => (ho h).elim
  obtain ⟨m,hm,hx',hf⟩ := ((eventually_ge_atTop (j/2+1)).and
    ((hsum.eventually (ge_mem_nhds (sub_pos.mpr hδ))).and hflight)).exists
  obtain ⟨P,E,hp⟩ := (ht m).2 i j (mem_retained.mpr ⟨hx,hm⟩)
  refine ⟨P,fun k => E k + ‖(X m).A k - Y.A k‖,?_⟩
  exact (hp.move (Y := Y) rfl (fun k _ => sample_det _ (hd i) _ _ _) hx' hf).mono
    (by linarith)

theorem Budgeted.slack (h : Budgeted (δ/4) D) (M : ℕ) :
    allowance δ D M ≤ 3*δ/4 := by
  have hx := (h.2.1.sum_le_tsum (range M) (fun j _ => h.1 j)).trans h.2.2
  unfold allowance
  linarith

/-- At every finite cut of the limiting path the prepared transfer
bounds hold with the original constants. The conclusion also applies
to an independently constructed limit of the physical transfers. -/
theorem StablePath.prepared_limit (h : StablePath r S H e K T η D)
    (hb : Budgeted η D) (hD : Budgeted (δ/4) D) (hδ : 0 < δ)
    (hall : UniformBands r S H K B q δ A η C c θ μ)
    (ht : ∀ M, RegularPath r S H e K M (T M) B q (allowance δ D M))
    (hd : ∀ i j, (U i j).det = 1) (hx : BandLimitAt S H e K T U) :
    ∀ M, RegularPath r S H e K M U B q δ ∧ RoutePass r S H e U K M η ∧
      LocalBounds r S H e K M U A ∧ PreparedBands r S H e K M U C c θ μ := by
  intro M
  have hr := hx.regular (fun m => (ht m).mono (hD.slack m)) hd (by linarith : 3*δ/4 < δ) M
  have hp := h.limit_pass hb hx M
  obtain ⟨hl,hb'⟩ := hall e M U hr
  exact ⟨hr,hp,hl,hb' hp⟩

theorem StablePath.prepared_transfers (h : StablePath r S H e K T η D)
    (hb : Budgeted η D) (hD : Budgeted (δ/4) D) (hδ : 0 < δ)
    (hall : UniformBands r S H K B q δ A η C c θ μ)
    (ht : ∀ M, RegularPath r S H e K M (T M) B q (allowance δ D M)) :
    ∃ U : Label → ℕ → Op, (∀ i s, (U i s).det = 1) ∧ BandLimitAt S H e K T U ∧
      (∀ i s, ¬Seen S H e K i s → U i s = 1) ∧
      (∀ i a b, MarkTest K r.H i a b →
        Tendsto (fun M => scores r S H e (T M) i a b) atTop (𝓝 (scores r S H e U i a b))) ∧
      (∀ M, RegularPath r S H e K M U B q δ ∧ RoutePass r S H e U K M η ∧
        LocalBounds r S H e K M U A ∧ PreparedBands r S H e K M U C c θ μ) := by
  obtain ⟨U,hd,hx,hu,_,hp⟩ := h.limits hb (fun m => (ht m).1)
  exact ⟨U,hd,hx,hu,hp,h.prepared_limit hb hD hδ hall ht hd hx⟩

end Kirchhoff.Weights.Phase
