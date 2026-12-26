module

public import Kirchhoff.Cascade.BandSchedule
public import Kirchhoff.Cascade.BandTransport
public import Kirchhoff.Cascade.TrialBand

@[expose] public section

/-!
# From elementary passive transfers to the boundary rows of the trial table

The inward product starts at the outer stamp on either side of a switch.
Its length is exactly the number of elementary returns and central flights
in the specified finite band. The same perturbation estimate controls the
boundary equation and every outward value in the trial table.
-/

noncomputable section

namespace Kirchhoff.Cascade.Trial

open Directions BandTransport BandLimit Products Filter Finset
open scoped Topology

variable {N K : ℕ} {w : ℕ → ℕ} {s : Node N w} {i : Mode N}

/-- At index zero the absent mode has an incoming past band. At the last
index the absent mode has an outgoing future band. -/
def switchSide (s : Node N w) : BandSide :=
  if index s = 0 then .past else .future

theorem switch_intro (h : index s = 0) (ha : i.val ∈ activeAt (edge s))
    (he : i.val ∉ supportAt (chart s)) : edge s = introEdge i.val := by
  rw [chart_start h, mem_support_iff] at he
  rw [mem_active_iff] at ha
  omega

theorem switch_remove (h : index s = length w (edge s)) (ha : i.val ∈ activeAt (edge s))
    (he : i.val ∉ supportAt (chart s)) : edge s = removeEdge i.val := by
  rw [chart_end h, mem_support_iff] at he
  rw [mem_active_iff] at ha
  omega

theorem switch_mark (hs : Endpoint s) (ha : i.val ∈ activeAt (edge s))
    (he : i.val ∉ supportAt (chart s)) :
    chart s = HalfStay.endpointMark i.val (switchSide s) := by
  rcases hs with h | h
  · rw [chart_start h, switchSide, ite_eq_left h, HalfStay.endpointMark]
    exact switch_intro h ha he
  · have hne : index s ≠ 0 := by rw [h]; exact (length_pos ..).ne'
    rw [chart_end h, switchSide, ite_eq_right hne, HalfStay.endpointMark, switch_remove h ha he]

theorem endpoint_stamp (hs : Endpoint s) : stamp s = offset w (chart s) := by
  rcases hs with h | h
  · rw [chart_start h, stamp, h, Nat.add_zero]
  · rw [chart_end h, offset_succ, stamp, h]

private theorem offset_diff (w : ℕ → ℕ) {a b : ℕ} (h : a ≤ b) :
    offset w b - offset w a = ∑ m ∈ Ico a b, length w m := by
  unfold offset
  rw [← sum_range_add_sum_Ico _ h, Nat.add_sub_cancel_left]

/-- A past band can be empty at the first switch. Future bands end at the
actual truncation whenever the prescribed outer mark lies beyond it. -/
theorem bandStamp_span (hK : 0 < K) (hs : Endpoint s) (ha : i.val ∈ activeAt (edge s))
    (he : i.val ∉ supportAt (chart s)) :
    spanLength (outerStamp K s i) (stamp s) = ∑ m ∈ (match switchSide s with
      | .past => pastBand K i.val | .future => futureBand K N i.val), length w m := by
  rw [endpoint_stamp hs, switch_mark hs ha he]
  rcases hs with h | h
  · have hle : 4 * (i.val.1 - K) ≤ introEdge i.val := by
      unfold introEdge
      cases i.val.2 <;> simp only <;> omega
    have hm := (offset_strictMono w).monotone hle
    simp only [switchSide, outerStamp, ite_eq_left h, HalfStay.endpointMark, spanLength,
      max_eq_right hm, min_eq_left hm, offset_diff w hle, pastBand]
  · have hne : index s ≠ 0 := by rw [h]; exact (length_pos ..).ne'
    have hle : removeEdge i.val + 1 ≤ 4 * min N (i.val.1 + K + 1) := by
      have hcut := edge_lt s
      rw [switch_remove h ha he] at hcut
      have hm : removeEdge i.val ≤ 4 * i.val.1 + 2 := by
        unfold removeEdge
        cases i.val.2 <;> simp only <;> omega
      omega
    have hm := (offset_strictMono w).monotone hle
    simp only [switchSide, outerStamp, ite_eq_right hne, HalfStay.endpointMark, spanLength,
      max_eq_left hm, min_eq_right hm, offset_diff w hle, futureBand]

variable {A : ℕ → Transfer} {o t : ℕ} {a : Arcs} {e : Plane} {B c ε ξ : ℝ}

/-- Transfer of the normalized estimates to a boundary row in maximum norm
and an outward bound on every physical stamp of this band. -/
theorem row_and_move (he : ‖e‖ = 1) (hB : 0 ≤ B) (hc : 0 < c) (hc' : c ≤ 2)
    (hd : ∀ j, (A j).toContinuousLinearMap.det = 1)
    (hlen : a.count = spanLength o t) (hv : a.Valid) (hb : a.Bounded B)
    (hξ : ∑ j ∈ range a.count, ‖inward A o t j - a.T j‖ ≤ ξ)
    (hgap : a.count ≠ 0 → c ≤ ‖a.weight⁻¹ • a.transfer‖ ∧
      ‖defect (a.weight⁻¹ • a.transfer) e‖ ≤ ε)
    (hε : 0 ≤ ε) (hs : ε + 2 * (B * (Real.exp (B * ξ) - 1)) ≤ c / 2) :
    ‖normal (bandProduct A o t) e - normal 1 e‖ ≤
      2 * (2 * (ε + B * (Real.exp (B * ξ) - 1)) / c) ∧
    ∀ v : Pair, asPair.symm v ∈ line (bandProduct A o t) e → ∀ r ∈ Set.uIcc t o,
      ‖move A t r v‖ ≤ (2 * (2 * (B * Real.exp (B * ξ)) / c)) * ‖v‖ := by
  have hgap' (hn : a.count ≠ 0) :
      c ≤ ‖segment (scaled a.T a.g) 0 a.count‖ ∧
      ‖defect (segment (scaled a.T a.g) 0 a.count) e‖ ≤ ε := by
    rw [segment_scaled]
    exact hgap hn
  have h := band_bound he hB hc hc' hv.2 (inward_det hd o t) hb hξ hgap' hε hs
  rw [hlen] at h
  refine ⟨(normal_close (bandProduct_det hd o t) he).trans
    (mul_le_mul_of_nonneg_left h.2.2.1 (by norm_num)), ?_⟩
  exact fun _ hx _ hr => move_le_of_line hd (by positivity)
    (fun k hk z hz => ((h.2.2.2 k hk).2 z hz).2) hx hr

/-- The tolerance for the trial perturbation and the reference direction
error can be selected together. The final line bound does not worsen as the
required boundary-row accuracy is reduced. -/
theorem band_tolerance (B : ℝ) (hc : 0 < c) {η : ℝ} (hη : 0 < η) :
    ∃ ξ : ℝ, 0 < ξ ∧ ξ + 2 * (B * (Real.exp (B * ξ) - 1)) ≤ c / 2 ∧
      2 * (2 * (ξ + B * (Real.exp (B * ξ) - 1)) / c) ≤ η ∧
      B * Real.exp (B * ξ) ≤ B + 1 := by
  have h₁ : Tendsto (fun x => x + 2 * (B * (Real.exp (B * x) - 1))) (𝓝[>] 0) (𝓝 0) := by
    have h : Continuous (fun x => x + 2 * (B * (Real.exp (B * x) - 1))) := by fun_prop
    simpa using (h.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  have h₂ : Tendsto (fun x => 2 * (2 * (x + B * (Real.exp (B * x) - 1)) / c))
      (𝓝[>] 0) (𝓝 0) := by
    have h : Continuous (fun x => 2 * (2 * (x + B * (Real.exp (B * x) - 1)) / c)) := by
      fun_prop
    simpa using (h.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  have h₃ : Tendsto (fun x => B * Real.exp (B * x)) (𝓝[>] 0) (𝓝 B) := by
    have h : Continuous (fun x => B * Real.exp (B * x)) := by fun_prop
    simpa using (h.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  obtain ⟨x, hx, a, b, d⟩ := ((eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Set.Ioi 0)).and
    ((h₁.eventually_lt_const (half_pos hc)).and ((h₂.eventually_lt_const hη).and
      (h₃.eventually_lt_const (show B < B + 1 by linarith))))).exists
  exact ⟨x, hx, a.le, b.le, d.le⟩

variable {p : HalfStay.Route} {T : ℕ → Mode N → Transfer} {v : Node N w → Mode N → Plane}

/-- Oriented error, accumulated over individual short flights of a physical
band. A reversed future band starts at the last physical flight. -/
def BandError (p : HalfStay.Route) (K : ℕ) (w : ℕ → ℕ)
    (T : ℕ → Mode N → Transfer) (ξ : ℝ) : Prop :=
  ∀ s : Node N w, Endpoint s → ∀ i : Mode N, i.val ∈ activeAt (edge s) →
    i.val ∉ supportAt (chart s) →
    let z := band p w K N i.val (switchSide s)
    ∑ j ∈ range z.count,
      ‖inward (fun k => T k i) (outerStamp K s i) (stamp s) j - z.T j‖ ≤ ξ

/-- The ideal unit direction at each switch is selected in the physical
coordinates of the marked return. No direction is tested at a shared mode. -/
def SwitchDirections (p : HalfStay.Route) (v : Node N w → Mode N → Plane) : Prop :=
  (∀ s i, ‖v s i‖ = 1) ∧
    ∀ s, Endpoint s → ∀ i : Mode N, i.val ∈ activeAt (edge s) →
      i.val ∉ supportAt (chart s) → HalfStay.Endpoint (p.U i.val (chart s)) (switchSide s) (v s i)

/-- Joint estimate for every external row, including the length-zero case. -/
theorem cost_and_rows {U η : ℝ} (hK : 0 < K) (hp : p.Returns K)
    (hB : 1 ≤ B) (hc : 0 < c) (hc' : c ≤ 2) (hξ : 0 < ξ)
    (hsmall : ξ + 2 * (B * (Real.exp (B * ξ) - 1)) ≤ c / 2)
    (hrow : 2 * (2 * (ξ + B * (Real.exp (B * ξ) - 1)) / c) ≤ η)
    (hexp : B * Real.exp (B * ξ) ≤ B + 1)
    (hbound : ∀ i d, (band p w K N i d).Bounded B)
    (hband : Parameters.BandEstimates p.model p.transfer p.multiplier K w c U ξ)
    (hd : ∀ j i, (T j i).toContinuousLinearMap.det = 1)
    (hv : SwitchDirections p v) (herr : BandError p K w T ξ) :
    BandCost K T v (2 * (2 * (B+1) / c)) ∧
    ∀ s, Endpoint s → ∀ i : Mode N, i.val ∈ activeAt (edge s) → i.val ∉ supportAt (chart s) →
      ‖boundaryRow K T s i (v s i) - normal 1 (v s i)‖ ≤ η := by
  have joint (s : Node N w) (hs : Endpoint s) (i : Mode N) (ha : i.val ∈ activeAt (edge s))
      (he : i.val ∉ supportAt (chart s)) :
      ‖boundaryRow K T s i (v s i) - normal 1 (v s i)‖ ≤
        2 * (2 * (ξ + B * (Real.exp (B * ξ) - 1)) / c) ∧
      ∀ y : Pair, asPair.symm y ∈ line (bandProduct (fun k => T k i)
        (outerStamp K s i) (stamp s)) (v s i) → ∀ r ∈ Set.uIcc (stamp s) (outerStamp K s i),
        ‖move (fun k => T k i) (stamp s) r y‖ ≤ (2 * (2 * (B * Real.exp (B * ξ)) / c)) * ‖y‖ := by
    have hlen : (band p w K N i.val (switchSide s)).count =
        spanLength (outerStamp K s i) (stamp s) := by
      rw [count_band, bandStamp_span hK hs ha he]
      rfl
    refine row_and_move (A := fun k => T k i) (hv.1 s i) (zero_le_one.trans hB) hc hc'
      (fun j => hd j i) hlen (valid_band hp w N _ _) (hbound _ _)
      (herr s hs i ha he) ?_ hξ.le hsmall
    intro hn
    rw [weight_band, transfer_band]
    have hl := hv.2 s hs i ha he
    rw [switch_mark hs ha he] at hl
    have hg := (hband.1 N i.val (switchSide s)).2
    have hsize := size_ne_zero hn
    exact ⟨hg.1, (hg.2 hsize _ (hv.1 s i) (HalfStay.Route.inner hp hsize hl)).le⟩
  refine ⟨?_, fun s hs i ha he => (joint s hs i ha he).1.trans hrow⟩
  intro s hs i ha he y hy r hr
  refine ((joint s hs i ha he).2 y hy r hr).trans ?_
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hexp (by norm_num)) hc.le) (by norm_num)) (norm_nonneg _)

/-- A single outward bound works for every row tolerance, every generation
cut, and every trial system whose accumulated error is small enough. -/
theorem uniform_bandCost (hK : 0 < K) (hp : p.Returns K) (hf : (p.recorded K).Finite)
    (hc : 0 < c) (hc' : c ≤ 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ η : ℝ, 0 < η → ∃ ξ : ℝ, 0 < ξ ∧
      ∀ {N : ℕ} {w : ℕ → ℕ} {U : ℝ} {T : ℕ → Mode N → Transfer}
        {v : Node N w → Mode N → Plane},
      Parameters.BandEstimates p.model p.transfer p.multiplier K w c U ξ →
      (∀ j i, (T j i).toContinuousLinearMap.det = 1) →
      SwitchDirections p v → BandError p K w T ξ →
      BandCost K T v C ∧
      ∀ s, Endpoint s → ∀ i : Mode N, i.val ∈ activeAt (edge s) → i.val ∉ supportAt (chart s) →
        ‖boundaryRow K T s i (v s i) - normal 1 (v s i)‖ ≤ η := by
  obtain ⟨B, hB, hbound⟩ := bounded_band hp hf
  refine ⟨2 * (2 * (B+1) / c), by have := zero_lt_one.trans_le hB; positivity, ?_⟩
  intro η hη
  obtain ⟨ξ, hξ, hsmall, hrow, hexp⟩ := band_tolerance B hc hη
  refine ⟨ξ, hξ, ?_⟩
  intro N w U T v hband hd hv herr
  exact cost_and_rows hK hp hB hc hc' hξ hsmall hrow hexp (hbound w N) hband hd hv herr

end Kirchhoff.Cascade.Trial
