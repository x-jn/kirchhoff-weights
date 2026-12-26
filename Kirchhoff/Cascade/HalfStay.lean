module

public import Kirchhoff.Cascade.BandLimit
public import Kirchhoff.Cascade.Choices

@[expose] public section

set_option linter.concreteInstances false

/-!
# From geometric return tails to the waiting model

At an even half-stay, the returns are indexed outward from the cut, opposite
to chronological travel. Its chronological transfer therefore includes the
inverse of the indexed product, followed by the central flight. At an odd
half-stay the indexed returns already run in chronological order.

An adjacent pair of hyperbolic halves either meets at a shared mark or
straddles one central flight. At a shared mark the two eigenvalues are
separated by the unit circle. Across a flight, cancellation would produce
an exponentially decaying state at both ends.
-/

noncomputable section

namespace Kirchhoff.Cascade.HalfStay

open Filter Module Directions BandLimit Products
open scoped Topology Classical

/-- Geometric decay in the original time direction of this array of
returns, before division by the expanding multiplier. -/
def Decays (A : ℕ → Op) (v : Plane) : Prop :=
  ∃ M θ : ℝ, 0 ≤ M ∧ 0 ≤ θ ∧ θ < 1 ∧ ∀ n : ℕ, ‖segment A 0 n v‖ ≤ M * θ^n

/-- Data use the same forward marked period on both sides of a mark. -/
structure Data where
  out : Prop
  U : Op
  A : ℕ → Op
  flight : Op

/-- The limiting return in the direction of indexing. -/
def Data.target (d : Data) := if d.out then adjugate d.U else d.U

/-- Transfer in chronological order, with the central flight attached to
the half which ends at its source. -/
def Data.physical (d : Data) (n : ℕ) :=
  if d.out then d.flight * backwards d.A 0 n else segment d.A 0 n

def Data.hyper (d : Data) := 2 < |Elliptic.tr d.U|

structure Valid (d : Data) : Prop where
  unit : d.U.det = 1
  nonresonance : ∀ q : ℚ, Elliptic.tr d.U ≠ 2 * Real.cos (Real.pi * q)
  det : ∀ j, (d.A j).det = 1
  central : d.flight.det = 1
  tail : ∃ C q : ℝ, 0 ≤ C ∧ 0 ≤ q ∧ q < 1 ∧ ∀ j, ‖d.A j - d.target‖ ≤ C * q^j

/-- The fixed quantities used in a limiting half-stay. -/
structure Limit where
  b : ℝ
  D : Op
  v : Plane
  w : Row

def Limit.factor (a : Limit) (d : Data) (n : ℕ) : Op :=
  if d.hyper then rank a.v a.w
  else if d.out then a.D * d.U ^ n else d.U ^ n * a.D

def Limit.scaled (a : Limit) (d : Data) (n : ℕ) : Op :=
  (a.b⁻¹)^n • d.physical n

structure Hyperbolic (d : Data) (a : Limit) : Prop where
  large : 1 < |a.b|
  trace : a.b + a.b⁻¹ = Elliptic.tr d.U
  image : a.v ≠ 0
  row : a.w ≠ 0
  incoming : ¬d.out → d.U a.v = a.b • a.v ∧ (∀ x, a.w x = 0 ↔ Decays d.A x) ∧
    (∀ x, x ∈ LinearMap.range (rank a.v a.w).toLinearMap ↔ d.U x = a.b • x)
  outgoing : d.out → (∃ y, y ≠ 0 ∧ a.v = d.flight y ∧ Decays d.A y) ∧
    ∀ x, a.w x = 0 ↔ d.U x = a.b⁻¹ • x

structure Fits (d : Data) (a : Limit) : Prop where
  ell : ¬d.hyper → a.b = 1 ∧ IsUnit a.D
  hyp : d.hyper → Hyperbolic d a
  bounded : ∃ D : ℝ, 0 ≤ D ∧ ∀ r n, ‖segment d.A r n‖ ≤ D * |a.b|^n
  converges : Tendsto (fun n => a.scaled d n - a.factor d n) atTop (𝓝 0)

private theorem left_smul (a : ℝ) (U V : Op) : (a • U) * V = a • (U * V) := rfl

private theorem right_smul (a : ℝ) (U V : Op) : U * (a • V) = a • (U * V) := by
  exact ContinuousLinearMap.ext (fun x => map_smul U a (V x))

theorem tr_adj {U : Op} (hU : U.det = 1) :
    Elliptic.tr (adjugate U) = Elliptic.tr U := by
  have h := congrArg (fun T : Op => T * adjugate U)
    (cayley finrank_euclideanSpace_fin hU)
  change (U * U - Elliptic.tr U • U + 1) * adjugate U = 0 * adjugate U at h
  rw [add_mul, sub_mul, mul_assoc, left_smul, mul_adjugate hU,
    one_mul, mul_one, zero_mul] at h
  have he : adjugate U = Elliptic.tr U • (1 : Op) - U := by
    exact (eq_neg_of_add_eq_zero_right h).trans (by abel)
  rw [he]
  change LinearMap.trace ℝ Plane (Elliptic.tr U • (1 : Op) - U).toLinearMap = _
  rw [ContinuousLinearMap.toLinearMap_sub, ContinuousLinearMap.toLinearMap_smul,
    ContinuousLinearMap.toLinearMap_one, map_sub, map_smul, LinearMap.trace_one,
    finrank_euclideanSpace_fin, smul_eq_mul]
  change Elliptic.tr U * (↑(2:ℕ) : ℝ) - Elliptic.tr U = _
  push_cast
  ring

theorem Valid.elliptic {d : Data} (h : Valid d) (hh : ¬d.hyper) :
    Elliptic.Hyp d.U := Factors.elliptic_of_not_hyper h.unit h.nonresonance hh

theorem member_rank {L : Op} {v : Plane} {w : Row}
    (hw : w ≠ 0) (hl : L = rank v w) :
    v ∈ LinearMap.range L.toLinearMap := by
  have h : ∃ y, w y ≠ 0 := by
    by_contra! hz
    exact hw (ContinuousLinearMap.ext hz)
  obtain ⟨y, hy⟩ := h
  refine ⟨(w y)⁻¹ • y, ?_⟩
  rw [hl]
  change w ((w y)⁻¹ • y) • v = v
  rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hy, one_smul]

theorem kernel_rank {L : Op} {v : Plane} {w : Row}
    (hv : v ≠ 0) (hl : L = rank v w) (x : Plane) :
    w x = 0 ↔ L x = 0 := by
  rw [hl]
  change w x = 0 ↔ w x • v = 0
  simp [smul_eq_zero, hv]

private theorem rank_left (T : Op) (x : Plane) (w : Row) :
    T * rank x w = rank (T x) w := by
  apply ContinuousLinearMap.ext
  intro y
  exact map_smul T (w y) x

variable {d : Data} {a : Limit}

theorem Valid.target_unit (h : Valid d) : d.target.det = 1 := by
  unfold Data.target
  split <;> simp [det_adjugate, h.unit]

theorem Valid.target_trace (h : Valid d) : Elliptic.tr d.target = Elliptic.tr d.U := by
  unfold Data.target
  split
  · exact tr_adj h.unit
  · rfl

theorem Valid.flight_unit (h : Valid d) : IsUnit d.flight :=
  unit_of_det_ne_zero (by rw [h.central]; exact one_ne_zero)

theorem Valid.flight_injective (h : Valid d) : Function.Injective d.flight :=
  (show Function.LeftInverse (adjugate d.flight) d.flight from inv_apply h.central).injective

theorem Valid.elliptic_limit (h : Valid d) (hh : ¬ d.hyper) :
    ∃ a : Limit, Fits d a := by
  have ht : Elliptic.Hyp d.target := ⟨h.target_unit, h.target_trace.symm ▸
    (h.elliptic hh).elliptic⟩
  obtain ⟨C, q, hC, hq, hq1, he⟩ := h.tail
  obtain ⟨D, hD, hbound, _⟩ := geometric_products (by positivity)
    (ht.norm_pow_le finrank_euclideanSpace_fin) hC hq hq1 he
  by_cases ho : d.out
  · obtain ⟨B, _, hB, hlim⟩ := outgoing_elliptic ht hC hq hq1 he h.det
    let a : Limit := ⟨1, d.flight * B, 0, 0⟩
    refine ⟨a, fun _ => ⟨rfl, h.flight_unit.mul hB⟩, fun h' => (hh h').elim,
      ⟨D, hD, ?_⟩, ?_⟩
    · simpa [a] using hbound
    · simpa [a, Limit.scaled, Data.physical, Limit.factor, Data.target,
        ho, hh, mul_sub, mul_assoc] using hlim.const_mul d.flight
  · obtain ⟨B, _, hB, _, hlim⟩ :=
      elliptic_half finrank_euclideanSpace_fin ht hC hq hq1 he h.det
    let a : Limit := ⟨1, B, 0, 0⟩
    refine ⟨a, fun _ => ⟨rfl, hB⟩, fun h' => (hh h').elim, ⟨D, hD, ?_⟩, ?_⟩
    · simpa [a] using hbound
    · simpa [a, Limit.scaled, Data.physical, Limit.factor, Data.target,
        ho, hh] using hlim

theorem Valid.hyperbolic_outgoing (h : Valid d) (hh : d.hyper) (ho : d.out) :
    ∃ a : Limit, Fits d a := by
  obtain ⟨C, q, hC, hq, hq1, he⟩ := h.tail
  have ht : 2 < |Elliptic.tr d.target| := by rw [h.target_trace]; exact hh
  obtain ⟨b, D, L, hb, htr, hD, hbound, hlim, hne, hr, _, hker, him⟩ :=
    outgoing_hyperbolic h.target_unit ht hC hq hq1 he h.det
  obtain ⟨v, w, hv, hw, hrank⟩ := rank_one_factor hne hr
  let a : Limit := ⟨b, 0, d.flight v, w⟩
  have hf : d.flight v ≠ 0 :=
    fun h₀ => hv (h.flight_injective (h₀.trans (map_zero d.flight).symm))
  refine ⟨a, fun h' => (h' hh).elim, fun _ =>
    ⟨hb, htr.trans h.target_trace, hf, hw, fun h' => (h' ho).elim,
      fun _ => ⟨⟨v, hv, rfl, (him v).mp (member_rank hw hrank)⟩, ?_⟩⟩,
    ⟨D, hD, ?_⟩, ?_⟩
  · intro x
    simpa only [Data.target, ite_eq_left ho, adjugate_adjugate]
      using (kernel_rank hv hrank x).trans (hker x)
  · simpa only [backwards, norm_adjugate] using hbound
  · have ht' := (hlim.const_mul d.flight).sub_const (d.flight * L)
    simpa [a, Limit.scaled, Data.physical, Limit.factor, ho, hh, hrank, rank_left,
      right_smul] using ht'

theorem Valid.hyperbolic_incoming (h : Valid d) (hh : d.hyper) (ho : ¬ d.out) :
    ∃ a : Limit, Fits d a := by
  obtain ⟨C, q, hC, hq, hq1, he⟩ := h.tail
  simp only [Data.target, ite_eq_right ho] at he
  obtain ⟨b, D, L, hb, htr, hD, hbound, hlim, hne, hr, _, him, hker⟩ :=
    hyperbolic_half finrank_euclideanSpace_fin h.unit hh hC hq hq1 he h.det
  obtain ⟨v, w, hv, hw, hrank⟩ := rank_one_factor hne hr
  let a : Limit := ⟨b, 0, v, w⟩
  refine ⟨a, fun h' => (h' hh).elim, fun _ =>
    ⟨hb, htr, hv, hw,
      fun _ => ⟨(him v).mp (member_rank hw hrank),
        fun x => (kernel_rank hv hrank x).trans (hker x),
        fun x => by simpa only [hrank] using him x⟩, fun h' => (ho h').elim⟩,
    ⟨D, hD, hbound⟩, ?_⟩
  simpa [a, Limit.scaled, Data.physical, Limit.factor, ho, hh, hrank]
    using hlim.sub_const L

theorem Valid.limit_exists (h : Valid d) : ∃ a : Limit, Fits d a := by
  by_cases hh : d.hyper
  · by_cases ho : d.out
    · exact h.hyperbolic_outgoing hh ho
    · exact h.hyperbolic_incoming hh ho
  · exact h.elliptic_limit hh


/-- Selection only depends on the indexed return array, the flight and
the common period. Repeated data yield literally identical factors. -/
def Data.limit (d : Data) : Limit :=
  if h : Valid d then Classical.choose h.limit_exists else ⟨1, 1, 0, 0⟩

theorem Valid.fits (h : Valid d) : Fits d d.limit := by
  rw [Data.limit, dite_eq_left h]
  exact Classical.choose_spec h.limit_exists

theorem Fits.large (h : Fits d a) : 1 ≤ |a.b| := by
  by_cases hh : d.hyper
  · exact (h.hyp hh).large.le
  · rw [(h.ell hh).1, abs_one]

theorem Hyperbolic.shared {d' : Data} {a' : Limit}
    (h : Hyperbolic d a) (h' : Hyperbolic d' a')
    (hin : ¬ d.out) (hout : d'.out) (hu : d.U = d'.U) :
    a'.w a.v ≠ 0 := by
  intro hz
  have h₁ := (h.incoming hin).1
  have h₂ := ((h'.outgoing hout).2 a.v).mp hz
  rw [hu] at h₁
  have he : a.b = a'.b⁻¹ := smul_left_injective ℝ h.image (h₁.symm.trans h₂)
  exact (ne_of_gt ((root_small h'.large).trans h.large)) (congrArg abs he)

theorem Hyperbolic.across {d' : Data} {a' : Limit}
    (h : Hyperbolic d a) (h' : Hyperbolic d' a')
    (hout : d.out) (hin : ¬ d'.out)
    (hex : ∀ x, Decays d.A x → Decays d'.A (d.flight x) → x = 0) :
    a'.w a.v ≠ 0 := by
  intro hz
  obtain ⟨x, hx, hv, hdec⟩ := (h.outgoing hout).1
  have hdec' := ((h'.incoming hin).2.1 a.v).mp hz
  rw [hv] at hdec'
  exact hx (hex x hdec hdec')

/-- The indexing of the central flights is by edges. The indexing of
periods is by marks. The indexing of tails is by half-stays. -/
structure Route where
  U : Label → ℕ → Op
  A : Label → ℕ → ℕ → Op
  flight : Label → ℕ → Op

namespace Route

variable {p : Route} {K : ℕ}

def data (p : Route) (i : Label) (r : ℕ) : Data :=
  ⟨r % 2 = 0, p.U i (halfMark r), p.A i r, p.flight i (r/2)⟩

def recorded (p : Route) (K : ℕ) : Set Data :=
  {d | ∃ i r, r / 2 ∈ bands K i ∧ p.data i r = d}

def H (p : Route) (i : Label) (m : ℕ) : Prop := 2 < |Elliptic.tr (p.U i m)|

def model (p : Route) : Model where
  H := p.H
  U := p.U
  D i r := (p.data i r).limit.D
  v i r := (p.data i r).limit.v
  w i r := (p.data i r).limit.w

def multiplier (p : Route) (i : Label) (r : ℕ) : ℝ := (p.data i r).limit.b

def transfer (p : Route) (i : Label) (r : ℕ) : ℕ → Op := (p.data i r).physical

def scaledTransfer (p : Route) (i : Label) (r : ℕ) : ℕ → Op :=
  fun k => (p.multiplier i r)⁻¹ ^ k • p.transfer i r k

def Nondecay (p : Route) (K : ℕ) : Prop :=
  ∀ i m, m ∈ bands K i → p.H i m → p.H i (m+1) →
    ∀ x, Decays (p.A i (2*m)) x → Decays (p.A i (2*m+1)) (p.flight i m x) → x = 0

def Returns (p : Route) (K : ℕ) : Prop :=
  ∀ i r, r/2 ∈ bands K i → Valid (p.data i r)

theorem Returns.mem (h : p.Returns K) (hd : d ∈ p.recorded K) : Valid d := by
  obtain ⟨i, r, hr, rfl⟩ := hd
  exact h i r hr

theorem finite_recorded {σ : Type*} [Finite σ] {m : ℕ} [NeZero m]
    {a f g : ℝ} (ha : 0 < a) (b : Factors.Values m)
    (t : σ → Factors.EdgeData → ℝ → Data)
    (h : ∀ i r, r / 2 ∈ bands K i → ∃ s,
      t s (Factors.edgeData a f g b (r/2)) (Factors.localFreq a f g b (r/2) i) =
        p.data i r) :
    (p.recorded K).Finite := by
  apply (Factors.finite_templates ha f g b K t).subset
  rintro _ ⟨i, r, hr, rfl⟩
  obtain ⟨s, hs⟩ := h i r hr
  exact ⟨s, i, r/2, hr, hs⟩

theorem adjacent (h : p.Returns K) (hn : p.Nondecay K) {i : Label} {r : ℕ}
    (g : Gap (bands K) p.model.H i r (r+1)) :
    p.model.w i (r+1) (p.model.v i r) ≠ 0 := by
  have hl := (h i r (g.covered r le_rfl (by omega))).fits.hyp g.left
  have hr := (h i (r+1) (g.covered (r+1) (by omega) le_rfl)).fits.hyp g.right
  by_cases hp : r % 2 = 0
  · apply hl.across hr hp (show (r+1) % 2 ≠ 0 by omega)
    have h₁ : p.H i (r/2) := by
      rw [show r/2 = halfMark r by unfold halfMark; omega]
      exact g.left
    have h₂ : p.H i (r/2+1) := by
      rw [show r/2+1 = halfMark (r+1) by unfold halfMark; omega]
      exact g.right
    have hex := hn i (r/2) (g.covered r le_rfl (by omega)) h₁ h₂
    rw [show 2*(r/2) = r by omega] at hex
    exact hex
  · apply hl.shared hr hp (show (r+1) % 2 = 0 by omega)
    change p.U i (halfMark r) = p.U i (halfMark (r+1))
    rw [show halfMark r = halfMark (r+1) by unfold halfMark; omega]


theorem finiteTypes (h : p.Returns K) (hn : p.Nondecay K) (hs : (p.recorded K).Finite) :
    p.model.FiniteTypes K := by
  have hs' := hs.subset (show {d | d ∈ p.recorded K ∧ ¬ d.hyper} ⊆ p.recorded K from
    fun _ h' => h'.1)
  have hs'' := hs.subset (show {d | d ∈ p.recorded K ∧ d.hyper} ⊆ p.recorded K from
    fun _ h' => h'.1)
  refine ⟨?_, ?_, ?_, fun _ _ g => adjacent h hn g⟩
  · have hf := hs'.image Data.U
    refine ⟨hf.toFinset, ?_, ?_, ?_⟩
    · intro T hT
      obtain ⟨d, ⟨hd,hne⟩, rfl⟩ := hf.mem_toFinset.mp hT
      exact (h.mem hd).elliptic hne
    · intro T hT
      obtain ⟨d, ⟨hd,_⟩, rfl⟩ := hf.mem_toFinset.mp hT
      exact (h.mem hd).nonresonance
    · intro i r hr hh
      exact hf.mem_toFinset.mpr ⟨p.data i r, ⟨⟨i,r,hr,rfl⟩, hh⟩, rfl⟩
  · have hf := hs'.image (fun d => d.limit.D)
    refine ⟨hf.toFinset, ?_, ?_⟩
    · intro T hT
      obtain ⟨d, ⟨hd,hne⟩, rfl⟩ := hf.mem_toFinset.mp hT
      exact ((h.mem hd).fits.ell hne).2
    · intro i r hr hh
      exact hf.mem_toFinset.mpr ⟨p.data i r, ⟨⟨i,r,hr,rfl⟩, hh⟩, rfl⟩
  · have hf := hs''.image (fun d => (d.limit.v, d.limit.w))
    refine ⟨hf.toFinset, ?_, ?_⟩
    · intro T hT
      obtain ⟨d, ⟨hd,hh⟩, rfl⟩ := hf.mem_toFinset.mp hT
      have ht := (h.mem hd).fits.hyp hh
      exact ⟨ht.image, ht.row⟩
    · intro i r hr hh
      exact hf.mem_toFinset.mpr ⟨p.data i r, ⟨⟨i,r,hr,rfl⟩, hh⟩, rfl⟩

theorem multiplier_ge (h : p.Returns K) (i : Label) (r : ℕ)
    (hr : r/2 ∈ bands K i) : 1 ≤ |p.multiplier i r| := (h i r hr).fits.large

theorem factor_eq (p : Route) (n : ℕ → ℕ) (i : Label) (r : ℕ) :
    p.model.factor n i r =
    (p.data i r).limit.factor (p.data i r) (n (halfMark r)) := by
  by_cases hh : 2 < |Elliptic.tr (p.U i (halfMark r))| <;> by_cases ho : r % 2 = 0 <;>
    simp [Model.factor, model, H, data, Limit.factor, Data.hyper, hh, ho]

/-- One threshold works for all marks, all compatible itineraries of waits
and every generation cutoff. -/
theorem approximates (h : p.Returns K) (hs : (p.recorded K).Finite) :
    p.model.Approximates K p.scaledTransfer := by
  intro ε hε
  have he : ∀ᶠ k : ℕ in atTop, ∀ d ∈ p.recorded K,
      ‖d.limit.scaled d k - d.limit.factor d k‖ < ε := by
    apply (eventually_all_finite hs).mpr
    intro d hd
    have hl := tendsto_zero_iff_norm_tendsto_zero.mp (h.mem hd).fits.converges
    exact hl.eventually (gt_mem_nhds hε)
  obtain ⟨L,hL⟩ := eventually_atTop.mp he
  refine ⟨L, fun n hn i r hr => ?_⟩
  rw [factor_eq]
  exact hL _ (hn _) (p.data i r) ⟨i,r,hr,rfl⟩

/-- Uniform bound for every subproduct of one half, including subproducts
which do not meet the cut. -/
theorem return_bound (h : p.Returns K) (hs : (p.recorded K).Finite) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ i r, r/2 ∈ bands K i →
      ∀ j k, ‖segment (p.A i r) j k‖ ≤ D * |p.multiplier i r|^k := by
  have he : ∀ᶠ D : ℝ in atTop, ∀ d ∈ p.recorded K,
      ∀ j k, ‖segment d.A j k‖ ≤ D * |d.limit.b|^k := by
    apply (eventually_all_finite hs).mpr
    intro d hd
    obtain ⟨B,_,hB⟩ := (h.mem hd).fits.bounded
    filter_upwards [eventually_ge_atTop B] with D hD j k
    exact (hB j k).trans (mul_le_mul_of_nonneg_right hD (by positivity))
  obtain ⟨D,hD,hb⟩ := ((eventually_ge_atTop (1:ℝ)).and he).exists
  exact ⟨D, hD, fun i r hr => hb (p.data i r) ⟨i,r,hr,rfl⟩⟩

theorem flight_bound (hs : (p.recorded K).Finite) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ i m, m ∈ bands K i → ‖p.flight i m‖ ≤ D := by
  have he : ∀ᶠ D : ℝ in atTop, ∀ d ∈ p.recorded K, ‖d.flight‖ ≤ D :=
    (eventually_all_finite hs).mpr fun d _ => eventually_ge_atTop _
  obtain ⟨D, hD, hb⟩ := ((eventually_ge_atTop (1:ℝ)).and he).exists
  refine ⟨D, hD, fun i m hm => ?_⟩
  have hr : 2*m/2 = m := by omega
  simpa only [data, hr] using hb (p.data i (2*m)) ⟨i, 2*m, by rw [hr]; exact hm, rfl⟩

theorem flight_det (h : p.Returns K) (i : Label) (m : ℕ) (hm : m ∈ bands K i) :
    (p.flight i m).det = 1 := by
  have hr : 2*m/2 = m := by omega
  simpa only [data, hr] using (h i (2*m) (by rw [hr]; exact hm)).central

/-- Uniform approximation and finite types follow from physical return data
and the two separate noncancellation tests. -/
theorem realize (h : p.Returns K) (hn : p.Nondecay K) (hs : (p.recorded K).Finite) :
    p.model.FiniteTypes K ∧
      p.model.Approximates K (Model.signed p.multiplier p.transfer) ∧
      (∀ i r, r/2 ∈ bands K i → 1 ≤ |p.multiplier i r|) :=
  ⟨finiteTypes h hn hs, approximates h hs, multiplier_ge h⟩

end Route

/-- The signed multiplier is unique on the exterior of the unit disk. -/
theorem multiplier_unique {b c : ℝ} (hb : 1 < |b|) (hc : 1 < |c|)
    (ht : b+b⁻¹ = c+c⁻¹) : b = c := by
  have h : (b-c)*(b-c⁻¹) = 0 := by
    rw [show (b-c)*(b-c⁻¹) = b*b - b*(c+c⁻¹) + c*c⁻¹ by ring, ← ht,
      mul_add, mul_inv_cancel₀ (root_ne_zero hb), mul_inv_cancel₀ (root_ne_zero hc)]
    ring
  rcases mul_eq_zero.mp h with h | h
  · exact sub_eq_zero.mp h
  · exact ((ne_of_gt ((root_small hc).trans hb)) (congrArg abs (sub_eq_zero.mp h))).elim

theorem Valid.multiplier_eq {d' : Data} (h : Valid d) (h' : Valid d')
    (ht : Elliptic.tr d.U = Elliptic.tr d'.U) : d.limit.b = d'.limit.b := by
  have he : d.hyper ↔ d'.hyper := by rw [Data.hyper, Data.hyper, ht]
  by_cases hh : d.hyper
  · have h₁ := h.fits.hyp hh
    have h₂ := h'.fits.hyp (he.mp hh)
    exact multiplier_unique h₁.large h₂.large (h₁.trace.trans (ht.trans h₂.trace.symm))
  · rw [(h.fits.ell hh).1, (h'.fits.ell (mt he.mpr hh)).1]

/-- Moduli of the complex roots of the real characteristic polynomial. -/
def rootNorms (U : Op) : Set ℝ :=
  {r | ∃ z : ℂ, Polynomial.aeval z U.toLinearMap.charpoly = 0 ∧ ‖z‖ = r}

theorem rootNorms_eq {U : Op} (hU : U.det = 1) :
    rootNorms U = {r | ∃ z : ℂ, z^2 - (Elliptic.tr U : ℂ) * z + 1 = 0 ∧ ‖z‖ = r} := by
  have hcard := (finrank_eq_card_chooseBasisIndex ℝ Plane).symm.trans finrank_euclideanSpace_fin
  change LinearMap.det U.toLinearMap = 1 at hU
  unfold rootNorms
  rw [LinearMap.charpoly_def, Matrix.charpoly_of_card_eq_two _ hcard,
    ← LinearMap.trace_eq_matrix_trace, LinearMap.det_toMatrix, hU]
  simp only [map_add, map_sub, map_mul, map_pow, Polynomial.aeval_X, Polynomial.aeval_C,
    map_one]
  rfl

private theorem radius_pair {U : Op} (hU : U.det = 1) {z w : ℂ}
    (h₁ : z+w = (Elliptic.tr U : ℂ)) (h₂ : z*w = 1)
    (h₃ : ‖w‖ ≤ ‖z‖) : IsGreatest (rootNorms U) ‖z‖ := by
  rw [rootNorms_eq hU]
  have hf : ∀ u : ℂ, u^2 - (Elliptic.tr U : ℂ) * u + 1 = (u-z)*(u-w) := by
    intro u
    rw [← h₁, ← h₂]
    ring
  refine ⟨⟨z, by rw [hf, sub_self, zero_mul], rfl⟩, ?_⟩
  rintro _ ⟨u,hu,rfl⟩
  rw [hf, mul_eq_zero, sub_eq_zero, sub_eq_zero] at hu
  rcases hu with rfl | rfl
  · exact le_rfl
  · exact h₃

/-- Removing the expanding sign gives precisely the spectral radius. -/
theorem Valid.radius (h : Valid d) : IsGreatest (rootNorms d.U) |d.limit.b| := by
  by_cases hh : d.hyper
  · have hb := h.fits.hyp hh
    have h₁ : (d.limit.b : ℂ) + (↑(d.limit.b⁻¹) : ℂ) = ↑(Elliptic.tr d.U) := by
      rw [← Complex.ofReal_add, hb.trace]
    have h₂ : (d.limit.b : ℂ) * (↑(d.limit.b⁻¹) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, mul_inv_cancel₀ (root_ne_zero hb.large), Complex.ofReal_one]
    have h₃ : ‖(↑(d.limit.b⁻¹) : ℂ)‖ ≤ ‖(d.limit.b : ℂ)‖ := by
      simpa only [Complex.norm_real, Real.norm_eq_abs] using
        ((root_small hb.large).trans hb.large).le
    simpa only [Complex.norm_real, Real.norm_eq_abs] using radius_pair h.unit h₁ h₂ h₃
  · let θ := Elliptic.angle d.U
    let z : ℂ := ⟨Real.cos θ, Real.sin θ⟩
    let w : ℂ := ⟨Real.cos θ, -Real.sin θ⟩
    have h₁ : z+w = ↑(Elliptic.tr d.U) := by
      apply Complex.ext
      · change Real.cos θ + Real.cos θ = Elliptic.tr d.U
        linarith [(h.elliptic hh).cos_angle]
      · change Real.sin θ + -Real.sin θ = 0
        exact add_neg_cancel _
    have h₂ : z*w = 1 := by
      apply Complex.ext
      · rw [Complex.mul_re, Complex.one_re]
        change Real.cos θ * Real.cos θ - Real.sin θ * -Real.sin θ = 1
        nlinarith [Real.sin_sq_add_cos_sq θ]
      · rw [Complex.mul_im, Complex.one_im]
        change Real.cos θ * -Real.sin θ + Real.sin θ * Real.cos θ = 0
        ring
    have hz : ‖z‖ = 1 := by
      have hn := Complex.normSq_eq_norm_sq z
      rw [Complex.normSq_apply] at hn
      change Real.cos θ * Real.cos θ + Real.sin θ * Real.sin θ = _ at hn
      nlinarith [Real.sin_sq_add_cos_sq θ, norm_nonneg z]
    have hw := congrArg norm h₂
    rw [norm_mul, hz, one_mul, norm_one] at hw
    rw [(h.fits.ell hh).1, abs_one, ← hz]
    exact radius_pair h.unit h₁ h₂ (hw.trans hz.symm).le

theorem Valid.radius_reverse (h : Valid d) :
    IsGreatest (rootNorms (adjugate d.U)) |d.limit.b| := by
  rw [rootNorms_eq ((det_adjugate _).trans h.unit), tr_adj h.unit, ← rootNorms_eq h.unit]
  exact h.radius

def endpointMark (i : Label) : BandSide → ℕ
  | .past => introEdge i
  | .future => removeEdge i + 1

def sideRoot (s : BandSide) (b : ℝ) : ℝ :=
  match s with
  | .past => b
  | .future => b⁻¹

/-- A direction at the inner switch, using the forward period also on a
future band. This definition is independent of the length of the band. -/
def Endpoint (U : Op) (s : BandSide) (e : Plane) : Prop :=
  2 < |Elliptic.tr U| ∧ ∃ b : ℝ, 1 < |b| ∧ b + b⁻¹ = Elliptic.tr U ∧ U e = sideRoot s b • e

theorem endpoint_exists {U : Op} (hU : U.det = 1)
    (ht : 2 < |Elliptic.tr U|) (s : BandSide) :
    ∃ e : Plane, ‖e‖ = 1 ∧ Endpoint U s e := by
  obtain ⟨b,e,f,hb,htr,he,hf,hu,hs,_⟩ := end_frame hU ht
  cases s with
  | past => exact ⟨e,he,ht,b,hb,htr,hu⟩
  | future => exact ⟨f,hf,ht,b,hb,htr,hs⟩

/-- In the direction of travel the endpoint eigenvalue is always expanding. -/
theorem Endpoint.oriented {U : Op} {s : BandSide} {e : Plane} (h : Endpoint U s e)
    (hU : U.det = 1) :
    ∃ b : ℝ, 1 < |b| ∧ b + b⁻¹ = Elliptic.tr U ∧ Model.orientBand s U e = b • e := by
  obtain ⟨_,b,hb,ht,he⟩ := h
  refine ⟨b,hb,ht,?_⟩
  cases s with
  | past => exact he
  | future =>
    have ha := (reverse_eigenvector hU (inv_ne_zero (root_ne_zero hb)) e).mp he
    rwa [inv_inv] at ha

theorem Endpoint.empty {U : Op} {s : BandSide} {e : Plane} (h : Endpoint U s e)
    (hU : U.det = 1) (he : ‖e‖ = 1) :
    zStar 1 e = e ∧ ∀ x, x ∈ line 1 e ↔ Endpoint U s x := by
  obtain ⟨hu,b,hb,ht,heig⟩ := h
  have hn : |sideRoot s b| ≠ 1 := by
    cases s with
    | past => exact hb.ne'
    | future => exact (root_small hb).ne
  refine ⟨(empty_band he).1,fun x => ?_⟩
  rw [empty_eigenline hU hn he heig]
  constructor
  · exact fun hx => ⟨hu,b,hb,ht,hx⟩
  · rintro ⟨_,c,hc,ht',hx⟩
    rw [multiplier_unique hb hc (ht.trans ht'.symm)]
    exact hx

namespace Route

variable {p : Route} {K N : ℕ}

theorem common_multiplier (h : p.Returns K) {i : Label} {r s : ℕ}
    (hr : r/2 ∈ bands K i) (hs : s/2 ∈ bands K i) (he : halfMark r = halfMark s) :
    p.multiplier i r = p.multiplier i s := by
  apply (h i r hr).multiplier_eq (h i s hs)
  simp only [data, he]

theorem divisor_radius (h : p.Returns K) {i : Label} {r : ℕ} (hr : r/2 ∈ bands K i) :
    IsGreatest (rootNorms (p.U i (halfMark r))) |p.multiplier i r| := (h i r hr).radius

theorem inner (h : p.Returns K) {i : Label} {s : BandSide} {e : Plane}
    (hn : Model.size K N i s ≠ 0) (he : Endpoint (p.U i (endpointMark i s)) s e) :
    p.model.Inner i s e := by
  obtain ⟨hu,b,hb,ht,he⟩ := he
  cases s with
  | past =>
    let r := 2 * introEdge i - 1
    have hr : r / 2 ∈ bands K i := by
      apply Model.covered i K N .past
      all_goals
        simp only [Model.first, Model.size, past_card, r] at *
        omega
    have hm : (p.data i r).U = p.U i (endpointMark i .past) := by
      change p.U i (halfMark r) = p.U i (introEdge i)
      rw [show halfMark r = introEdge i by unfold halfMark r; omega]
    have ho : ¬(p.data i r).out := by
      change r % 2 ≠ 0
      rw [Model.size, past_card] at hn
      unfold r
      omega
    have hh := (h i r hr).fits.hyp (by rw [Data.hyper, hm]; exact hu)
    have hroot := multiplier_unique hh.large hb (hh.trace.trans
      ((congrArg Elliptic.tr hm).trans ht.symm))
    refine ⟨hu, ((hh.incoming ho).2.2 e).mpr ?_⟩
    rw [hm, hroot]
    exact he
  | future =>
    let r := Model.first K i .future
    have hr : r / 2 ∈ bands K i := Model.covered i K N .future le_rfl (by unfold r; omega)
    have hm : (p.data i r).U = p.U i (endpointMark i .future) := by
      change p.U i (halfMark r) = p.U i (removeEdge i+1)
      rw [show halfMark r = removeEdge i + 1 by simp only [r, Model.first, halfMark]; omega]
    have ho : (p.data i r).out := by
      change 2 * (removeEdge i + 1) % 2 = 0
      omega
    have hh := (h i r hr).fits.hyp (by rw [Data.hyper, hm]; exact hu)
    have hroot := multiplier_unique hh.large hb (hh.trace.trans
      ((congrArg Elliptic.tr hm).trans ht.symm))
    refine ⟨hu, (kernel_rank hh.image rfl e).mp (((hh.outgoing ho).2 e).mpr ?_)⟩
    rw [hm, hroot]
    exact he

/-- One itinerary for every base parameter. Neither the lower bound nor
the choice of waits depends on the generation cutoff. -/
theorem uniform [Kirchhoff.Cascade.Growth] (h : p.Returns K) (hn : p.Nondecay K) (hs : (p.recorded K).Finite) :
    ∃ (c : ℝ) (n : ℕ → ℕ → ℕ), 0 < c ∧ c ≤ 1 ∧
      (∀ J m, n J m ∈ Finset.Icc (Waiting.base J m) (Waiting.base J m + 2 * (2*K+1))) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ J in atTop,
      ∀ (N : ℕ) (i : Label) (s : BandSide),
        let P := Model.travel (Model.physical p.transfer (n J) i) K N i s
        let D := Model.cost p.multiplier (n J) K N i s
        1 ≤ D ∧ c ≤ ‖D⁻¹ • P‖ ∧ (Model.size K N i s ≠ 0 →
          ∀ e, ‖e‖ = 1 → Endpoint (p.U i (endpointMark i s)) s e →
            ‖defect (D⁻¹ • P) e‖ < ε) := by
  obtain ⟨hF,hA,hb⟩ := realize h hn hs
  obtain ⟨c,n,hc,hc1,hw,ht⟩ := Model.FiniteTypes.uniform p.multiplier hF hA hb
  refine ⟨c,n,hc,hc1,hw,fun ε hε => ?_⟩
  filter_upwards [ht ε hε] with J hJ N i s
  obtain ⟨hD,hg,hd⟩ := hJ N i s
  exact ⟨hD,hg,fun hne e he hline => hd hne e he (inner h hne hline)⟩

end Route

end Kirchhoff.Cascade.HalfStay
