module

public import Kirchhoff.Cascade.HalfStay

@[expose] public section

set_option linter.concreteInstances false

/-!
# Reference and trial paths through passive bands

A half-stay consists of the individual returns and, on the outgoing side,
a central flight. Positive scalar weights on the returns remove the
expanding powers. Concatenation preserves bounds for all consecutive
subproducts, including those with both endpoints inside half-stays.
Reversing the entire family treats a future band from its outer end.
-/

noncomputable section

namespace Kirchhoff.Cascade.BandTransport

open scoped RealInnerProductSpace InnerProduct Topology Classical
open Filter Finset Directions HalfStay BandLimit
open Products (segment segment_zero segment_succ segment_succ_left segment_add)

/-- The first count entries are used for transfer. -/
structure Arcs where
  count : ℕ
  T : ℕ → Op
  g : ℕ → ℝ

namespace Arcs

variable {a b : Arcs} {C D : ℝ} {r k n : ℕ}

def transfer (a : Arcs) := segment a.T 0 a.count

def weight (a : Arcs) := divisor a.g 0 a.count

def Valid (a : Arcs) : Prop :=
  (∀ j, (a.T j).det = 1) ∧ (∀ j, 1 ≤ a.g j)

def Bounded (a : Arcs) (C : ℝ) : Prop :=
  ∀ r k, r + k ≤ a.count → ‖segment (scaled a.T a.g) r k‖ ≤ C

def empty : Arcs := ⟨0, fun _ => 1, fun _ => 1⟩

def single (P : Op) : Arcs := ⟨1, fun _ => P, fun _ => 1⟩

def splice {α : Type*} (n : ℕ) (f g : ℕ → α) (j : ℕ) : α :=
  if j < n then f j else g (j - n)

def append (a b : Arcs) : Arcs :=
  ⟨a.count + b.count, splice a.count a.T b.T, splice a.count a.g b.g⟩

def reverse (a : Arcs) : Arcs :=
  ⟨a.count, reversed a.T a.count, fun j => a.g (a.count - (j+1))⟩

section Monoid

variable {R : Type*} [Monoid R]

theorem segment_splice_left (f g : ℕ → R) (h : r+k ≤ n) :
    segment (splice n f g) r k = segment f r k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [segment_succ, ih (by omega), segment_succ, splice, ite_eq_left (by omega)]

theorem segment_splice_right (f g : ℕ → R) (h : n ≤ r) (k : ℕ) :
    segment (splice n f g) r k = segment g (r-n) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [segment_succ, ih, segment_succ, splice, ite_eq_right (by omega),
      show r+k-n = r-n+k by omega]

theorem segment_splice (f g : ℕ → R) (n k : ℕ) :
    segment (splice n f g) 0 (n+k) = segment g 0 k * segment f 0 n := by
  rw [segment_add, Nat.zero_add, segment_splice_right f g le_rfl,
    segment_splice_left f g (by omega), Nat.sub_self]

end Monoid


theorem divisor_segment (g : ℕ → ℝ) (r k : ℕ) : divisor g r k = segment g r k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [divisor_succ, ih, segment_succ, mul_comm]

@[simp] theorem transfer_empty : empty.transfer = 1 := rfl

@[simp] theorem transfer_single (P : Op) : (single P).transfer = P := by
  simp [transfer, single, segment_succ]

@[simp] theorem transfer_append (a b : Arcs) :
    (a.append b).transfer = b.transfer * a.transfer :=
  segment_splice a.T b.T a.count b.count

@[simp] theorem transfer_reverse (a : Arcs) :
    a.reverse.transfer = adjugate a.transfer := by
  simp only [transfer, reverse, segment_reversed a.T (show 0+a.count ≤ a.count by omega),
    Nat.zero_add, Nat.sub_self, backwards]

@[simp] theorem weight_empty : empty.weight = 1 := by simp [empty, weight]

@[simp] theorem weight_single (P : Op) : (single P).weight = 1 := by
  simp [weight, single, divisor]

@[simp] theorem weight_append (a b : Arcs) :
    (a.append b).weight = a.weight * b.weight := by
  simp only [weight, append, divisor_segment, segment_splice, mul_comm]

@[simp] theorem weight_reverse (a : Arcs) : a.reverse.weight = a.weight := by
  simp only [weight, reverse, divisor, Nat.zero_add]
  simpa only [Nat.sub_sub, add_comm] using prod_range_reflect a.g a.count

theorem valid_empty : empty.Valid := by
  refine ⟨fun _ => ?_, fun _ => le_rfl⟩
  change LinearMap.det (1 : Op).toLinearMap = 1
  rw [ContinuousLinearMap.toLinearMap_one, map_one]

theorem valid_single {P : Op} (h : P.det = 1) : (single P).Valid :=
  ⟨fun _ => h, fun _ => le_rfl⟩

theorem Valid.reverse (ha : a.Valid) : a.reverse.Valid :=
  ⟨reversed_det ha.1 _, fun _ => ha.2 _⟩

theorem Valid.append (ha : a.Valid) (hb : b.Valid) : (a.append b).Valid := by
  simp only [Valid, Arcs.append, splice]
  constructor
  · intro j
    split
    · exact ha.1 _
    · exact hb.1 _
  · intro j
    split
    · exact ha.2 _
    · exact hb.2 _

theorem scaled_append (a b : Arcs) :
    scaled (a.append b).T (a.append b).g =
      splice a.count (scaled a.T a.g) (scaled b.T b.g) := by
  funext j
  simp only [append, scaled, splice]
  split <;> rfl

theorem scaled_reverse (a : Arcs) :
    scaled a.reverse.T a.reverse.g = reversed (scaled a.T a.g) a.count := by
  funext j
  simp only [reverse, reversed, scaled, adjugate_smul]


theorem Bounded.mono (h : a.Bounded C) (hd : C ≤ D) : a.Bounded D :=
  fun r k hr => (h r k hr).trans hd

theorem bounded_empty : empty.Bounded 1 := by
  intro r k h
  change r+k ≤ 0 at h
  rw [show k = 0 by omega, segment_zero, norm_one]

theorem bounded_single {P : Op} (hc : 1 ≤ C) (h : ‖P‖ ≤ C) : (single P).Bounded C := by
  intro r k hr
  change r+k ≤ 1 at hr
  rcases show k = 0 ∨ k = 1 by omega with hk | hk
  · rw [hk, segment_zero, norm_one]
    exact hc
  · simp [hk, segment_succ, scaled, single, h]

theorem Bounded.reverse (ha : a.Bounded C) : a.reverse.Bounded C := by
  intro r k hr
  change r+k ≤ a.count at hr
  rw [scaled_reverse, segment_reversed _ hr, backwards, norm_adjugate]
  exact ha _ _ (by omega)

theorem Bounded.append (ha : a.Bounded C) (hb : b.Bounded D) (hc : 1 ≤ C) (hd : 1 ≤ D) :
    (a.append b).Bounded (D*C) := by
  intro r k hr
  change r+k ≤ a.count+b.count at hr
  rw [scaled_append]
  by_cases hl : r+k ≤ a.count
  · rw [segment_splice_left _ _ hl]
    exact (ha _ _ hl).trans (le_mul_of_one_le_left (by linarith) hd)
  by_cases hu : a.count ≤ r
  · rw [segment_splice_right _ _ hu]
    exact (hb _ _ (by omega)).trans (le_mul_of_one_le_right (by linarith) hc)
  have hk : k = (a.count-r)+(r+k-a.count) := by omega
  have hy : r+(a.count-r) = a.count := by omega
  rw [hk, segment_add, hy, segment_splice_right _ _ le_rfl,
    segment_splice_left _ _ hy.le, Nat.sub_self]
  exact (norm_mul_le _ _).trans (mul_le_mul (hb _ _ (by omega)) (ha _ _ hy.le)
    (norm_nonneg _) (by linarith))

/-- Flatten the half-stays into one family of elementary transfers. -/
def collect (q : ℕ → Arcs) (r : ℕ) : ℕ → Arcs
  | 0 => empty
  | k+1 => (collect q r k).append (q (r+k))

theorem transfer_collect (q : ℕ → Arcs) (r k : ℕ) :
    (collect q r k).transfer = segment (fun j => (q j).transfer) r k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [collect, transfer_append, ih, segment_succ]

theorem weight_collect (q : ℕ → Arcs) (r k : ℕ) :
    (collect q r k).weight = divisor (fun j => (q j).weight) r k := by
  induction k with
  | zero => simp [collect]
  | succ k ih => rw [collect, weight_append, ih, divisor_succ]

theorem valid_collect {q : ℕ → Arcs}
    (h : ∀ j, r ≤ j → j < r+k → (q j).Valid) : (collect q r k).Valid := by
  induction k with
  | zero => exact valid_empty
  | succ k ih =>
    exact (ih fun j hj hu => h j hj (by omega)).append (h (r+k) (by omega) (by omega))

theorem bounded_collect {q : ℕ → Arcs} (hc : 1 ≤ C)
    (h : ∀ j, r ≤ j → j < r+k → (q j).Bounded C) : (collect q r k).Bounded (C^k) := by
  induction k with
  | zero =>
    rw [pow_zero]
    exact bounded_empty
  | succ k ih =>
    rw [pow_succ']
    exact (ih fun j hj hu => h j hj (by omega)).append (h (r+k) (by omega) (by omega))
      (one_le_pow₀ hc) hc

end Arcs


variable {p : Route} {K N : ℕ}

/-- Outgoing returns are initially indexed from the central cut outwards. -/
def returns (p : Route) (n : ℕ → ℕ) (i : Label) (r : ℕ) : Arcs :=
  ⟨n (halfMark r), p.A i r, fun _ => |p.multiplier i r|⟩

/-- Chronological elementary transfers of one half-stay. -/
def half (p : Route) (n : ℕ → ℕ) (i : Label) (r : ℕ) : Arcs :=
  if r % 2 = 0 then
    (returns p n i r).reverse.append (.single (p.flight i (r/2)))
  else returns p n i r

theorem transfer_half (p : Route) (n : ℕ → ℕ) (i : Label) (r : ℕ) :
    (half p n i r).transfer = Model.physical p.transfer n i r := by
  by_cases ho : r % 2 = 0 <;>
    simp only [half, ho, ↓reduceIte, Arcs.transfer_append, Arcs.transfer_reverse,
      Arcs.transfer_single, Model.physical, Route.transfer, Data.physical, Route.data] <;> rfl

theorem weight_half (p : Route) (n : ℕ → ℕ) (i : Label) (r : ℕ) :
    (half p n i r).weight = |Model.powers p.multiplier n i r| := by
  by_cases ho : r % 2 = 0 <;>
    simp only [half, ho, ↓reduceIte, Arcs.weight_append, Arcs.weight_reverse,
      Arcs.weight_single, mul_one, Model.powers, abs_pow] <;>
    simp [Arcs.weight, returns, divisor]

theorem count_half (p : Route) (n : ℕ → ℕ) (i : Label) (r : ℕ) :
    (half p n i r).count = n (halfMark r) + if r % 2 = 0 then 1 else 0 := by
  by_cases ho : r % 2 = 0 <;> simp only [half, ho, ↓reduceIte] <;> rfl


theorem valid_half (h : p.Returns K) (n : ℕ → ℕ) (i : Label) (r : ℕ)
    (hr : r/2 ∈ bands K i) : (half p n i r).Valid := by
  have hv : (returns p n i r).Valid :=
    ⟨(h i r hr).det, fun _ => Route.multiplier_ge h i r hr⟩
  unfold half
  split
  · exact hv.reverse.append (Arcs.valid_single (Route.flight_det h i _ hr))
  · exact hv

/-- All subsegments, with no restriction on the number of returns in a half. -/
theorem bounded_half (h : p.Returns K) (hs : (p.recorded K).Finite) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (n : ℕ → ℕ) (i : Label) (r : ℕ), r/2 ∈ bands K i →
      (half p n i r).Bounded C := by
  obtain ⟨B,hB,hb⟩ := Route.return_bound h hs
  obtain ⟨D,hD,hd⟩ := Route.flight_bound hs
  refine ⟨D*B,one_le_mul_of_one_le_of_one_le hD hB,fun n i r hr => ?_⟩
  have hu : (returns p n i r).Bounded B := by
    intro j k _
    have hp : 0 < |p.multiplier i r| := zero_lt_one.trans_le (Route.multiplier_ge h i r hr)
    simp only [returns, segment_scaled, divisor, prod_const, card_range,
      norm_normalize (pow_pos hp k), div_le_iff₀ (pow_pos hp k)]
    exact hb i r hr j k
  unfold half
  split
  · exact hu.reverse.append (Arcs.bounded_single hD (hd i _ hr)) hB hD
  · exact hu.mono (le_mul_of_one_le_left (zero_le_one.trans hB) hD)


/-- Forward chronology before orienting the band towards the switch. -/
def chronological (p : Route) (n : ℕ → ℕ) (K N : ℕ) (i : Label) (d : BandSide) : Arcs :=
  Arcs.collect (half p n i) (Model.first K i d) (Model.size K N i d)

/-- Path from the outer endpoint to the inner switch. -/
def band (p : Route) (n : ℕ → ℕ) (K N : ℕ) (i : Label) (d : BandSide) : Arcs :=
  match d with
  | .past => chronological p n K N i d
  | .future => (chronological p n K N i d).reverse

theorem transfer_band (p : Route) (n : ℕ → ℕ) (K N : ℕ) (i : Label) (d : BandSide) :
    (band p n K N i d).transfer = Model.travel (Model.physical p.transfer n i) K N i d := by
  cases d <;> simp only [band, Arcs.transfer_reverse, chronological, Arcs.transfer_collect,
    transfer_half, Model.travel, Model.orientBand]

theorem weight_band (p : Route) (n : ℕ → ℕ) (K N : ℕ) (i : Label) (d : BandSide) :
    (band p n K N i d).weight = Model.cost p.multiplier n K N i d := by
  cases d <;> simp only [band, Arcs.weight_reverse, chronological, Arcs.weight_collect,
    weight_half, Model.cost, divisor, Finset.abs_prod]

theorem valid_band (h : p.Returns K) (n : ℕ → ℕ) (N : ℕ) (i : Label) (d : BandSide) :
    (band p n K N i d).Valid := by
  have hv : (chronological p n K N i d).Valid :=
    Arcs.valid_collect fun j hj hu => valid_half h n i j (Model.covered i K N d hj hu)
  cases d with
  | past => exact hv
  | future => exact hv.reverse

theorem bounded_band (h : p.Returns K) (hs : (p.recorded K).Finite) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (n : ℕ → ℕ) (N : ℕ) (i : Label) (d : BandSide),
      (band p n K N i d).Bounded C := by
  obtain ⟨B,hB,hb⟩ := bounded_half h hs
  refine ⟨B ^ Model.width K, one_le_pow₀ hB, fun n N i d => ?_⟩
  have hv : (chronological p n K N i d).Bounded (B ^ Model.size K N i d) :=
    Arcs.bounded_collect hB fun j hj hu => hb n i j (Model.covered i K N d hj hu)
  have hw := hv.mono (pow_le_pow_right₀ hB (Model.size_le K N i d))
  cases d with
  | past => exact hw
  | future => exact hw.reverse


theorem count_chronological (p : Route) (n : ℕ → ℕ) (K N : ℕ) (i : Label) (d : BandSide) :
    (band p n K N i d).count = (chronological p n K N i d).count := by cases d <;> rfl

theorem count_collect (q : ℕ → Arcs) (r k : ℕ) :
    (Arcs.collect q r k).count = ∑ j ∈ range k, (q (r+j)).count := by
  induction k with
  | zero => simp [Arcs.collect, Arcs.empty]
  | succ k ih =>
    rw [sum_range_succ, Arcs.collect, Arcs.append]
    exact congrArg (· + _) ih

theorem count_eq_sum (p : Route) (n : ℕ → ℕ) (K N : ℕ) (i : Label) (d : BandSide) :
    (band p n K N i d).count =
      ∑ j ∈ range (Model.size K N i d), (half p n i (Model.first K i d + j)).count := by
  rw [count_chronological, chronological, count_collect]

theorem size_ne_zero {n : ℕ → ℕ} {i : Label} {d : BandSide}
    (h : (band p n K N i d).count ≠ 0) : Model.size K N i d ≠ 0 := by
  intro he
  exact h (by rw [count_eq_sum, he, range_zero, sum_empty])

theorem count_edges (p : Route) (n : ℕ → ℕ) (i : Label) (r k : ℕ) :
    (Arcs.collect (half p n i) (2*r) (2*k)).count =
      ∑ j ∈ range k, (n (r+j) + 1 + n (r+j+1)) := by
  induction k with
  | zero => simp [Arcs.collect, Arcs.empty]
  | succ k ih =>
    rw [sum_range_succ, show 2*(k+1) = 2*k+1+1 by omega, Arcs.collect, Arcs.collect]
    simp only [Arcs.append, ih, count_half, halfMark, show (2*r+2*k)%2 = 0 by omega,
      show (2*r+(2*k+1))%2 ≠ 0 by omega, ↓reduceIte,
      show (2*r+2*k+1)/2 = r+k by omega,
      show (2*r+(2*k+1)+1)/2 = r+k+1 by omega]
    omega

/-- Each edge contributes two half-stays and exactly one central flight. -/
theorem count_band (p : Route) (n : ℕ → ℕ) (K N : ℕ) (i : Label) (d : BandSide) :
    (band p n K N i d).count =
      ∑ m ∈ (match d with | .past => pastBand K i | .future => futureBand K N i),
        (n m + 1 + n (m+1)) := by
  cases d <;>
    simp only [count_chronological, chronological, Model.first, Model.size, count_edges,
      pastBand, futureBand, Nat.card_Ico, sum_Ico_eq_sum_range]


theorem segment_band (p : Route) (n : ℕ → ℕ) (K N : ℕ) (i : Label) (d : BandSide) :
    let a := band p n K N i d
    segment (scaled a.T a.g) 0 a.count =
      (Model.cost p.multiplier n K N i d)⁻¹ •
        Model.travel (Model.physical p.transfer n i) K N i d := by
  dsimp only
  rw [segment_scaled, ← weight_band, ← transfer_band]
  rfl

/-- A single chronological choice controls every subsegment and every
full band in both directions, including all possible terminal cuts. -/
theorem uniform [Kirchhoff.Cascade.Growth] (h : p.Returns K) (hn : p.Nondecay K) (hs : (p.recorded K).Finite) :
    ∃ (C c : ℝ) (n : ℕ → ℕ → ℕ), 1 ≤ C ∧ 0 < c ∧ c ≤ 1 ∧
      (∀ J m, n J m ∈ Icc (Waiting.base J m) (Waiting.base J m + 2 * (2*K+1))) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ J in atTop,
      ∀ (N : ℕ) (i : Label) (d : BandSide),
        let a := band p (n J) K N i d
        let P := segment (scaled a.T a.g) 0 a.count
        a.Valid ∧ a.Bounded C ∧ c ≤ ‖P‖ ∧ (a.count ≠ 0 → ∀ e, ‖e‖ = 1 →
          Endpoint (p.U i (endpointMark i d)) d e → ‖defect P e‖ < ε) := by
  obtain ⟨C,hC,hb⟩ := bounded_band h hs
  obtain ⟨c,n,hc,hc₁,hw,hg⟩ := Route.uniform h hn hs
  refine ⟨C,c,n,hC,hc,hc₁,hw, fun ε hε => ?_⟩
  filter_upwards [hg ε hε] with J hJ N i d
  obtain ⟨_,hl,hd⟩ := hJ N i d
  dsimp only
  rw [segment_band]
  exact ⟨valid_band h _ _ _ _, hb _ _ _ _, hl, fun hx => hd (size_ne_zero hx)⟩

end Kirchhoff.Cascade.BandTransport
