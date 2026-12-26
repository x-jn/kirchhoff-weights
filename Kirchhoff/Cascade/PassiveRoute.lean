module

public import Kirchhoff.Cascade.PassiveTransfer
public import Kirchhoff.Cascade.Exclusions
public import Kirchhoff.Cascade.HalfStay

@[expose] public section

/-!
# Building the passive route from marked physical trajectories

A connecting orbit supplies its coefficient and its two sequences of cuts
in generation time. Each side approaches one marked interval. Adjacent
edges match in the physical duration of that interval and its coefficient
on the unit parametrization. These equalities suffice even when the time
scale changes at a join.

The construction indexes the two endpoint exclusions separately. It uses
the same chosen factors for every passive transfer, every signed template
and every generation cutoff.
-/

noncomputable section

namespace Kirchhoff.Cascade.PassiveRoute

open Set Filter Function PassiveTransfer Factors HalfStay
open scoped Topology Classical

/-- The source period is `P` on `[0,S]`, the target period is `Q` on
`[0,T]`, and `c` is the coefficient along a complete connection. Both
return sequences are indexed from their cuts towards their own mark. -/
structure Piece where
  P : ℝ → ℝ
  S : ℝ
  Q : ℝ → ℝ
  T : ℝ
  c : ℝ → ℝ
  L : ℕ → ℝ
  R : ℕ → ℝ

namespace Piece

def mark (e : Piece) (out : Bool) := if out then e.P else e.Q

def period (e : Piece) (out : Bool) := if out then e.S else e.T

def cuts (e : Piece) (out : Bool) := if out then e.L else e.R

def data (e : Piece) (out : Bool) (ρ : ℝ) : HalfStay.Data :=
  ⟨out, euclidean (e.mark out) ρ 0 (e.period out), euclideanSteps e.c ρ (e.cuts out),
    euclidean e.c ρ (e.L 0) (e.R 0)⟩

structure Regular (e : Piece) : Prop where
  left : Continuous e.P
  right : Continuous e.Q
  source : 0 < e.S
  target : 0 < e.T
  source_pos : ∀ t ∈ Icc 0 e.S, 0 < e.P t
  target_pos : ∀ t ∈ Icc 0 e.T, 0 < e.Q t
  connection : Continuous e.c
  positive : ∀ t, 0 < e.c t
  bounded : ∃ M, ∀ t, |e.c t| ≤ M
  past : Approaches e.c e.L e.P e.S 0
  future : Approaches e.c e.R e.Q 0 e.T

variable {e : Piece} {ρ : ℝ}

theorem Regular.mark_continuous (h : e.Regular) (out : Bool) :
    Continuous (e.mark out) := by
  cases out
  · exact h.right
  · exact h.left

theorem Regular.period_pos (h : e.Regular) (out : Bool) :
    0 < e.period out := by
  cases out
  · exact h.target
  · exact h.source

theorem Regular.mark_pos (h : e.Regular) (out : Bool) :
    ∀ t ∈ Icc 0 (e.period out), 0 < e.mark out t := by
  cases out
  · exact h.target_pos
  · exact h.source_pos

/-- The direction indexed from the source cut uses the inverse period.
In chronological order the corresponding transfer is inverted again. -/
theorem Regular.valid (h : e.Regular) (out : Bool)
    (hne : ρ ∉ forbidden (e.mark out) (e.period out) e.c) :
    Valid (e.data out ρ) := by
  have hc := h.mark_continuous out
  refine ⟨euclidean_det hc _ _ _, ?_, fun _ => euclidean_det h.connection _ _ _,
    euclidean_det h.connection _ _ _, ?_⟩
  · intro q
    change Elliptic.tr (euclidean (e.mark out) ρ 0 (e.period out)) ≠ _
    rw [euclidean_trace hc (h.period_pos out).le]
    exact fun he => hne (.inl ⟨q, he⟩)
  · cases out
    · simpa only [data, Data.target, mark, period, cuts, Bool.false_eq_true,
        ite_false] using h.future.geometric_steps h.connection h.right h.bounded ρ
    · simpa only [data, Data.target, mark, period, cuts, ite_true,
        euclidean_adjugate h.left] using
        h.past.geometric_steps h.connection h.left h.bounded ρ

theorem Regular.nondecay (h : e.Regular) (hρ : 0 < ρ)
    (hne : ρ ∉ BoundStates.exceptional e.c) :
    ∀ x, Decays (e.data true ρ).A x →
      Decays (e.data false ρ).A ((e.data true ρ).flight x) → x = 0 :=
  no_common_decay_euclidean h.connection h.bounded hρ hne
    (h.past.atBot h.source) (h.future.atTop h.target) h.past.gaps h.future.gaps

theorem Regular.outgoing (h : e.Regular) (ρ : ℝ) (n : ℕ) :
    (e.data true ρ).physical n = euclidean e.c ρ (e.L n) (e.R 0) := by
  simp only [data, Data.physical, cuts, ite_true, backwards_euclidean h.connection,
    Nat.zero_add, euclidean_cocycle h.connection]

theorem Regular.incoming (h : e.Regular) (ρ : ℝ) (n : ℕ) :
    (e.data false ρ).physical n = euclidean e.c ρ (e.R 0) (e.R n) := by
  simp only [data, Data.physical, cuts, Bool.false_eq_true, ite_false,
    segment_euclidean h.connection, Nat.zero_add]

/-- Multiplication across the two halves follows the unique physical
trajectory all the way from the left to the right middle. -/
theorem Regular.edge (h : e.Regular) (ρ : ℝ) (j k : ℕ) :
    (e.data false ρ).physical k * (e.data true ρ).physical j =
      euclidean e.c ρ (e.L j) (e.R k) := by
  rw [h.incoming, h.outgoing, euclidean_cocycle h.connection]

end Piece

variable {p K : ℕ} [NeZero p] {a f g lo hi : ℝ} {b : Values p}
    {E : ℕ → Piece}

/-- At a join the end period of one edge and the start period of its
successor have the same physical duration and the same coefficient as
a function of fractional elapsed time. -/
structure Joined (a : ℝ) (E : ℕ → Piece) : Prop where
  duration : ∀ m, (E m).T * (a ^ (m / 4))⁻¹ =
    (E (m+1)).S * (a ^ ((m+1) / 4))⁻¹
  coefficient : ∀ m, ∀ u ∈ Icc (0 : ℝ) 1,
    (E m).Q ((E m).T * u) = (E (m+1)).P ((E (m+1)).S * u)

theorem Joined.same_period (h : Joined a E) (hr : ∀ m, (E m).Regular)
    (f g : ℝ) (b : Values p) (i : Label) (m : ℕ) :
    euclidean (E m).Q (localFreq a f g b m i) 0 (E m).T =
      euclidean (E (m+1)).P (localFreq a f g b (m+1) i) 0 (E (m+1)).S := by
  refine euclidean_same_period (hr m).right (hr (m+1)).left ?_ (h.coefficient m)
  rw [localFreq, localFreq, ← mul_assoc, ← mul_assoc, h.duration]

/-- Each common mark is represented in the coordinates of its outgoing
edge. The preceding incoming half uses this very same physical matrix. -/
def route (a f g : ℝ) (b : Values p) (E : ℕ → Piece) : Route where
  U i m := euclidean (E m).P (localFreq a f g b m i) 0 (E m).S
  A i r := euclideanSteps (E (r/2)).c (localFreq a f g b (r/2) i)
    ((E (r/2)).cuts (decide (r%2=0)))
  flight i m := euclidean (E m).c (localFreq a f g b m i) ((E m).L 0) ((E m).R 0)

theorem Joined.data (h : Joined a E) (hr : ∀ m, (E m).Regular)
    (f g : ℝ) (b : Values p) (i : Label) (r : ℕ) :
    (route a f g b E).data i r =
      (E (r/2)).data (decide (r%2=0)) (localFreq a f g b (r/2) i) := by
  by_cases he : r%2=0
  · have hh : halfMark r = r/2 := by unfold halfMark; omega
    simp [Route.data, route, Piece.data, Piece.mark, Piece.period, he, hh]
  · have hh : halfMark r = r/2+1 := by unfold halfMark; omega
    simp [Route.data, route, Piece.data, Piece.mark, Piece.period, he, hh,
      h.same_period hr f g b i (r/2)]

theorem Joined.edge_transfer (h : Joined a E) (hr : ∀ m, (E m).Regular)
    (f g : ℝ) (b : Values p) (i : Label) (m j k : ℕ) :
    (route a f g b E).transfer i (2*m+1) k * (route a f g b E).transfer i (2*m) j =
      euclidean (E m).c (localFreq a f g b m i) ((E m).L j) ((E m).R k) := by
  unfold Route.transfer
  rw [h.data hr, h.data hr]
  simp only [show (2*m+1)/2 = m by omega, show (2*m)/2 = m by omega,
    show (2*m+1)%2 = 1 by omega, show (2*m)%2 = 0 by omega, decide_true,
    show decide ((1:ℕ)=0) = false by decide]
  exact (hr m).edge _ _ _

/-- The three inputs to the finite waiting model. -/
structure Prepared (r : Route) (K : ℕ) : Prop where
  returns : r.Returns K
  nondecay : r.Nondecay K
  finite : (r.recorded K).Finite

theorem Prepared.realize {r : Route} (h : Prepared r K) :
    r.model.FiniteTypes K ∧
      r.model.Approximates K (BandLimit.Model.signed r.multiplier r.transfer) ∧
      (∀ i j, j/2 ∈ bands K i → 1 ≤ |r.multiplier i j|) :=
  Route.realize h.returns h.nondecay h.finite

/-- One signed template, evaluated only on the frequencies of the active
union of an edge. The extra Boolean index tests both marked periods. -/
abbrev Family (σ : Type*) := σ → EdgeData → Piece

variable {σ : Type*} {F : Family σ}

def sequence (F : Family σ) (a f g : ℝ) (b : Values p) (tag : ℕ → σ) (m : ℕ) : Piece :=
  F (tag m) (edgeData a f g b m)

def Avoids (F : Family σ) (a f g : ℝ) (b : Values p) (K : ℕ) : Prop :=
  Excludes (σ := σ × Bool) a f g K b
    (fun s x => (F s.1 x).mark s.2) (fun s x => (F s.1 x).period s.2)
    (fun s x => (F s.1 x).c)

theorem Avoids.returns (h : Avoids F a f g b K) (tag : ℕ → σ)
    (hr : ∀ m, (sequence F a f g b tag m).Regular)
    (hj : Joined a (sequence F a f g b tag)) :
    (route a f g b (sequence F a f g b tag)).Returns K := by
  intro i r hm
  rw [hj.data hr]
  exact (hr _).valid _ (h (tag (r/2), decide (r%2=0)) i (r/2) hm)

theorem Avoids.nondecay (h : Avoids F a f g b K) (ha : 0 < a)
    (hf : 0 < f) (hfg : f < g) (hlo : 0 < lo) (hb : b ∈ box lo hi)
    (tag : ℕ → σ) (hr : ∀ m, (sequence F a f g b tag m).Regular) :
    (route a f g b (sequence F a f g b tag)).Nondecay K := by
  intro i m hm _ _
  have hρ : 0 < localFreq a f g b m i :=
    mul_pos (inv_pos.mpr (pow_pos ha _)) (Ω_pos ha hf hfg hlo hb _)
  have hne : localFreq a f g b m i ∉
      BoundStates.exceptional (sequence F a f g b tag m).c :=
    fun he => h (tag m, true) i m hm (.inr he)
  have hv := (hr m).nondecay hρ hne
  simpa only [route, Piece.data, show (2*m)/2 = m by omega,
    show (2*m+1)/2 = m by omega, show (2*m)%2 = 0 by omega,
    show (2*m+1)%2 = 1 by omega, decide_true, show decide ((1:ℕ)=0) = false by decide] using hv

theorem finite_recorded [Finite σ] (ha : 0 < a) (tag : ℕ → σ)
    (hr : ∀ m, (sequence F a f g b tag m).Regular)
    (hj : Joined a (sequence F a f g b tag)) :
    ((route a f g b (sequence F a f g b tag)).recorded K).Finite := by
  apply Route.finite_recorded ha b (σ := σ × Bool)
    (fun s x ρ => (F s.1 x).data s.2 ρ)
  intro i r _
  exact ⟨(tag (r/2), decide (r%2=0)), (hj.data hr f g b i r).symm⟩

theorem Avoids.prepare [Finite σ] (h : Avoids F a f g b K) (ha : 0 < a)
    (hf : 0 < f) (hfg : f < g) (hlo : 0 < lo) (hb : b ∈ box lo hi)
    (tag : ℕ → σ) (hr : ∀ m, (sequence F a f g b tag m).Regular)
    (hj : Joined a (sequence F a f g b tag)) :
    Prepared (route a f g b (sequence F a f g b tag)) K :=
  ⟨h.returns tag hr hj, h.nondecay ha hf hfg hlo hb tag hr, finite_recorded ha tag hr hj⟩

/-- A continuation family needs joint continuity only on the
actual factor box. The chronological choices of signs need not vary
continuously in these parameters, since all signs are tested. -/
structure Continuation (F : Family σ) (p : ℕ) [NeZero p] (a f g lo hi : ℝ) : Prop where
  regular : ∀ s m, ∀ b : Values p, b ∈ box lo hi → (F s (edgeData a f g b m)).Regular
  mark : ∀ s m out, Continuous (uncurry (fun b : box (p := p) lo hi =>
    (F s (edgeData a f g b.val m)).mark out))
  period : ∀ s m out, Continuous (fun b : box (p := p) lo hi =>
    (F s (edgeData a f g b.val m)).period out)
  connection : ∀ s m, Continuous (uncurry (fun b : box (p := p) lo hi =>
    (F s (edgeData a f g b.val m)).c))

/-- First choose all periodic factors. The result includes the physical
route hypotheses simultaneously for every compatible signed itinerary,
independently of the later waiting choices and truncation. -/
theorem Continuation.choose [Finite σ] (h : Continuation F p a f g lo hi)
    (hp : 2 * K + 6 < p) (ha : 1 < a) (hf : 0 < f) (hfg : f < g)
    (hlo : 0 < lo) (hhi : lo < hi) :
    ∃ b : Values p, b ∈ box lo hi ∧ Avoids F a f g b K ∧
      Injective (Ω a f g b) ∧
      (∀ i : Label, f * lo * a ^ i.1 ≤ Ω a f g b i ∧ Ω a f g b i ≤ g * hi * a ^ i.1) ∧
      (∃ η : ℝ, 0 < η ∧ ∀ i j : Label, i ≠ j →
        η * max (Ω a f g b i) (Ω a f g b j) ≤ |Ω a f g b i - Ω a f g b j|) ∧
      ∀ tag : ℕ → σ, Joined a (sequence F a f g b tag) →
        Prepared (route a f g b (sequence F a f g b tag)) K := by
  obtain ⟨b, hb, hne, hinj, hbd, hgap⟩ := choose_band_factors (σ := σ × Bool)
    hp ha hf hfg hlo hhi (fun s x => (F s.1 x).mark s.2)
    (fun s x => (F s.1 x).period s.2) (fun s x => (F s.1 x).c)
    (fun s m => h.mark s.1 m s.2) (fun s m => h.period s.1 m s.2)
    (fun s m => h.connection s.1 m)
    (fun s m b hb => (h.regular s.1 m b hb).period_pos s.2)
    (fun s m b hb => (h.regular s.1 m b hb).mark_pos s.2)
    (fun s m b hb => (h.regular s.1 m b hb).positive)
    (fun s m b hb => (h.regular s.1 m b hb).bounded)
  have hv : Avoids F a f g b K := hne
  exact ⟨b, hb, hv, hinj, hbd, hgap, fun tag hj => hv.prepare (zero_lt_one.trans ha)
    hf hfg hlo hb tag (fun m => h.regular (tag m) m b hb) hj⟩

/-- The Euclidean propagator and the matrix of Hill columns used for
spectator exclusion agree as operators, including their coordinates. -/
theorem euclidean_eq_periodOp {c : ℝ → ℝ} {T : ℝ}
    (hc : Continuous c) (hT : 0 ≤ T) (ρ : ℝ) :
    euclidean c ρ 0 T = periodOp c T ρ := by
  have vec_eq (x : Directions.Plane) : Hill.vec (Directions.asPair x) = x.ofLp := by
    funext i
    fin_cases i <;> rfl
  apply ContinuousLinearMap.ext
  intro z
  have he : Directions.asPair (euclidean c ρ 0 T z) =
      Hill.column c ρ (Directions.asPair z) T := by
    rw [euclidean_apply]
    simpa only [PassiveTransfer.transfer, zero_add, sub_zero] using
      fundamental_pos hc ρ (Directions.asPair z) hT
  have hh := Hill.transfer_apply hc.continuousOn hT ρ (Directions.asPair z)
  rw [← he, vec_eq, vec_eq, ← asOp_apply] at hh
  exact congrArg (WithLp.toLp 2) hh.symm

theorem markedPeriods (tag : ℕ → σ)
    (hr : ∀ m, (sequence F a f g b tag m).Regular)
    (hj : Joined a (sequence F a f g b tag)) :
    MarkedPeriods (σ := σ × Bool) a f g K b
      (fun s x => (F s.1 x).mark s.2) (fun s x => (F s.1 x).period s.2)
      (route a f g b (sequence F a f g b tag)).U := by
  intro i r _
  let out := decide (r%2=0)
  have hc := (hr (r/2)).mark_continuous out
  have ht := (hr (r/2)).period_pos out
  refine ⟨(tag (r/2), out), hc.continuousOn, ht, ?_⟩
  exact (congrArg HalfStay.Data.U (hj.data hr f g b i r)).trans
    (euclidean_eq_periodOp hc ht.le _)

end Kirchhoff.Cascade.PassiveRoute
