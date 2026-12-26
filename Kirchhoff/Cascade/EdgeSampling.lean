module

public import Kirchhoff.Cascade.CutSampling
public import Kirchhoff.Cascade.EdgeLabels
public import Kirchhoff.Cascade.ReferenceTable
public import Kirchhoff.Cascade.TrialBandReference

@[expose] public section

/-!
# Passive transfers of the sampled finite reference

The reference table is obtained by sampling the active cut orbit at the
signed indices of each edge. The two branches use different marked
sections. Their retained pairs are ordered by the same frame as the
two-sided orbit. The resulting clock and scalar coefficient are those
used to form every individual passive matrix.
-/

noncomputable section

namespace Kirchhoff.Cascade.EdgeSampling

open Modal Modal.Mark Factors EdgeTypes BoundedContinuousFunction
open Trial (Node Step edge)
open BandTransport (clockAt)

variable {p : ℕ} {σ : Type*}

/-- Reference cuts in the physical ambient dimension of each edge. -/
abbrev Cuts (p : ℕ) (σ : Type*) := ∀ k : K p σ, Cut (r k) (t k)

/-- Two-sided profiles, read in the source frame on each edge. -/
abbrev Points (p : ℕ) (σ : Type*) := ∀ k : K p σ, ℤ →ᵇ Coords (r k)


variable [NeZero p] {β E a f g : ℝ} {b : Values p} {tag : ℕ → σ}
    {c : Cuts p σ} {x : Points p σ} {N B : ℕ} {w : ℕ → ℕ}
    {D : Trial.Data N w Gluing.Pair} {A : ℕ → PassiveRoute.Piece}

/-- Physical input of one normalized edge type. -/
def base (β E a f g : ℝ) (b : Values p) (k : K p σ) : Cut.Base (Axis k) :=
  Cut.params β E (EdgeTypes.freq a f g b k)

def table (tag : ℕ → σ) (x : Points p σ) : Trial.Table N w Gluing.Pair :=
  Trial.Reference.sample (kind := kind p tag) I (kind_card p tag) (fun k j => x k j)

/-- The reference crossing time in generation units. -/
def duration (β E a f g : ℝ) (b : Values p) (tag : ℕ → σ)
    (c : Cuts p σ) (x : Points p σ) (s : Node N w) :=
  let k := kind p tag s.1
  (c k).time (Cut.tag (Wiring.time s).val)
    (base β E a f g b k, x k (Wiring.time s).val)

theorem table_apply (tag : ℕ → σ) (x : Points p σ) (s : Node N w)
    (j : S (kind p tag s.1)) :
    table tag x s (Trial.profileSlot s (I (kind p tag s.1)) (kind_card p tag s.1) j) =
      x (kind p tag s.1) (Wiring.time s).val j :=
  Trial.Reference.sample_apply I (kind_card p tag) (fun k l => x k l) s j


theorem extract_table (tag : ℕ → σ) (x : Points p σ) (s : Node N w) :
    ActiveSlots.extract (Trial.profileSlot s (I (kind p tag s.1)) (kind_card p tag s.1))
      (table tag x s) = x (kind p tag s.1) (Wiring.time s).val :=
  Trial.Reference.extract_sample I (kind_card p tag) (fun k l => x k l) s

theorem reference_duration {s : Node N w} {τ : ℝ} (hd : D.ref = table tag x)
    (ht : let k := kind p tag s.1
          τ = (c k).time (Cut.tag (Wiring.time s).val) (base β E a f g b k,
            ActiveSlots.extract (Trial.profileSlot s (I k) (kind_card p tag s.1)) (D.ref s))) :
    τ = duration β E a f g b tag c x s := by
  dsimp only at ht
  rw [hd, extract_table] at ht
  exact ht

/-- Data of the passive connection read from an active orbit. The two
marked coefficients of the same piece can be used independently. -/
structure Samples (β E a f g : ℝ) (b : Values p) (tag : ℕ → σ)
    (c : Cuts p σ) (x : Points p σ) (A : ℕ → PassiveRoute.Piece) : Prop where
  profile : ∀ m, let k := atIndex p tag m
    (A m).c = Factors.profile β (EdgeTypes.freq a f g b k) (start (base β E a f g b k,x k 0))
  left : ∀ m, let k := atIndex p tag m
    (A m).L = (c k).leftTimes (base β E a f g b k) (x k)
  right : ∀ m, let k := atIndex p tag m
    (A m).R = (c k).rightTimes (base β E a f g b k) (x k)


theorem Samples.continuous (h : Samples β E a f g b tag c x A) (m : ℕ) :
    Continuous (A m).c := by
  rw [h.profile m]
  exact profile_continuous _ _ _

theorem Samples.clock (h : Samples β E a f g b tag c x A)
    (s t : Node N w) (st : Step s t) :
    clockAt A t = clockAt A s + duration β E a f g b tag c x s :=
  Cut.clockAt_step st (h.left _) (h.right _)


theorem idealRates_eq (ha : 0 < a) (f g : ℝ) (b : Values p) (tag : ℕ → σ)
    (s : Node N w) (d : Bool) (hc : Trial.chart s = edge s + d.toNat)
    (j : Axis (kind p tag s.1)) :
    let k := kind p tag s.1
    Far.idealRates (Ω a f g b) a s
      (Trial.profileEquiv s (pair k d 0) (inside k d) (profile_card p tag s d) j) =
        EdgeTypes.freq a f g b k j := by
  dsimp only
  rw [profile_frequency ha f g b tag s d hc, localFreq, inv_mul_eq_div]
  rfl

/-- The physical coefficient and the restored reference agree for every
relative time. Only retained coordinates at the current cut are used. -/
theorem Samples.coefficient (h : Samples β E a f g b tag c x A) (ha : 0 < a)
    (ho : ∀ k, (c k).Orbit (base β E a f g b k) (x k))
    (hf : ∀ k, (c k).frame = CutFrame.frame (phase k))
    (hd : D.ref = table tag x) (s : Node N w) (u : ℝ) :
    (A (edge s)).c (clockAt A s + u) =
      Modal.coeff β (TrialArc.ideal β E D.ref s (Far.idealRates (Ω a f g b) a s) u) := by
  let k := kind p tag s.1
  have hs (j : S k) : D.ref s (Trial.profileSlot s (I k) (kind_card p tag s.1) j) =
      x k (Wiring.time s).val j := by rw [hd]; exact table_apply tag x s j
  change (A (edge s)).c _ = Modal.coeff (base β E a f g b k).1.1
    (TrialArc.ideal (base β E a f g b k).1.1 (base β E a f g b k).1.2 D.ref s
      (Far.idealRates (Ω a f g b) a s) u)
  rcases le_or_gt (Wiring.time s).val 0 with hn | hn
  · have hchart : Trial.chart s = edge s + false.toNat := by
      rw [Wiring.chart_time, ite_eq_left hn]
      rfl
    exact (ho k).reference_left hn (I k) (kind_card p tag s.1) (h.profile _) (h.left _)
      (h.right _) (idealRates_eq ha f g b tag s false hchart) hs u
  · have hchart : Trial.chart s = edge s + true.toNat := by
      rw [Wiring.chart_time, ite_eq_right hn.not_ge]
      rfl
    exact (ho k).reference_right hn (I k) (kind_card p tag s.1) (inside k true)
      (profile_card p tag s true) (CutFrame.axis (phase k)) (CutFrame.axis_inside _)
      (fun v j => by rw [hf]; rfl) (h.profile _) (h.left _) (h.right _)
      (idealRates_eq ha f g b tag s true hchart) hs u

/-- Exact identification at the nominal return times for every cell
of every passive band in the finite table. -/
theorem Samples.cellMatch (h : Samples β E a f g b tag c x A) (ha : 0 < a)
    (ho : ∀ k, (c k).Orbit (base β E a f g b k) (x k))
    (hf : ∀ k, (c k).frame = CutFrame.frame (phase k))
    (hd : D.ref = table tag x) {τ : Node N w → ℝ}
    (ht : ∀ s t, Step s t → τ s = duration β E a f g b tag c x s) :
    Far.CellMatch β E a B (PassiveRoute.route a f g b A) (Ω a f g b) D τ := by
  apply Far.cellMatch h.continuous
  · intro s t st
    rw [ht s t st]
    exact h.clock s t st
  · exact fun s _ _ z _ => h.coefficient ha ho hf hd s z


/-- Application to any itinerary whose section branches agree on the
reference chart. The sampled times and trial times may be different. -/
theorem Samples.cellMatch_of_time (h : Samples β E a f g b tag c x A) (ha : 0 < a)
    (ho : ∀ k, (c k).Orbit (base β E a f g b k) (x k))
    (hf : ∀ k, (c k).frame = CutFrame.frame (phase k))
    (hd : D.ref = table tag x) {τ : Node N w → ℝ}
    (ht : ∀ s t, Step s t → let k := kind p tag s.1
          τ s = (c k).time (Cut.tag (Wiring.time s).val) (base β E a f g b k,
            ActiveSlots.extract (Trial.profileSlot s (I k) (kind_card p tag s.1)) (D.ref s))) :
    Far.CellMatch β E a B (PassiveRoute.route a f g b A) (Ω a f g b) D τ :=
  h.cellMatch ha ho hf hd fun s t st => reference_duration hd (ht s t st)

end Kirchhoff.Cascade.EdgeSampling
