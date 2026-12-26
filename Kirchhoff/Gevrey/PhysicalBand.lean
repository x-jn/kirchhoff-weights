module

public import Kirchhoff.Gevrey.MovingProductData
public import Kirchhoff.Gevrey.MovingSpectrumControl
public import Kirchhoff.Cascade.TrialBandCells

@[expose] public section

/-!
# The moving spectral divisors of a physical table

Each individual matrix is taken from the chronological trial transfer of
one fixed label. Outgoing returns are read backwards from the cut, then
returned to chronological order before inserting the flight. Divisors
are positive in either orientation. They are continuous on all trials,
including ones with repeated real roots.
-/

noncomputable section

namespace Kirchhoff.Gevrey.PhysicalBand

open Cascade Cascade.Trial Cascade.Directions Cascade.BandTransport
open Cascade.BandLimit (Model)
open Cascade.HalfStay (Route)
open scoped Classical

variable {N K : ℕ} {w : ℕ → ℕ} {p : Route}

/-- Outgoing returns run backwards from the flight, incoming returns
forwards. In both cases the index starts at zero. -/
def half (w : ℕ → ℕ) (T : ℕ → Transfer) (r : ℕ) : MovingProduct.Half where
  count := w (halfMark r)
  A := if r % 2 = 0 then reversed (factors T (offset w (r/2))) (w (r/2))
       else factors T (offset w (r/2) + (w (r/2) + 1))
  flight := factors T (offset w (r/2)) (w (r/2))

/-- One list of angles for a complete finite table. Values outside the
set of retained modes do not enter the matching tests. -/
def phase (p : Route) {N : ℕ} (w : ℕ → ℕ) (T : ℕ → Mode N → Transfer) : Causal.Phases :=
  fun i r => if hi : i.1 ≤ N then
    (half w (fun k => T k (Trial.mode i hi)) r).phase (p.data i r) else 0

/-- The chronological half, with positive weights for each return. -/
def arcs (p : Route) (w : ℕ → ℕ) (T : ℕ → Transfer) (i : Label) (r : ℕ) : Arcs :=
  (half w T r).arcs (p.data i r)

def chronological (p : Route) (w : ℕ → ℕ) (T : ℕ → Transfer)
    (K N : ℕ) (i : Label) (d : BandSide) : Arcs :=
  Arcs.collect (arcs p w T i) (Model.first K i d) (Model.size K N i d)

def band (p : Route) (w : ℕ → ℕ) (T : ℕ → Transfer)
    (K N : ℕ) (i : Label) (d : BandSide) : Arcs :=
  match d with
  | .past => chronological p w T K N i d
  | .future => (chronological p w T K N i d).reverse

def divisors (p : Route) (K : ℕ) {N : ℕ} {w : ℕ → ℕ} (T : ℕ → Mode N → Transfer)
    (s : Node N w) (i : Mode N) : ℕ → ℝ :=
  (band p w (fun k => T k i) K N i.val (switchSide s)).g

theorem phase_mode (p : Route) (w : ℕ → ℕ) (T : ℕ → Mode N → Transfer)
    (i : Mode N) (r : ℕ) :
    phase p w T i.val r =
      (half w (fun k => T k i) r).phase (p.data i.val r) := by
  rw [phase, dite_eq_left (mem_allLabels.mp i.property)]
  rfl

@[simp] theorem count_half (w : ℕ → ℕ) (T : ℕ → Transfer) (r : ℕ) :
    (half w T r).count = w (halfMark r) := rfl

theorem A_even (w : ℕ → ℕ) (T : ℕ → Transfer) (m j : ℕ) :
    (half w T (2*m)).A j =
      adjugate (factors T (offset w m) (w m - (j+1))) := by
  simp only [half, show (2*m)%2 = 0 by omega, ↓reduceIte, show 2*m/2=m by omega,
    reversed]

theorem A_odd (w : ℕ → ℕ) (T : ℕ → Transfer) (m j : ℕ) :
    (half w T (2*m+1)).A j = factors T (offset w m + (w m+1)) j := by
  simp only [half, show (2*m+1)%2 ≠ 0 by omega, ↓reduceIte,
    show (2*m+1)/2=m by omega]

theorem flight_even (w : ℕ → ℕ) (T : ℕ → Transfer) (m : ℕ) :
    (half w T (2*m)).flight = factors T (offset w m) (w m) := by
  simp only [half, show 2*m/2=m by omega]

theorem A_det {T : ℕ → Transfer} (hd : ∀ k, (T k).toContinuousLinearMap.det = 1)
    (w : ℕ → ℕ) (r j : ℕ) : ((half w T r).A j).det = 1 := by
  simp only [half]
  split
  · exact reversed_det (factors_det hd _) _ _
  · exact factors_det hd _ _

theorem count_arcs (p : Route) (w : ℕ → ℕ) (T : ℕ → Transfer) (i : Label) (r : ℕ) :
    (arcs p w T i r).count = (BandTransport.half p w i r).count := by
  by_cases h : r%2 = 0 <;>
    simp only [arcs, MovingProduct.Half.arcs, Route.data, BandTransport.half, h,
      ↓reduceIte] <;> rfl

theorem count_collect (p : Route) (w : ℕ → ℕ) (T : ℕ → Transfer) (i : Label) (r n : ℕ) :
    (Arcs.collect (arcs p w T i) r n).count =
      (Arcs.collect (BandTransport.half p w i) r n).count := by
  simp only [BandTransport.count_collect, count_arcs]

theorem count_band (p : Route) (w : ℕ → ℕ) (T : ℕ → Transfer)
    (K N : ℕ) (i : Label) (d : BandSide) :
    (band p w T K N i d).count = (BandTransport.band p w K N i d).count := by
  cases d <;> exact count_collect ..

theorem g_one_arcs (p : Route) (w : ℕ → ℕ) (T : ℕ → Transfer)
    (i : Label) (r j : ℕ) : 1 ≤ (arcs p w T i r).g j := by
  simp only [arcs, MovingProduct.Half.arcs]
  split
  · simp only [Arcs.append, Arcs.splice]
    split
    · exact MovingSpectrum.root_ge _
    · exact le_rfl
  · exact MovingSpectrum.root_ge _

theorem g_one_collect (p : Route) (w : ℕ → ℕ) (T : ℕ → Transfer)
    (i : Label) (r n j : ℕ) : 1 ≤ (Arcs.collect (arcs p w T i) r n).g j := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [Arcs.collect, Arcs.append]
    simp only [Arcs.splice]
    split
    · exact ih
    · exact g_one_arcs ..

theorem divisors_ge (p : Route) (K : ℕ) (T : ℕ → Mode N → Transfer)
    (s : Node N w) (i : Mode N) (j : ℕ) : 1 ≤ divisors p K T s i j := by
  unfold divisors
  cases switchSide s <;> exact g_one_collect ..

section Continuity

variable {X : Type*} [TopologicalSpace X] {U : Set X}
  {A : X → ℕ → Transfer}
  (hc : ∀ k, ContinuousOn (fun x => (A x k).toContinuousLinearMap) U)

include hc

theorem A_continuousOn (w : ℕ → ℕ) (r j : ℕ) :
    ContinuousOn (fun x => (half w (A x) r).A j) U := by
  have hf : ∀ m k, ContinuousOn (fun x => factors (A x) m k) U :=
    fun m k => ofPairOp.continuous.comp_continuousOn (hc (m+k))
  by_cases ho : r % 2 = 0
  · simp only [half, ho, ↓reduceIte, reversed]
    exact continuous_adjugate.comp_continuousOn (hf _ _)
  · simp only [half, ho, ↓reduceIte]
    exact hf _ _

theorem g_continuousOn (w : ℕ → ℕ) (d : HalfStay.Data) (r j : ℕ) :
    ContinuousOn (fun x => (half w (A x) r).g d j) U := by
  apply MovingSpectrum.continuous_abs_root.comp_continuousOn
    (f := fun x => (half w (A x) r).W d j)
  by_cases hj : j < w (halfMark r)
  · simp only [MovingProduct.Half.W, count_half, hj, ↓reduceIte]
    exact ((A_continuousOn hc w r j).mul continuousOn_const).mul continuousOn_const
  · simp only [MovingProduct.Half.W, count_half, hj, ↓reduceIte]
    exact continuousOn_const

theorem arcs_continuousOn (p : Route) (w : ℕ → ℕ) (i : Label) (r j : ℕ) :
    ContinuousOn (fun x => (arcs p w (A x) i r).g j) U := by
  by_cases ho : (p.data i r).out
  · by_cases hj : j < w (halfMark r)
    · simp only [arcs, MovingProduct.Half.arcs, ho, ↓reduceIte, Arcs.append,
        Arcs.splice, Arcs.reverse, MovingProduct.Half.returns, count_half, hj]
      exact g_continuousOn hc w (p.data i r) r _
    · simp only [arcs, MovingProduct.Half.arcs, ho, ↓reduceIte, Arcs.append,
        Arcs.splice, Arcs.reverse, MovingProduct.Half.returns, count_half, hj]
      exact continuousOn_const
  · simp only [arcs, MovingProduct.Half.arcs, ho, ↓reduceIte]
    exact g_continuousOn hc w (p.data i r) r _

theorem collect_continuousOn (p : Route) (w : ℕ → ℕ) (i : Label) (r n j : ℕ) :
    ContinuousOn (fun x => (Arcs.collect (arcs p w (A x) i) r n).g j) U := by
  induction n with
  | zero => exact continuousOn_const
  | succ n ih =>
    by_cases h : j < (Arcs.collect (BandTransport.half p w i) r n).count
    · simp only [Arcs.collect, Arcs.append, Arcs.splice, count_collect, h, ↓reduceIte]
      exact ih
    · simp only [Arcs.collect, Arcs.append, Arcs.splice, count_collect, h, ↓reduceIte]
      exact arcs_continuousOn hc p w i (r+n) _

omit hc in
theorem divisors_continuousOn {T : X → ℕ → Mode N → Transfer}
    (ht : ∀ k i, ContinuousOn (fun x => (T x k i).toContinuousLinearMap) U)
    (p : Route) (K : ℕ) (s : Node N w) (i : Mode N) (j : ℕ) :
    ContinuousOn (fun x => divisors p K (T x) s i j) U := by
  have hu := collect_continuousOn (A := fun x k => T x k i) (fun k => ht k i) p w i.val
  unfold divisors
  cases switchSide s with
  | past => exact hu _ _ _
  | future =>
    simp only [band, chronological, Arcs.reverse, count_collect]
    exact hu _ _ _

end Continuity

end Kirchhoff.Gevrey.PhysicalBand
