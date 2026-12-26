module

public import Kirchhoff.Gevrey.PhysicalBandProduct
public import Kirchhoff.Gevrey.ClippingErase
public import Kirchhoff.Gevrey.FixedArcsClipping

@[expose] public section

/-!
# Identifying the true band at every switch

The statement is independent of the nonlinear solver. The only input on
the true transfers is the signed half-stay approximation. A separate
threshold makes the perpendicular defect small prior to angle selection.
-/

noncomputable section

namespace Kirchhoff.Gevrey.PhysicalBand

open Cascade Cascade.Trial Cascade.Directions Cascade.BandTransport
open Cascade.BandLimit (Model)
open Cascade.HalfStay (Route)
open Trial.ArcTable (ClippedProblem)
open scoped Classical

variable {N K : ℕ} {w : ℕ → ℕ} {p : Route} {T : ℕ → Mode N → Transfer}
  {v : Node N w → Mode N → Plane} {τ δ : ℝ}

/-- The data needed by the causal selection theorem, at one test point. -/
def observation (p : Route) (K : ℕ) (T : ℕ → Mode N → Transfer)
    (v : Node N w → Mode N → Plane) (s : Node N w) (i : Mode N) : Causal.Band :=
  ⟨inward (fun k => T k i) (outerStamp K s i) (stamp s),
    divisors p K T s i, spanLength (outerStamp K s i) (stamp s), v s i⟩

theorem Approx.fits (h : Approx p K w T τ) (hK : 0 < K) (hp : p.Returns K)
    (hv : SwitchDirections p v) {s : Node N w} {i : Mode N}
    (hs : Endpoint s) (ha : i.val ∈ activeAt (edge s)) (he : i.val ∉ supportAt (chart s)) :
    Causal.Band.Fits p.model K ⟨w,N,phase p w T⟩ i.val (switchSide s) τ
      (observation p K T v s i) := by
  refine ⟨hv.1 s i, divisors_ge p K T s i, ?_, ?_⟩
  · intro hz
    change spanLength (outerStamp K s i) (stamp s) = 0
    rw [← count_span p (fun k => T k i) hK hs ha he, count_band,
      BandTransport.count_eq_sum, show Model.size K N i.val (switchSide s) = 0 from hz]
    simp
  · intro hn
    have hd := hv.2 s hs i ha he
    rw [switch_mark hs ha he] at hd
    obtain ⟨σ,hσ,ht⟩ := signed_band p w (fun k => T k i) K N i.val (switchSide s)
    refine ⟨HalfStay.Route.inner hp hn hd, σ, signed p w (fun k => T k i) i.val,
      hσ, ?_, fun j hl hu => h.error i (switchSide s) hl hu⟩
    change σ • (Clipping.bandBlock (fun k => T k i) (divisors p K T s i)
      (outerStamp K s i) (stamp s)) = _
    rw [block_eq p T hK hs ha he]
    exact ht

theorem Approx.mono (h : Approx p K w T τ) (hle : τ ≤ δ) : Approx p K w T δ :=
  fun i r hr hi => (h i r hr hi).trans hle

theorem Approx.fitsModel {P : ClippedProblem N w} {e : Label ↪ ℕ}
    {r a β E : ℝ} {x : Table N w Gluing.Pair}
    (h : Approx p K w (P.transfer e r a β E x) τ)
    (hK : 0 < K) (hp : p.Returns K) (hv : SwitchDirections p P.direction)
    (hg : P.divisors x = divisors (w := w) p K (P.transfer e r a β E x))
    (hφ : P.phase x = phase p w (P.transfer e r a β E x)) :
    P.FitsModel p.model K e r a β E τ x := by
  intro s hs i ha he
  refine ⟨switchSide s, ?_⟩
  rw [ClippedProblem.band, hg, hφ]
  exact h.fits hK hp hv hs ha he

/-- The tolerance is independent of the frequency scale, waits, truncation
and actual table. It controls even bands with a zero limiting contraction. -/
theorem defect_tolerance (hK : 0 < K) (hp : p.Returns K) (hf : p.model.FiniteTypes K)
    (hδ : 0 < δ) :
    ∃ η : ℝ, 0 < η ∧ ∀ {N : ℕ} {w : ℕ → ℕ} {T : ℕ → Mode N → Transfer}
      {v : Node N w → Mode N → Plane}, SwitchDirections p v → Approx p K w T η →
        Clipping.DefectBounds K T (divisors p K T) v δ := by
  obtain ⟨η,hη,htravel⟩ := Causal.travel_accuracy hf hδ
  refine ⟨η,hη,?_⟩
  intro N w T v hv h s hs i ha he hn
  have ht := h.fits hK hp hv hs ha he
  have hsize : Model.size K N i.val (switchSide s) ≠ 0 := fun hz => hn (ht.empty hz)
  obtain ⟨hi,σ,A,hσ,hA,ha'⟩ := ht.model hsize
  have herr := htravel (phase p w T) N i.val (switchSide s) A ha'
  change σ • (Clipping.bandBlock (fun k => T k i) (divisors p K T s i)
    (outerStamp K s i) (stamp s)) = Model.travel A K N i.val (switchSide s) at hA
  rw [← hA] at herr
  have hz := (norm_defect _ (hv.1 s i)).trans herr
  rw [defect_sub, Causal.travel_defect _ (hv.1 s i) hi hsize, sub_zero,
    defect_smul, norm_smul, Real.norm_eq_abs, hσ, one_mul] at hz
  exact hz

end Kirchhoff.Gevrey.PhysicalBand
