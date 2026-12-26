module

public import Kirchhoff.Gevrey.ActiveInverseLines
public import Kirchhoff.Gevrey.ClippingClamp
public import Kirchhoff.Gevrey.MovingSpectrumOld
public import Kirchhoff.Gevrey.AlignedPhysical
public import Kirchhoff.Gevrey.PhysicalBandProduct

@[expose] public section

/-!
# Comparing actual clamped rows on completed older bands

The observation stamp and the outer stamp in the two original tables
are both exact on old bands. The global cap has already been shown to
be inactive there. The possibly active clipping inside the band itself
is retained in the Lipschitz estimate.
-/

noncomputable section

namespace Kirchhoff.Gevrey.ActiveInverse

open Cascade Cascade.Trial Cascade.Trial.Active Cascade.MarkedFrames
open Cascade.Gluing (Pair)
open Cascade.BandLimit (Model)
open Aligned
open scoped Classical

variable {B : Box} {K J m W L N N' : ℕ} {w v v' : ℕ → ℕ} {p : Pattern B K}
    {χ b M D E F C δ : ℝ}
    {T : ℕ → Mode N → Transfer} {U : ℕ → Mode N' → Transfer}

def projected (p : Pattern B K) (χ b : ℝ) (T : ℕ → Mode N → Transfer) : Boundary N v :=
  fun s i => Clipping.clampedBoundary χ b K T (PhysicalBand.divisors p.route K T) s i
    (selected p.route s i)

/-- Switch row on a completed old band, expressed on the common prefix. -/
theorem pull_projected (P : Plan m W L N w v)
    (hχ : 0 < χ) (hv : Clipping.WithinClamp (w := v) χ b K T
      (PhysicalBand.divisors p.route K T) (selected p.route))
    {s : Node L w} {i : Mode L} (hs : Endpoint s) (ho : Old m K i.val)
    (ha : i.val ∈ activeAt (edge s)) (he : i.val ∉ supportAt (chart s)) :
    pullLines P (projected p χ b T) s i =
    Clipping.row b (fun j => T j (P.embedMode i))
      (PhysicalBand.divisors p.route K T (P.embed s) (P.embedMode i))
      (outerStamp K s i) (stamp s) (selected p.route s i) := by
  have hd := hv (P.embed s) (P.endpoint_external hs ha he)
    (P.embedMode i) ha (by rw [P.chart_embed]; exact he)
  rw [pullLines,projected,Clipping.clampedBoundary,Clipping.clampedRow_eq hχ hd,
    P.old_outerStamp s i ho,P.past_stamp (old_active_edge ho ha),selected_embed]

theorem span_bound (B : Box) (hK : 0 < K) (hJ : 1 ≤ J)
    (hw : Scale.Waits B.a B.shift K J v) {s : Node N v} {i : Mode N}
    (hs : Endpoint s) (ha : i.val ∈ activeAt (edge s)) (he : i.val ∉ supportAt (chart s)) :
    (spanLength (outerStamp K s i) (stamp s) : ℝ) ≤ Scale.bandCost B.a K * B.H J i.val.1 := by
  rw [bandStamp_span hK hs ha he]
  exact hw.band B.ha B.hshift B.hratio hJ i.val N (switchSide s)

def rowCost (B : Box) (K : ℕ) (b M C E : ℝ) :=
  Clipping.headingConst b M * (Scale.bandCost B.a K * Clipping.matrixError M (2*E) (C*(2*E)))

theorem rowCost_nonneg (B : Box) (K : ℕ) (hb : 0 < b) (hM : 0 ≤ M)
    (hC : 0 ≤ C) (hE : 0 ≤ E) : 0 ≤ rowCost B K b M C E := by
  have hu := Scale.bandCost_pos B.ha K
  unfold rowCost Clipping.headingConst Clipping.matrixError
  positivity


theorem aligned_near (P : Plan m W L N w v) {r : HalfStay.Route}
    (h : Aligned.Close r K v T δ) {i : Mode L} (ho : Old m K i.val) :
    MovingSpectrum.BandNear r K v (fun j => T j (P.embedMode i)) i.val δ := by
  intro k hk j hj
  have hm : m < 4*N := by
    have hu := P.upto
    rw [P.size] at hu
    exact (test_lt m).trans_le (Nat.mul_le_mul_left _ hu)
  exact h.half (P.embedMode i) ((Nat.lt_succ_self _).trans ((old_band_edge ho hk).trans hm)) hk hj

theorem rowCost_bound (B : Box) (K : ℕ) (hb : 0 < b) (hM : 0 ≤ M)
    (hC : 0 ≤ C) (hE : 0 ≤ E) (hD : 0 ≤ D) (l : ℕ) {q : ℕ}
    (hq : (q : ℝ) ≤ Scale.bandCost B.a K * B.H J l) :
    Clipping.headingConst b M *
      ((q : ℝ) * Clipping.matrixError M (2*(E*D)) (C*(2*(E*D)))) ≤
        rowCost B K b M C E * B.H J l * D := by
  have h₁ : 0 ≤ Clipping.headingConst b M := by unfold Clipping.headingConst; positivity
  have h₂ : 0 ≤ Clipping.matrixError M (2*(E*D)) (C*(2*(E*D))) := by
    unfold Clipping.matrixError
    positivity
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hq h₂) h₁).trans_eq ?_
  unfold rowCost Clipping.matrixError
  ring

theorem oldLines_of_close (P : Plan m W L N w v) (Q : Plan m W L N' w v')
    (hJ : 1 ≤ J) (hw : Scale.Waits B.a B.shift K J v)
    (hχ : 0 < χ) (hb : 0 < b) (hM : 0 ≤ M) (hC : 0 ≤ C) (hE : 0 ≤ E) (hD : 0 ≤ D)
    (hct : Clipping.WithinClamp (w := v) χ b K T
      (PhysicalBand.divisors p.route K T) (selected p.route))
    (hcu : Clipping.WithinClamp (w := v') χ b K U
      (PhysicalBand.divisors p.route K U) (selected p.route))
    (hclose : ∀ s, Endpoint s → ∀ i : Mode L, Old m K i.val →
      i.val ∈ activeAt (edge s) → i.val ∉ supportAt (chart s) →
      Clipping.Close (inward (fun j => T j (P.embedMode i)) (outerStamp K s i) (stamp s))
        (inward (fun j => U j (Q.embedMode i)) (outerStamp K s i) (stamp s))
        (PhysicalBand.divisors p.route K T (P.embed s) (P.embedMode i))
        (PhysicalBand.divisors p.route K U (Q.embed s) (Q.embedMode i))
        (spanLength (outerStamp K s i) (stamp s)) M (2*(E*D)) (C*(2*(E*D)))) :
    OldLines P Q B K J (projected p χ b T) (projected p χ b U) (rowCost B K b M C E) D := by
  intro s he i ho ha hx
  have hlength := span_bound B p.pos hJ hw (s := P.embed s) (i := P.embedMode i)
    (P.endpoint_external he ha hx) ha (by rw [P.chart_embed]; exact hx)
  rw [P.old_outerStamp s i ho,P.past_stamp (old_active_edge ho ha),P.val_embedMode] at hlength
  rw [pull_projected P hχ hct he ho ha hx,pull_projected Q hχ hcu he ho ha hx]
  exact ((hclose s he i ho ha hx).row_diff hb (selected_unit p.route s i)).trans
    (rowCost_bound B K hb hM hC hE hD i.val.1 hlength)

theorem oldLines_of_matched (P : Plan m W L N w v) (Q : Plan m W L N' w v')
    (hJ : 1 ≤ J) (hw : Scale.Waits B.a B.shift K J v)
    (hχ : 0 < χ) (hb : 0 < b) (hM : 1 ≤ M) (hC : 0 ≤ C) (hE : 0 ≤ E) (hD : 0 ≤ D)
    (hs : ∀ x ∈ p.route.recorded K, MovingSpectrum.Samples x δ C)
    (hT : Aligned.Close p.route K v T δ) (hU : Aligned.Close p.route K v' U δ)
    (hbt : PhysicalBand.Bounded p.route K v T M) (hbu : PhysicalBand.Bounded p.route K v' U M)
    (hct : Clipping.WithinClamp (w := v) χ b K T
      (PhysicalBand.divisors p.route K T) (selected p.route))
    (hcu : Clipping.WithinClamp (w := v') χ b K U
      (PhysicalBand.divisors p.route K U) (selected p.route))
    (hm : Aligned.Matched K P Q T U (E*D)) :
    OldLines P Q B K J (projected p χ b T) (projected p χ b U)
      (rowCost B K b (M^Model.width K) C E) D := by
  refine oldLines_of_close P Q hJ hw hχ hb (pow_nonneg (zero_le_one.trans hM) _) hC hE hD hct hcu ?_
  intro s he i ho ha hx
  have h₁ := aligned_near P hT (i := i) ho
  have h₂ := aligned_near Q hU (i := i) ho
  exact MovingSpectrum.endpoint_close (a := T) (b := U) (i := i)
    P Q he ha hx h₁ h₂ hC hs p.pos ho
    (hbt.band hM (P.embedMode i) (switchSide s))
    (hbu.band hM (Q.embedMode i) (switchSide s)) (mul_nonneg hE hD)
    (fun y z hyz hy => hm y z hyz i.val hy
      (mem_allLabels.mp (P.embedMode i).property) (mem_allLabels.mp (Q.embedMode i).property))


#print axioms oldLines_of_matched

end Kirchhoff.Gevrey.ActiveInverse
