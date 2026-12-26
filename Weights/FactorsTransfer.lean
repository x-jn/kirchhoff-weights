module

public import Kirchhoff.Cascade.ModalTransfer
public import Kirchhoff.Dynamics.MarkPersistence
public import Kirchhoff.Dynamics.ParameterBounds

@[expose] public section

/-!
# Uniform variation of the passive tests in a marked chart

Both physical parameters, all active frequencies, the initial section
point and the spectator frequency may vary simultaneously. The same
estimate applies to a return and to a flight between different sections.
-/

noncomputable section
namespace Kirchhoff.Weights.Coupled

open Cascade Modal Modal.Mark ParameterBounds Metric Set
open scoped ContDiff

variable {ι : Type} [Fintype ι] [DecidableEq ι] {r k : ι}

def branchTransfer (b : Branch r k) (z : Params r × ℝ) : Directions.Op :=
  Directions.ofPairOp (passiveTransfer z.1.1.1.1 z.1.1.2 (start z.1) z.2 (b.time z.1))

theorem branchTransfer_eq (b : Branch r k) (z : Params r × ℝ) :
    branchTransfer b z = PassiveTransfer.euclidean
      (Factors.profile z.1.1.1.1 z.1.1.2 (start z.1)) z.2 0 (b.time z.1) :=
  PassiveTransfer.passiveTransfer_profile ..

set_option maxHeartbeats 700000 in
theorem smooth_branch {b : Branch r k} {z : Params r × ℝ} (hz : z.1 ∈ b.source) :
    ContDiffAt ℝ ∞ (branchTransfer b) z := by
  let L : Directions.PairOp →L[ℝ] Directions.Op :=
    ⟨Directions.ofPairOp.toLinearMap,Directions.ofPairOp.toLinearMap.continuous_of_finiteDimensional⟩
  let J := fun u : Params r × ℝ => ((((u.1.1.1.1,u.1.1.2),start u.1),u.2),b.time u.1)
  have hj : ContDiffAt ℝ ∞ J z :=
    (((contDiffAt_fst.fst.fst.fst.prodMk contDiffAt_fst.fst.snd).prodMk
      ((contDiffAt_start (b.valid hz)).comp z contDiffAt_fst)).prodMk contDiffAt_snd).prodMk
        ((b.contDiffAt_time hz).comp z contDiffAt_fst)
  let U := fun y : Params r × ℝ =>
    passiveTransfer y.1.1.1.1 y.1.1.2 (start y.1) y.2 (b.time y.1)
  have hu : ContDiffAt ℝ ∞ U z := (contDiff_passiveTransfer_joint (ι := ι)).contDiffAt.comp
    (f := J) z hj
  change ContDiffAt ℝ ∞ (L ∘ U) z
  exact L.contDiff.contDiffAt.comp z hu

/-- The change fields of the two bounds have the same norm, constant
and neighborhood of validity. -/
theorem branch_bounds (b : Branch r k) {S : Set (Params r × ℝ)}
    (hs : IsCompact S) (hS : ∀ z ∈ S, z.1 ∈ b.source) :
    ∃ R C : ℝ, 0 < R ∧ 0 < C ∧ (∀ z ∈ cthickening R S, z.1 ∈ b.source) ∧
      Bound S R C (fun z => b.time z.1) ∧ Bound S R C (branchTransfer b) := by
  obtain ⟨d,hd,hd'⟩ := hs.exists_cthickening_subset_open
    (b.isOpen_source.preimage continuous_fst) (fun z hz => hS z hz)
  let G := fun z : Params r × ℝ => (b.time z.1, branchTransfer b z)
  have hG (z : Params r × ℝ) (hz : z ∈ S) : ContDiffAt ℝ ∞ G z :=
    ((b.contDiffAt_time (hS z hz)).comp z contDiffAt_fst).prodMk (smooth_branch (z := z) (hS z hz))
  obtain ⟨R,C,hR,hC,h⟩ := compact_bound hs hG
  have hb := h.mono (min_le_left R d) le_rfl
  exact ⟨_,C,lt_min hR hd,hC,fun _ hz => hd' (cthickening_mono (min_le_right R d) S hz),
    hb.fst,hb.snd⟩

variable {b : Branch r r}

/-- In a family of periodic marks the initial section point varies with
the physical parameters and the frequencies of the support. -/
def markedTransfer (F : b.Family) (z : Settings ι × ℝ) : Directions.Op :=
  branchTransfer b ((z.1,F.point z.1),z.2)

theorem marked_bounds (F : b.Family) {S : Set (Settings ι × ℝ)}
    (hs : IsCompact S) (hS : ∀ z ∈ S, z.1 ∈ F.base) :
    ∃ R C : ℝ, 0 < R ∧ 0 < C ∧ (∀ z ∈ cthickening R S, z.1 ∈ F.base) ∧
      Bound S R C (fun z => b.time (z.1,F.point z.1)) ∧ Bound S R C (markedTransfer F) := by
  obtain ⟨d,hd,hd'⟩ := hs.exists_cthickening_subset_open
    (F.open_base.preimage continuous_fst) (fun z hz => hS z hz)
  let G := fun z : Settings ι × ℝ => (b.time (z.1,F.point z.1),markedTransfer F z)
  have hG (z : Settings ι × ℝ) (hz : z ∈ S) : ContDiffAt ℝ ∞ G z := by
    have hj : ContDiffAt ℝ ∞ (fun u : Settings ι × ℝ => ((u.1,F.point u.1),u.2)) z :=
      (contDiffAt_fst.prodMk ((F.contDiffAt_point (hS z hz)).comp z contDiffAt_fst)).prodMk
        contDiffAt_snd
    exact ((F.contDiffAt_period (hS z hz)).comp z contDiffAt_fst).prodMk
      ((smooth_branch (z := ((z.1,F.point z.1),z.2)) (F.source (hS z hz))).comp z hj)
  obtain ⟨R,C,hR,hC,h⟩ := compact_bound hs hG
  have hb := h.mono (min_le_left R d) le_rfl
  exact ⟨_,C,lt_min hR hd,hC,fun _ hz => hd' (cthickening_mono (min_le_right R d) S hz),
    hb.fst,hb.snd⟩

end Kirchhoff.Weights.Coupled
