module

public import Weights.FactorsCut

@[expose] public section

/-!
# Joint perturbations in a family of native cuts

A real spectator frequency is included in the same parameter ball as
the stiffness, energy and support frequencies. All three one-step
operators have determinant one. The affine perturbation estimates use
one ball for every index, including the two limiting returns.
-/

noncomputable section
namespace Kirchhoff.Weights.Coupled

open Cascade Modal Modal.Mark ParameterBounds Metric Set BoundedContinuousFunction

variable {ι : Type} [Fintype ι] [DecidableEq ι] {r k : ι}
    {b : Cut r k} {p : Cut.Base ι} {ρ d A C R D : ℝ}

def OnBall {X Y : Type} [NormedAddCommGroup X] [NormedAddCommGroup Y]
    (f : X → Y) (p : X) (d A : ℝ) : Prop :=
  ∀ q ∈ closedBall p d, ∀ t ∈ closedBall p d, ‖f q - f t‖ ≤ A * ‖q-t‖

def nativeArg (v : Cut.Base ι → Coords r) (w : Cut.Base ι × ℝ) : Params r × ℝ :=
  ((w.1,v w.1),w.2)

def nativeMatrix (b : Cut r k) (j : Fin 3) (v : Cut.Base ι → Coords r)
    (w : Cut.Base ι × ℝ) : Directions.Op :=
  cutTransfer b j (nativeArg v w)

theorem cutTransfer_det (b : Cut r k) (j : Fin 3) (z : Params r × ℝ) :
    (cutTransfer b j z).det = 1 := by
  have hb {i i' : ι} (a : Branch i i') (w : Params i × ℝ) : (branchTransfer a w).det = 1 := by
    rw [branchTransfer_eq]
    exact PassiveTransfer.euclidean_det (Factors.profile_continuous _ _ _) _ _ _
  fin_cases j
  · exact hb b.left z
  · exact hb b.fly z
  · exact hb b.right (b.target z.1,z.2)

omit [DecidableEq ι] in
theorem base_mem {z : Cut.Base ι × ℝ} (hz : z ∈ closedBall (p,ρ) R) (hR : R ≤ d) :
    z.1 ∈ closedBall p d := by
  rw [mem_closedBall,Prod.dist_eq] at hz
  exact mem_closedBall.mpr ((le_max_left _ _).trans (hz.trans hR))

private theorem nativeArg_change {v : Cut.Base ι → Coords r}
    (hA : 1 ≤ A) (hv : OnBall v p d A) (hR : R ≤ d) :
    OnBall (nativeArg v) (p,ρ) R A := by
  intro z hz w hw
  have hf : ‖z.1-w.1‖ ≤ ‖z-w‖ := norm_fst_le (z-w)
  have hs : ‖z.2-w.2‖ ≤ ‖z-w‖ := norm_snd_le (z-w)
  have hi := hv _ (base_mem hz hR) _ (base_mem hw hR)
  have he := le_mul_of_one_le_left (norm_nonneg (z-w)) hA
  rw [Prod.norm_def,Prod.norm_def]
  exact max_le (max_le (hf.trans he) (hi.trans (mul_le_mul_of_nonneg_left hf
    (zero_le_one.trans hA)))) (hs.trans he)

theorem nativeMatrix_change {v : Cut.Base ι → Coords r}
    {j : Fin 3} {S : Set (Params r × ℝ)}
    (hA : 1 ≤ A) (hv : OnBall v p d A)
    (hR : 0 < R) (hr : R ≤ d) (hs : A * R ≤ D)
    (hc : 0 < C) (h : Bound S D C (cutStep b j)) (hm : nativeArg v (p,ρ) ∈ S) :
    (∀ z ∈ closedBall (p,ρ) R, nativeArg v z ∈ cthickening D S) ∧
    OnBall (nativeMatrix b j v) (p,ρ) R (C*A) := by
  have hv' := nativeArg_change (ρ := ρ) hA hv hr
  have hn (z) (hz : z ∈ closedBall (p,ρ) R) : nativeArg v z ∈ cthickening D S := by
    apply closedBall_subset_cthickening hm D
    rw [mem_closedBall,dist_eq_norm] at hz ⊢
    exact (hv' _ (mem_closedBall.mpr ((dist_eq_norm _ _).le.trans hz)) _
      (mem_closedBall_self hR.le)).trans
      ((mul_le_mul_of_nonneg_left hz (zero_le_one.trans hA)).trans hs)
  refine ⟨hn,?_⟩
  intro z hz w hw
  rw [mul_assoc]
  exact (h.snd.change _ (hn _ hz) _ (hn _ hw)).trans
    (mul_le_mul_of_nonneg_left (hv' _ hz _ hw) hc.le)

theorem nativeMatrix_tails {v v' : Cut.Base ι → Coords r} {w : Cut.Base ι × ℝ}
    {j : Fin 3} {S : Set (Params r × ℝ)}
    (hc : 0 < C) (h : Bound S D C (cutStep b j))
    (hx : nativeArg v w ∈ cthickening D S) (hy : nativeArg v' w ∈ cthickening D S)
    (hs : ‖v w.1 - v' w.1‖ ≤ R) :
    ‖nativeMatrix b j v w - nativeMatrix b j v' w‖ ≤ C * R := by
  refine (h.snd.change _ hx _ hy).trans (mul_le_mul_of_nonneg_left ?_ hc.le)
  have hp := (norm_nonneg _).trans hs
  rw [← dist_eq_norm, Prod.dist_eq, Prod.dist_eq]
  exact max_le (max_le (by simpa [nativeArg] using hp) ((dist_eq_norm _ _).le.trans hs))
    (by simpa [nativeArg] using hp)

end Kirchhoff.Weights.Coupled
