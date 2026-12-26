module

public import Weights.InverseStep
public import Weights.InverseLinearize

@[expose] public section

/-!
# Four terms of the active source

On an old edge, compare the actual output with the stopped map at
the trial active pairs and the old passive pairs and energy. On a
new edge, first compare with the ideal map at the trial parameters,
then use the ideal map at the model parameters. The remaining terms
are the two-point linearization and the drift of the next reference.
-/

noncomputable section

namespace Kirchhoff.Weights.Inverse

open Cascade.UniformInverse
open Cascade.Wiring (external)

section Slot

variable {J : Type*} [Fintype J]

/-- The difference of two return outputs at a common active input y.
Only the external rows of returns require a transfer comparison. -/
structure OutputComparison (s : J → ℝ) (y X Z : Space J) (r : ℝ) : Prop where
  ordinary : ‖X-Z‖ ≤ r
  exterior : ∀ j, s j < 1 → ∃ U V : Transfer,
    X j = U (y j) ∧ Z j = V (y j) ∧ ‖U - V‖ ≤ r

variable {s : J → ℝ} {y X Z : Space J} {r H : ℝ}

theorem OutputComparison.bound (h : OutputComparison s y X Z r)
    (hH : 1 ≤ H) (hs : ∀ j, s j ≤ 1)
    (hy : ∀ j, s j < 1 → ‖y j‖ ≤ H * s j) (j : J) :
    ‖(X-Z) j‖ ≤ s j * (H * r) := by
  have hr := (norm_nonneg _).trans h.ordinary
  rcases (hs j).eq_or_lt with hj|hj
  · rw [hj,one_mul]
    exact ((norm_le_pi_norm _ _).trans h.ordinary).trans (le_mul_of_one_le_left hr hH)
  · obtain ⟨U,V,hu,hv,huv⟩ := h.exterior j hj
    rw [Pi.sub_apply,hu,hv,← transfer_sub]
    exact ((U-V).le_opNorm _).trans
      ((mul_le_mul huv (hy j hj) (norm_nonneg _) hr).trans_eq (by ring))

/-- A repeated output comparison at the same map. The homogeneous
transfer on a return comes from the row of that map. -/
theorem OutputComparison.self {f : Space J → Space J} {A : Operator J}
    {x p : Space J} {δ : ℝ}
    (h : LocalComparison f A x y p s H δ) (hr : 0 ≤ r) :
    OutputComparison s y (f y) (f y) r := by
  refine ⟨by simpa using hr,fun j hj => ?_⟩
  obtain ⟨_,_,T,_,_,ht⟩ := h.exterior j hj
  exact ⟨T y,T y,ht.atY,ht.atY,by simpa using hr⟩

def sourceConstant (H B δ D : ℝ) := (2*H+1) * B + (1+2*H) * δ * D

/-- Each assumption is local to a single arc, its two endpoint
references and the evaluated trial input. -/
structure ShotComparison (s : J → ℝ) (A : Operator J)
    (x x' y X : Space J) (H B δ w : ℝ) : Prop where
  size : ∀ j, s j < 1 → ‖y j‖ ≤ H * s j
  terms : ∃ (f : Space J → Space J) (p Z : Space J),
    OutputComparison s y X Z (w*B) ∧
    OutputComparison s y Z (f y) (w*B) ∧
    LocalComparison f A x y p s H δ ∧
    ∀ j, ‖(f x-x') j‖ ≤ s j * (w*B)

variable {A : Operator J} {x x' : Space J} {B δ w D : ℝ}

theorem ShotComparison.old {f : Space J → Space J} {p : Space J}
    (hsize : ∀ j, s j < 1 → ‖y j‖ ≤ H * s j)
    (h₁ : OutputComparison s y X (f y) (w*B))
    (h₂ : LocalComparison f A x y p s H δ)
    (hs : ∀ j, 0 < s j) (h₀ : f x = x') :
    ShotComparison s A x x' y X H B δ w := by
  have hwb := (norm_nonneg _).trans h₁.ordinary
  refine ⟨hsize,f,p,f y,h₁,OutputComparison.self h₂ hwb,h₂,fun j => ?_⟩
  rw [h₀,sub_self,Pi.zero_apply,norm_zero]
  exact mul_nonneg (hs j).le hwb

theorem ShotComparison.bound (h : ShotComparison s A x x' y X H B δ w)
    (hH : 1 ≤ H) (hδ : 0 ≤ δ) (hs : ∀ j, 0 < s j ∧ s j ≤ 1)
    (hw : 0 < w) (hD : 0 ≤ D)
    (hy : ∀ j, ‖y j - x j‖ ≤ w * s j * D) (j : J) :
    ‖(X - x' - A (y-x)) j‖ ≤ w * s j * sourceConstant H B δ D := by
  obtain ⟨hsize,f,p,Z,h₁,h₂,h₃,h₄⟩ := h
  have e : X - x' - A (y-x) =
      (X-Z) + (Z-f y) + (f y - f x - A (y-x)) + (f x-x') := by abel_nf
  have hy' (k : J) : ‖y k-x k‖ ≤ s k * (w*D) := (hy k).trans_eq (by ring)
  have h₁' := h₁.bound hH (fun i => (hs i).2) hsize j
  have h₂' := h₂.bound hH (fun i => (hs i).2) hsize j
  have h₃' := h₃.linearize (zero_le_one.trans hH) hδ hs (mul_nonneg hw.le hD) hy' j
  rw [e]
  simp only [Pi.add_apply]
  refine ((norm_add_le ..).trans (add_le_add
    ((norm_add_le ..).trans (add_le_add
      ((norm_add_le ..).trans (add_le_add h₁' h₂')) h₃')) (h₄ j))).trans_eq ?_
  unfold sourceConstant
  ring

end Slot

variable {K : Type*} {S : K → Type*} [∀ k, Fintype (S k)] {M : ℕ}

def Shots (m : Layout K (Fin M)) (I : ∀ k, S k) (A : ∀ k, ℤ → Operator (S k))
    (α : ℝ) (w : Fin M → ℤ → ℝ) (Y₀ Y G : m.States S) (H B δ : ℝ) : Prop :=
  ∀ e (i j : Times m e), j.val = i.val+1 →
    ShotComparison (Profile.weight α (external I (m.kind e)) i.val) (A (m.kind e) i.val)
      (Y₀ e i) (Y₀ e j) (Y e i) (G e i) H B δ (w e i.val)

variable {m : Layout K (Fin M)} {I : ∀ k, S k} {A : ∀ k, ℤ → Operator (S k)}
    {α : ℝ} {w : Fin M → ℤ → ℝ} {Y₀ Y G : m.States S} {H B δ D N L R : ℝ}

theorem Shots.bound (h : Shots m I A α w Y₀ Y G H B δ)
    (hH : 1 ≤ H) (hδ : 0 ≤ δ) (hα : 0 ≤ α) (hD : 0 ≤ D)
    (hw : ItineraryWeight m w L R) (hy : NodeBound m I α w (Y-Y₀) D)
    (hN : sourceConstant H B δ D ≤ N) :
    StepBound m I α w (source m A Y₀ Y G) N := by
  intro e j hj k
  let i := earlier m e j
  have hi : j.val = i.val+1 := earlier_step m hj
  have hp := hw.pos e i.val i.property
  have hq := Profile.weight_pos α (external I (m.kind e)) i.val
  have hs := (h e i j hi).bound hH hδ
    (fun l => ⟨hq l,Profile.weight_le hα _ _ l⟩) hp hD (hy e i) k
  rw [source_eq m A Y₀ Y G hi,show j.val - 1 = i.val by omega]
  exact hs.trans (mul_le_mul_of_nonneg_left hN (mul_nonneg hp.le (hq _).le))

end Kirchhoff.Weights.Inverse
