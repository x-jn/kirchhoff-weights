module

public import Unified.BootstrapRadius

@[expose] public section

/-!
# Counting the two readings in the tame-path sum

The chronological index of a reading lies in the closed time interval
of its edge. On a fixed chronological fiber, being the last node of
the edge distinguishes the two possible readings.
-/

noncomputable section
namespace Kirchhoff.Unified.Stage.Bootstrap

open Weights.Inverse Cascade.UniformInverse Damping.Waits Finset

variable {K : Type} {M W : ℕ} {m : Layout K (Fin M)}
    {a R : ℝ} {U S₀ H₀ : ℕ → ℝ} {p : ℕ → ℕ}

abbrev Reading (m : Layout K (Fin M)) := Σ e, Times m e

def index (x : Reading m) : ℕ := node m x.1 x.2.val

def closing (x : Reading m) : Bool := decide (x.2.val = (m.right x.1 : ℤ)+1)

theorem index_range (hm : Weights.StageWeight.Fits m (edgeSteps S₀ H₀ p)) (x : Reading m) :
    middle S₀ H₀ p x.1.val ≤ index x ∧ index x ≤ middle S₀ H₀ p (x.1.val+1) ∧
    (closing x = true ↔ index x = middle S₀ H₀ p (x.1.val+1)) := by
  have h₁ : node m x.1 (-(m.left x.1:ℤ)) = middle S₀ H₀ p x.1.val :=
    (node_first _ _).trans (hm.start_eq _)
  have h₂ : node m x.1 ((m.right x.1:ℤ)+1) = middle S₀ H₀ p (x.1.val+1) :=
    hm.node_last_eq _
  have hlo : -(m.left x.1:ℤ) ≤ x.2.val := x.2.property.1
  have hhi : x.2.val ≤ (m.right x.1:ℤ)+1 := x.2.property.2
  rw [← h₁,← h₂,closing,decide_eq_true_eq,index]
  unfold node
  omega

theorem index_collision (hm : Weights.StageWeight.Fits m (edgeSteps S₀ H₀ p))
    {x y : Reading m} (hi : index x = index y) (he : closing x = closing y) :
    x = y := by
  have hnot (u v : Reading m) (hs : index u = index v) (ht : closing u = closing v) :
      ¬ u.1.val < v.1.val := by
    intro h
    obtain ⟨_,hu,hcu⟩ := index_range hm u
    obtain ⟨hv,_,hcv⟩ := index_range hm v
    have h₁ := middle_mono S₀ H₀ p (show u.1.val+1 ≤ v.1.val from h)
    have h₂ := middle_strictMono S₀ H₀ p (Nat.lt_succ_self v.1.val)
    have h₃ := hcu.mpr (le_antisymm hu (h₁.trans (hv.trans hs.ge)))
    exact (hcv.mp (ht.symm.trans h₃)).not_lt ((hs.symm.trans_le (hu.trans h₁)).trans_lt h₂)
  have hE : x.1 = y.1 := Fin.ext (le_antisymm (le_of_not_gt (hnot y x hi.symm he.symm))
    (le_of_not_gt (hnot x y hi he)))
  rcases x with ⟨e,i⟩
  rcases y with ⟨f,j⟩
  change e = f at hE
  subst f
  have hl : -(m.left e:ℤ) ≤ i.val := i.property.1
  have hr : -(m.left e:ℤ) ≤ j.val := j.property.1
  change node m e i.val = node m e j.val at hi
  unfold node at hi
  have heq : i = j := Subtype.ext (by omega)
  rw [heq]

theorem fiber_card (hm : Weights.StageWeight.Fits m (edgeSteps S₀ H₀ p))
    (X : Finset (Reading m)) (s : ℕ) :
    (X.filter (fun x => index x = s)).card ≤ 2 := by
  have hc : (X.filter (fun x => index x = s)).card ≤ (univ : Finset Bool).card := by
    apply card_le_card_of_injOn closing (fun x _ => mem_univ _)
    intro x hx y hy he
    exact index_collision hm ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm) he
  simpa using hc

theorem sum_radius_readings (h : Schedule a R U S₀ H₀) (hp : Allowed S₀ H₀ W p)
    (hm : Weights.StageWeight.Fits m (edgeSteps S₀ H₀ p)) (X : Finset (Reading m)) :
    ∑ x ∈ X, radius a R U S₀ H₀ p (index x) ≤ 2 * (count W * total a R U H₀) := by
  have hmap : ∀ x ∈ X, index x ∈ range (middle S₀ H₀ p M + 1) := by
    intro x _
    exact mem_range.mpr (Nat.lt_succ_of_le ((index_range hm x).2.1.trans
      (middle_mono S₀ H₀ p (show x.1.val+1 ≤ M from x.1.isLt))))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (h.sum_radius hp (middle S₀ H₀ p M+1))
    (by norm_num : (0:ℝ) ≤ 2))
  rw [← sum_fiberwise_of_maps_to' hmap (radius a R U S₀ H₀ p),Finset.mul_sum]
  apply sum_le_sum
  intro s _
  rw [sum_const,nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ (h.radius_pos _ _).le
  exact_mod_cast fiber_card hm X s

end Kirchhoff.Unified.Stage.Bootstrap
