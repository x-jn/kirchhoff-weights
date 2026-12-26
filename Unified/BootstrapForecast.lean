module

public import Unified.BootstrapPrefix
public import Weights.InverseEndpoints

@[expose] public section

/-!
# The single discontinuity of the extension model

At the appended edge the forecast drops some passive coordinates.
Its parameter jump is measured against the floor of the extension
weight. Earlier junctions keep the old exact solution.
-/

noncomputable section
namespace Kirchhoff.Unified.Stage.Bootstrap

open Weights.Inverse Cascade.UniformInverse
open Damping.Waits Real

variable {K : Type} {S : K → Type} {M W k : ℕ} {I : ∀ k, S k}
    {a R α μ c L η : ℝ} {U S₀ H₀ : ℕ → ℝ} {p : ℕ → ℕ}
    {kind : Fin (M+1) → K} {E : Type} [PseudoMetricSpace E] {Q : Set E}
    {Y : (layout kind S₀ H₀ p).States S}
    {P : Reference (layout kind S₀ H₀ p) S E} {q : Parameters (layout kind S₀ H₀ p) E}

theorem forecast_tail (h : Schedule a R U S₀ H₀) (hp : Allowed S₀ H₀ W p)
    (hα : 0 ≤ α) (hμ : α ≤ μ) (hη : 0 ≤ η)
    (htr : Truncation a R 0 α η U S₀) :
    let w := weight a R α U S₀ H₀ p k M (middle S₀ H₀ p M)
    exp (-μ * (incoming S₀ H₀ M:ℝ)) ≤ η*w ∧ exp (-μ * (p M:ℝ)) ≤ η*w := by
  intro w
  have ht := (incoming_bounds h.Sle h.Smono h.Hmono h.upper
    (j := M/4) (m := M) (by omega) (by omega)).1
  have hu : S₀ (M/4) ≤ p M := ht.trans (Nat.cast_le.mpr (hp M).1)
  have hw : err U R a (M/4) ≤ w := by
    have hr : radius a R U S₀ H₀ p (middle S₀ H₀ p M) ≤ w :=
      Damping.Extension.radius_le_weight le_rfl (delta_pos ..).le
    rwa [radius,nodeGen_middle] at hr
  have he : exp (-α * S₀ (M/4)) ≤ η*w := by
    apply le_trans _ (mul_le_mul_of_nonneg_left hw hη)
    simpa only [sub_zero] using htr (M/4)
  have hs := zero_le_one.trans (h.Sle (M/4))
  exact ⟨(exp_le hα hμ hs ht).trans he,(exp_le hα hμ hs hu).trans he⟩

theorem Prefix.forecast_jump (hy : Prefix I a R α c U Y P q)
    (h : Schedule a R U S₀ H₀) (hp : Allowed S₀ H₀ W p)
    (hα : 0 < α) (hμ : α ≤ μ) (hc : 0 ≤ c) (hL : 0 ≤ L)
    (htr : Truncation a R 0 α (allowance L 1) U S₀)
    (hr : Regular P I α L Q) (hm : CommonMark P I μ L Q)
    (hq : ∀ e i, q e i ∈ Q)
    (hj : Joined (prior kind S₀ H₀ p) I (old Y))
    (hchange : ∀ e : Fin (M+1), M = e.val+1 →
      dist (q (Fin.last M) (first _ _)) (q e (last _ _)) ≤
        allowance L 1 * delta α S₀ k M) :
    let n := layout kind S₀ H₀ p
    JumpBound n (fun e i => weight a R α U S₀ H₀ p k M (node n e i))
      (modelJump n I Y) (c+1) := by
  intro n
  refine last_jump (h.extension_itinerary hα (layout_fits _ _ _ _) k)
    (by positivity) (old_join hj) ?_
  intro e f hef hf
  have hlast : f = Fin.last M := Fin.ext (by simp; omega)
  subst f
  let f := Fin.last M
  let i := last (n.left e) (n.right e)
  let j := first (n.left f) (n.right f)
  let w := weight a R α U S₀ H₀ p k M (middle S₀ H₀ p M)
  let r := radius a R U S₀ H₀ p (middle S₀ H₀ p M)
  have hη := (allowance_pos hL zero_le_one).le
  have hpos : 0 ≤ w := (h.weight_pos ..).le
  have hs : node n e ((n.right e:ℤ)+1) = middle S₀ H₀ p M := by
    rw [(layout_fits kind S₀ H₀ p).node_last_eq e,← hef]
    rfl
  have hb : ‖Y e i (I (n.kind e)) - P e i (q e i) (I (n.kind e))‖ ≤ w*c := by
    apply le_trans _ (mul_le_mul_of_nonneg_right
      (show r ≤ w from Damping.Extension.radius_le_weight (r := radius a R U S₀ H₀ p)
        (α := α) (m := middle S₀ H₀ p M) le_rfl (delta_pos α S₀ k M).le) hc)
    have hu := hy.model h hc e i (I ((layout kind S₀ H₀ p).kind e))
    have hs' : node (layout kind S₀ H₀ p) e i.val = middle S₀ H₀ p M := hs
    simp only [width,pureWeight,hs',Profile.weight,Profile.exponent,
      Cascade.Wiring.external_internal,Bool.false_eq_true,ite_false,neg_zero,zero_mul,
      exp_zero,mul_one,Pi.sub_apply] at hu
    exact hu
  obtain ⟨b,hb₁,hb₂⟩ := hm e f hef _ (hq e i)
  obtain ⟨h₁,h₂⟩ := forecast_tail (k := k) (M := M) h hp hα.le hμ hη htr
  have h₁' : exp (-μ*(n.right e:ℝ)) ≤ allowance L 1*w := by
    change exp (-μ*(incoming S₀ H₀ (e.val+1):ℝ)) ≤ _
    rw [← hef]
    exact h₁
  have hd : dist (q f j) (q e i) ≤ allowance L 1*w :=
    (hchange e hef).trans (mul_le_mul_of_nonneg_left (h.delta_le ..) hη)
  have hi := hb₁.trans (mul_le_mul_of_nonneg_left h₁' hL)
  have hj' := hb₂.trans (mul_le_mul_of_nonneg_left h₂ hL)
  have hv := (hr.internal f j (hq f j) (hq e i)).trans (mul_le_mul_of_nonneg_left hd hL)
  have hu := (norm_sub_le_norm_sub_add_norm_sub _ (P f j (q e i) (I (n.kind f))) _).trans
    (add_le_add hv hj')
  have ht := (norm_sub_le_norm_sub_add_norm_sub _ b _).trans
    (add_le_add hi ((norm_sub_rev ..).trans_le hu))
  have ha : (2+1)*L*allowance L 1 ≤ 1 := by
    rw [allowance,← mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith
  rw [hs,hy.2]
  exact ((norm_sub_le_norm_sub_add_norm_sub ..).trans (add_le_add hb ht)).trans
    (by change _ ≤ w*(c+1); linarith only [mul_le_mul_of_nonneg_right ha hpos])

end Kirchhoff.Unified.Stage.Bootstrap
