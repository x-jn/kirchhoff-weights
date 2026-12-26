module

public import Unified.StageZetaFuture
public import Unified.StageSmall

@[expose] public section

/-!
# Effect of changing the path on an old label

Use the actual perturbed solution at a switch. For the model path the
normalization can be recovered from the equations and line condition
by 'Passive.recover'. The variation keeps the stronger square of the
cutoff on a future segment up to the old terminal node.
-/

noncomputable section
namespace Kirchhoff.Unified.Stage

open Damping.Waits Real Finset

def changeCost (a C : ℝ) (K W : ℕ) := earlyCost a C K W + lateCost a C W

variable {a R α C : ℝ} {V S H : ℕ → ℝ} {K W M l s t j : ℕ} {p : ℕ → ℕ}

theorem changeCost_nonneg (ha : 1 < a) (hC : 0 ≤ C) (K W : ℕ) : 0 ≤ changeCost a C K W := by
  have h := zero_lt_one.trans ha
  unfold changeCost earlyCost lateCost count
  positivity

theorem Ready.earlier (h : Ready a R α V S H K) (hp : Allowed S H W p)
    (hC : 0 ≤ C) (hl : l+K+3 ≤ M/4) (ht : t ≤ middle S H p (4*(l+K+1)))
    {Δ : ℕ → ℝ} (hΔ : ∀ i < t, Δ i ≤ C * weight a R α V S H p K M i) (j : ℕ) :
    ∑ i ∈ range t, Δ i ≤ changeCost a C K W * freq R a l * weight a R α V S H p K M j := by
  have he := h.early hp hC hl (F := range t) (fun _ hi => (mem_range.mp hi).le.trans ht)
    (fun _ hi => hΔ _ (mem_range.mp hi))
  have ha := h.apos
  exact he.trans (mul_le_mul (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_right (by unfold lateCost count; positivity : 0 ≤ lateCost a C W))
    (freq_pos h.rpos h.apos l).le) (h.delta_le ..) (delta_pos ..).le
      (mul_nonneg (changeCost_nonneg h.growth hC K W) (freq_pos h.rpos h.apos l).le))

namespace Passive

open Cascade.Directions
open Weights.Phase (travel)

variable {T U : ℕ → Op} {g h D D' Δ : ℕ → ℝ} {v : Plane} {y y' : Pair}
  {β μ γ d A B c E J F : ℝ}

theorem PastData.old_update (ht : PastData T D g v s t A B c d μ α (H (l-1)))
    (hu : PastData U D' h v s t A B c d μ α (H (l-1)))
    (r : LabelClock a R α β γ V S H p K W l d) (u : Scale A B c C (freq R a l))
    (z : Small (freq R a l) (cutoff α S l) E J (max 1 (pastCap A B c)) (changeCost a F K W))
    (hμ : 0 < μ) (hα : α = μ/4) (hσ : S l ≤ 2*H (l-1)) (hv : ‖v‖ = 1)
    (hband : ∀ i ∈ Ico s t, l ≤ nodeGen S H p i + K + 1) (hst : s ≤ t)
    (hl : l+K+3 ≤ M/4) (ht' : t ≤ middle S H p (4*(l+K+1))) (hF : 0 ≤ F)
    (hΔ : ∀ i, 0 ≤ Δ i) (hstep : ∀ i < t, Δ i ≤ F * weight a R α V S H p K M i)
    (hD : ∀ i < t, |D i - D' i| ≤ C * Δ i)
    (hnear : ∀ i, s ≤ i → i < t → ‖T i - U i‖ ≤ C * Δ i)
    (hfar : ∀ i < s, ‖T i - U i‖ ≤ C * freq R a l * Δ i)
    (hj : j ≤ t) (hy : ‖y‖ ≤ E * cutoff α S l^2)
    (hc : ‖y-y'‖ ≤ 2*J*cutoff α S l^2 * weight a R α V S H p K M j) :
    ‖update T (exponent a R β γ S H p D) t (travel T s t) v y j -
      update U (exponent a R β γ S H p D') t (travel U s t) v y' j‖ ≤
      √(cutoff α S l) * weight a R α V S H p K M j := by
  have he := r.ready.earlier r.allowed hF hl ht' hstep j
  exact z.past_change hv (r.ready.weight_pos ..).le hy hc
    ((hu.bound r u hμ hα hσ hband hst hj).trans (le_max_right ..))
    ((ht.stability hu r u hμ hα hσ hv hband hst hΔ hD hnear hfar hj).trans
      (mul_le_mul_of_nonneg_left he (sq_nonneg _)))

theorem FutureData.old_update {n : ℕ} (ht : FutureData T D g v s t n B c α (S l))
    (hu : FutureData U D' h v s t n B c α (S l))
    (r : LabelClock a R α β γ V S H p K W l d) (u : Scale A B c C (freq R a l))
    (z : Small (freq R a l) (cutoff α S l) E J (max 1 (pastCap A B c)) (changeCost a F K W))
    (hconst : B/c ≤ exp (α/16*S 0)) (hv : ‖v‖ = 1)
    (hl : l+K+3 ≤ M/4) (ht' : t ≤ middle S H p (4*(l+K+1))) (hF : 0 ≤ F)
    (hΔ : ∀ i, 0 ≤ Δ i) (hstep : ∀ i ∈ Ico s n, Δ i ≤ F * weight a R α V S H p K M i)
    (hD : ∀ i ∈ Ico s n, |D i - D' i| ≤ C * Δ i)
    (hnear : ∀ i, s ≤ i → i < t → ‖T i - U i‖ ≤ C * Δ i)
    (hfar : ∀ i, t ≤ i → i < n → ‖T i - U i‖ ≤
      C * freq R a l * (radius a R V S H p i * Δ i))
    (hst : s ≤ t) (htn : t ≤ n) (hj : s ≤ j) (hj' : j ≤ n) (hn : n ≤ middle S H p (M+1))
    (hy : ‖y‖ ≤ E * cutoff α S l^4)
    (hc : ‖y-y'‖ ≤ 2*J*cutoff α S l^4 * weight a R α V S H p K M j) :
    ‖update T (exponent a R β γ S H p D) s (adjugate (travel T s t)) v y j -
      update U (exponent a R β γ S H p D') s (adjugate (travel U s t)) v y' j‖ ≤
      cutoff α S l ^ 2 * weight a R α V S H p K M j := by
  have he := r.ready.both r.allowed hF hl (hj'.trans hn) (E := Ico s t) (F := Ico s j)
    (Δ := Δ) (fun _ hi => (mem_Ico.mp hi).2.le.trans ht') (fun _ hi => (mem_Ico.mp hi).2)
  have hm (i : ℕ) (hi : i ∈ Ico s t ∪ Ico s j) : i ∈ Ico s n := by
    rcases mem_union.mp hi with h|h
    · exact mem_Ico.mpr ⟨(mem_Ico.mp h).1,(mem_Ico.mp h).2.trans_le htn⟩
    exact mem_Ico.mpr ⟨(mem_Ico.mp h).1,(mem_Ico.mp h).2.trans_le hj'⟩
  exact z.future_change hv (r.ready.weight_pos ..).le hy hc
    (hu.bound r u hconst hst hj hj')
    ((ht.stability hu r u hconst hv hΔ hD hnear hfar hst hj hj').trans
      (mul_le_mul_of_nonneg_left (he (fun i hi => hstep i (hm i hi)))
        (mul_nonneg (sq_nonneg _) (inv_pos.mpr (cutoff_pos ..)).le)))

end Passive
end Kirchhoff.Unified.Stage
