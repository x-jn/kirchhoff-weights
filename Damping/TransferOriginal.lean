module

public import Damping.TransferUndamped
public import Damping.TransferProducts

@[expose] public section

/-!
# Both exterior estimates in the original undamped variables

The operator at each node is the fundamental matrix of the actual
coefficient up to the recorded stop, evaluated at the actual frequency.
The slow side uses the exact geometric tail of the square-root waits.
-/

noncomputable section
namespace Damping.Transfer.Undamped

open Kirchhoff.Weights Kirchhoff.Unified.Stage
open Kirchhoff.Weights.StageWeight (frequency short steps mark gen)
open Kirchhoff.Weights.Phase (outgoing ProductBound)
open Damping.Transfer.Modal (Guide Trial Long)
open Damping.Waits (freq old_ratio_small)

variable {ι : Type*} [DecidableEq ι] {Q : Set (ℝ × ℝ)}
    {F : Modal.Trace ι} {X : Guide ι Q} {P : Old.Reference Q}
    {a R b L C T m J M ε κ B Y r α c ω : ℝ}
    {H : ℕ → ℝ} {e : ℕ → ℕ} {n W K l s t : ℕ}

def actual (F : Modal.Trace ι) (a R ω : ℝ) (H : ℕ → ℝ) (e : ℕ → ℕ) (u : ℕ) :=
  (F.period u).U (ω/frequency a R (gen (steps a R H e) u))

omit [DecidableEq ι] in
theorem reduced_eq (hw : StageWeight.Clock a R H (steps a R H e)) (hγ : F.friction ω = 0) :
    F.reduced a R ω (short a R) H (outgoing (short a R) H e) = actual F a R ω H e := by
  funext u
  rw [Modal.Trace.reduced,hγ,mul_zero,zero_div,reducedStep,generations hw]
  have hp : shift 0 (F.period u) = F.period u := by simp [shift]
  apply ContinuousLinearMap.ext
  intro z
  rw [reduced_apply,hp]
  simp [shear_apply,actual,frequency,freq]

theorem tail_exact (hw : StageWeight.Waits a R H) (l K : ℕ) :
    freq R a l * shortTail a R (short a R) (l+K+1) = short a R l * Old.tailRatio a K := by
  rw [shortTail,← tsum_mul_left]
  exact Old.short_profile_exact hw l K


local notation "S₀" => short a R
local notation "p₀" => outgoing S₀ H e
local notation "path" => plane (actual F a R ω H e) n

theorem exterior (hw : StageWeight.Waits a R H) (hl : ∀ x ≥ R, 1 + Real.log x ^ 2 ≤ √x)
    (he : ∀ j, e j ≤ W)
    (h : Trial F X a R b L C T m J M ε κ 1 S₀ H p₀ n)
    (hc : Constants C T m J Y M) (hb : Budget a R α B C T m J Y M r κ 1 S₀ H W)
    (hk : Width a c B M r (1/2) α K) (hα : 0 < α)
    (hγ : F.friction ω = 0) (hi : Modal.Label a R F.base B c ω F.friction 1 l)
    (hr : 0 ≤ r) (hr' : r < 1) (hd : Long F X P S₀ H p₀ Y r n) (hP : P.Regular Y)
    (hs : s ≤ mark (steps a R H e) (4*(l-K))) (hsn : s ≤ n)
    (ht : mark (steps a R H e) (4*(l+K+1)) ≤ t) :
    ProductBound path 0 s (pastConst (2*M) a c * Real.exp (α/64 * H (l-1))) ∧
    ProductBound path t n (oldConst M r B *
      Real.exp (oldConst M r B * (S₀ l * Old.tailRatio a K))) ∧
    ProductBound path t n (Real.exp (α/16 * S₀ l)) := by
  have hsched := schedule hw hl
  have hp := allowed a R H he
  have hW : (W:ℝ) ≤ √R := by
    simpa [StageWeight.short,frequency] using
      (show (W:ℝ) ≤ S₀ 0 from (le_add_of_nonneg_right zero_le_one).trans hb.wait)
  have hrule : F.plane a R ω S₀ H p₀ n = path := by
    rw [Modal.Trace.plane,reduced_eq (hw.clock hW he) hγ]
  rw [← hrule]
  have hθ : (1:ℝ)/2 < 1 := by norm_num
  have hS (j : ℕ) : S₀ (j+1) ≤ a^((1:ℝ)/2) * S₀ j := (ratio hw j).le
  have hρ := old_ratio_small hsched.rpos hsched.growth
    (slowLimit_pos (zero_lt_one.trans_le hc.large) hi.low) hk.slow
    (Nat.lt_succ_self (l+K)) hi.upper
  refine ⟨h.past_products hc hsched hp hb hk hi hα hs hsn,?_,
    h.future_products hc hsched hp hb hk hi hθ hS hα hr hr' hd hP (.inr ht)⟩
  have hh := h.later_products hc hsched hp hb hi hθ hS hr hr' hd hP hρ ht
  rw [mul_assoc (oldConst M r B) (freq R a l),tail_exact hw] at hh
  exact hh

end Damping.Transfer.Undamped
