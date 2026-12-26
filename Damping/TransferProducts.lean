module

public import Damping.TransferTrial
public import Damping.GrowthPast

@[expose] public section

/-!
# Uniform subproducts in the planes used by the band estimates

These are the far fields of the prepared-line estimates. We also
allow the initial band to start at zero and the final band to stop
before its prescribed outer end. The endpoint index need not carry
an additional arc.
-/

noncomputable section
namespace Damping.Transfer.Modal

open Damping.Waits
open Kirchhoff.Unified.Stage (Schedule Allowed radius)
open Kirchhoff.Weights.Old (Period Readings Reference Controlled)
open Kirchhoff.Weights.Phase (ProductBound)
open Kirchhoff.Cascade.Products
open Finset Real

variable {ι : Type*} [DecidableEq ι] {Q : Set (ℝ × ℝ)}
variable {F : Trace ι} {X : Guide ι Q} {P : Reference Q}
variable {a R b L C T m J M ε κ B Y r α θ c ω : ℝ}
variable {U S H : ℕ → ℝ} {p : ℕ → ℕ} {n W K u j l s t : ℕ}

theorem pastConst_one (hM : 1 ≤ M) (a c : ℝ) : 1 ≤ pastConst (2*M) a c := by
  have hm := zero_lt_one.trans_le hM
  have h₁ := Arc.price_nonneg (by positivity : 0 < 2*M)
  have h₂ : 1 ≤ Real.exp (Arc.price (2*M)/2) := Real.one_le_exp (by positivity)
  have h₃ : 1 ≤ 32*(2*M) := by linarith
  exact (one_le_mul_of_one_le_of_one_le h₃ h₂).trans (le_max_left (pastPrefactor (2*M)) _)

namespace Trial

variable (h : Trial F X a R b L C T m J M ε κ U S H p n)
include h

theorem past_products (hc : Constants C T m J Y M) (hw : Schedule a R U S H)
    (hp : Allowed S H W p) (hb : Budget a R α B C T m J Y M r κ U S H W)
    (hk : Width a c B M r θ α K) (hi : Label a R F.base B c ω F.friction U l)
    (hα : 0 < α) (hs : s ≤ middle S H p (4*(l-K))) (hsn : s ≤ n) :
    ProductBound (F.plane a R ω S H p n) 0 s
      (pastConst (2*M) a c * Real.exp (α/64 * H (l-1))) := by
  have ha := pastConst_one hc.large a c
  have hH := hw.Hnonneg (l-1)
  by_cases hl : K < l
  · refine plane_bound (T := F.reduced a R ω S H p) hsn ?_
    intro v w _ hv hws
    have ht := h.past hc hw hp hb hk hi hl (hws.trans hs) hv (hws.trans hsn)
    exact ht.mono (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hk.past hH)) (zero_le_one.trans ha))
  · have hs₀ : s = 0 := by
      rw [Nat.sub_eq_zero_of_le (not_lt.mp hl), Nat.mul_zero] at hs
      exact Nat.eq_zero_of_le_zero hs
    rw [hs₀]
    exact (ProductBound.empty _ _).mono
      (one_le_mul_of_one_le_of_one_le ha (Real.one_le_exp (by positivity)))

theorem future_products (hc : Constants C T m J Y M) (hw : Schedule a R U S H)
    (hp : Allowed S H W p) (hb : Budget a R α B C T m J Y M r κ U S H W)
    (hk : Width a c B M r θ α K) (hi : Label a R F.base B c ω F.friction U l)
    (hθ : θ < 1) (hS : ∀ j, S (j+1) ≤ a^θ * S j) (hα : 0 < α)
    (hr : 0 ≤ r) (hr' : r < 1) (hd : Long F X P S H p Y r n) (hP : P.Regular Y)
    (hs : s = n ∨ middle S H p (4*(l+K+1)) ≤ s) :
    ProductBound (F.plane a R ω S H p n) s n (Real.exp (α/16 * S l)) := by
  rcases hs with rfl|hs
  · have h₀ := zero_le_one.trans (hw.Sle l)
    exact (ProductBound.empty _ _).mono (Real.one_le_exp (by positivity))
  · rw [show α/16*S l = α*S l/16 by ring, inv_cutoff_future]
    refine plane_bound (T := F.reduced a R ω S H p) le_rfl ?_
    exact fun _ _ h₁ h₂ h₃ =>
      (h.future hc hw hp hb hk hi hθ hS hα hr hr' hd hP (hs.trans h₁) h₂ h₃).1

theorem later_products (hc : Constants C T m J Y M) (hw : Schedule a R U S H)
    (hp : Allowed S H W p) (hb : Budget a R α B C T m J Y M r κ U S H W)
    (hi : Label a R F.base B c ω F.friction U l)
    (hθ : θ < 1) (hS : ∀ j, S (j+1) ≤ a^θ * S j)
    (hr : 0 ≤ r) (hr' : r < 1) (hd : Long F X P S H p Y r n) (hP : P.Regular Y)
    (hρ : ω/freq R a j ≤ slowLimit M c) (hs : middle S H p (4*j) ≤ s) :
    ProductBound (F.plane a R ω S H p n) s n (oldConst M r B *
      Real.exp (oldConst M r B * freq R a l * shortTail a R S j)) := by
  let Z := X.readings F a R S H p
  let D := Z.data P Y (radius a R U S H p)
  have hz := h.local_read hc hd
  have hv := hw.radius_pos p
  have hf := hz.fits hv hP hc.valid hc.period hr hr'.le
  refine plane_bound (T := F.reduced a R ω S H p) le_rfl ?_
  intro u v hu huv hvn
  have he := (D.sub_drift (fun _ ht => hz.error_nonneg hv ht) huv hvn).trans
    (Readings.error_sum h.cost P hb.drift)
  rw [Trace.reduced, show F.period = D.arc by rfl]
  exact old_bound (hf.restrict (Nat.zero_le u) hvn) hw hθ hS hp hb.wait hc.high hr hr'
    (hi.pos hw) hi.upper (hρ.trans (min_le_left _ _)) (hi.shear hw hb) (hs.trans hu) huv he

end Trial

private theorem segment_eq {Z : Type*} [Monoid Z] {A B : ℕ → Z}
    (h : ∀ u, s ≤ u → u < s+n → A u = B u) : segment A s n = segment B s n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [segment_succ, segment_succ, ih (fun _ h₁ h₂ => h _ h₁ (by omega)),
      h (s+n) (by omega) (by omega)]

omit [DecidableEq ι] in
theorem Trace.edge_segment (F : Trace ι)
    (hgen : ∀ u, s ≤ u → u < s+n → nodeGen S H p u = j) (a R ω : ℝ) :
    segment (F.reduced a R ω S H p) s n =
      segment (fun u => Transfer.reduced (Real.sqrt F.base * F.friction ω / ω)
        (F.period u) (ω/freq R a j)) s n := by
  apply segment_eq
  intro u h₁ h₂
  rw [Trace.reduced, reducedStep, hgen u h₁ h₂]

theorem Trial.edge_products {A D : Q → Period} {f : ℕ}
    (h : Trial F X a R b L C T m J M ε κ U S H p n)
    (hc : Constants C T m J Y M) (hw : Schedule a R U S H)
    (hb : Budget a R α B C T m J Y M r κ U S H W)
    (hi : Label a R F.base B c ω F.friction U l)
    (hr : 0 ≤ r) (hr' : r < 1) (hd : Long F X P S H p Y r n)
    (hA : Mark A Y M) (hD : Mark D Y M) (hρ : ω/freq R a j ≤ slowLimit M c)
    (htn : t ≤ n) (hgen : ∀ u, s ≤ u → u < t → nodeGen S H p u = j)
    (hl : ∀ u, s ≤ u → u < t → u < f →
      Period.Close (X.period F u (X.source u)) (A (X.source u)) (Y*r^(f-u)))
    (hh : ∀ u, s ≤ u → u < t → f < u →
      Period.Close (X.period F u (X.source u)) (D (X.source u)) (Y*r^(u-1-f))) :
    ProductBound (F.plane a R ω S H p n) s t (oldConst M r B) := by
  have hv := hw.radius_pos p
  have hY := (le_self_pow₀ hc.valid (by decide : (2:ℕ) ≠ 0)).trans hc.period
  have hs := div_pos (hi.pos hw) (freq_pos hw.rpos hw.apos j)
  refine plane_bound (T := F.reduced a R ω S H p) htn ?_
  intro u v hu huv hvt
  rw [Trace.edge_segment F (j := j) (fun i h₁ h₂ => hgen i (hu.trans h₁) (by omega)),
    show F.period = (X.readings F a R S H p).arc by rfl]
  exact edge_bound (f := f) (h.local_read hc hd) hv hc.valid hY hc.high hA hD hr hr' hs
    (hρ.trans (min_le_left _ _)) (hi.shear hw hb) h.cost hb.drift huv (hvt.trans htn)
    (fun i h₁ h₂ => hl i (hu.trans h₁) (h₂.trans_le hvt))
    (fun i h₁ h₂ => hh i (hu.trans h₁) (h₂.trans_le hvt)) B

end Damping.Transfer.Modal
