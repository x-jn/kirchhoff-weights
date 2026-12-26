module

public import Damping.TransferUniform
public import Damping.TransferReserves

@[expose] public section

/-!
# Far past and both old-mode bounds on the square-root schedule

The constants precede the period of the frequency factors and the
choice of the weight. A single family of marked orbits supplies the
two ends of every long stay. All periods and clocks used for the
test frequency are in the original, undamped variables.
-/

noncomputable section
namespace Damping.Transfer.Undamped

open Kirchhoff.Weights Kirchhoff.Weights.Coupled
open Kirchhoff.Weights.StageWeight (frequency short steps mark)
open Kirchhoff.Weights.Phase (outgoing ProductBound)
open Kirchhoff.Cascade Kirchhoff.Cascade.Factors
open Kirchhoff.Weights.CutReference (MovingMarks Four)
open Kirchhoff.Slow Kirchhoff.Slow.Chain Kirchhoff.Slow.Chain.Pattern
open Kirchhoff.Certificate.Symbolic
open Damping.Transfer.Modal (Guide Trial Native Calibrated markAt)
open Filter
open scoped Topology

variable {w : AllRows} {u : ℝ} {D₀ : Paired w u} {M₀ : Marks w u D₀.endpoints}
    {Q : Set Physical} {X : Set ℝ} {F₀ : (M₀.B 0).Family}
    {m₀ : MovingMarks (1/2000) (1001/2000) M₀.B M₀.V M₀.y M₀.T}
    {P : CutAssembly.System (dilation u) 1 (18/5) (1/2000) (1001/2000) M₀.y M₀.T}
    {Z : Four m₀ P} {δ D C T J B : ℝ}

theorem old_modes (hc : Calibrated Z δ D C T J)
    (hf : Matches M₀ F₀ m₀ Q X) (hL : LongFamily M₀ F₀ Q X) (hB : 1 ≤ B) :
    let a := dilation u
    let r := Real.exp (-δ)
    ∀ᶠ Y : ℝ in atTop, ∀ᶠ M : ℝ in atTop,
    let ρ₀ := slowLimit M B⁻¹
    let C₁ := pastConst (2*M) a B⁻¹
    let C₂ := oldConst M r B
    0 < ρ₀ ∧ 0 < C₁ ∧ 0 < C₂ ∧ Constants C T (C⁻¹*δ/2) J Y M ∧
    ∃ K₀ : ℕ, ∀ᶠ κ : ℝ in 𝓝[>] 0, 0 < κ ∧
    ∀ {φ : ℝ → ℝ}, IsWeight φ → FiniteWeight φ → ∀ k W : ℕ, ∀ᶠ R : ℝ in atTop,
    ∀ (p : ℕ) [NeZero p], ∀ (z : Param p), Real.exp (z none) ∈ X →
    (∀ j, χ z j ∈ X) → ∀ (Q' : Set Physical), Q' ⊆ Q →
    ∀ {ι : Type*} [DecidableEq ι] (F : Modal.Trace ι) (G : Guide ι Q')
      (e : ℕ → ℕ) (n l : ℕ) (b L ε ω : ℝ),
      let H := wait φ a k R
      let S := short a R
      let o := outgoing S H e
      let A := steps a R H e
      let U := plane (actual F a R ω H e) n
      (∀ j, e j ≤ W) →
      F.base ≤ 1 → F.friction ω = 0 →
      ω ∈ Set.Icc (B⁻¹ * frequency a R l) (B * frequency a R l) →
      Trial F G a R b L C T (C⁻¹*δ/2) J M ε κ 1 S H o n →
      Native F G Z S H o (Profile.factors (factors z)) δ n →
      (∀ K ≥ K₀, K < l →
        ProductBound U 0 (min (mark A (4*(l-K))) n)
          (C₁ * Real.exp (C₁ * a⁻¹^K * H (l-1)))) ∧
      ∀ j : ℕ, ω/frequency a R j ≤ ρ₀ →
      l < j ∧
      (∀ (d : Fin 4) (s t : ℕ), t ≤ n → mark A (4*j+d.val) ≤ s →
        t ≤ mark A (4*j+d.val+1) → ProductBound U s t C₂) ∧
      ProductBound U (mark A (4*j)) n (C₂ * Real.exp (C₂ * frequency a R l *
        ∑' i : ℕ, S (j+i) / frequency a R (j+i))) := by
  intro a r
  have ha : 1 < a := D₀.choices.grows
  have hi := inv_pos.mpr (zero_lt_one.trans_le hB)
  have hr : r < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos hc.room.positive)
  obtain ⟨R₀,hlog⟩ := eventually_atTop.mp log_bound
  filter_upwards [hc.reference_constants (zero_lt_one.trans ha) hL] with Y hY
  filter_upwards [hY.2.2] with M hM
  have h := hM.1
  intro ρ₀ C₁ C₂
  obtain ⟨K₀,hK₀⟩ := eventually_atTop.mp (eventually_width ha
    (by norm_num : (1:ℝ)/2 < 1) hi hB h.pos zero_lt_one r)
  refine ⟨slowLimit_pos h.pos hi, pastConst_pos (mul_pos two_pos h.pos) _ _,
    oldConst_pos h.pos _ _,h,K₀,?_⟩
  filter_upwards [Sparse.fixed_budgets (a := a) h] with κ hb
  refine ⟨hb.1,?_⟩
  intro φ hφ hw k W
  filter_upwards [hb.2 (family hφ hw ha k) 1 zero_lt_one B r W,
    wait_schedule hφ hw ha k,eventually_ge_atTop R₀] with R h₁ h₂ hR
  intro p _ z hv hj Q' hq ι _ F G e n l b L ε ω H S o A U he hβ hγ hω ht hn
  let P₀ := reference F₀ Q' a z
  have hmatch : ∀ q : Q', ∀ i,
      markAt m₀ P 0 (Profile.factors (factors z) i) false q = P₀.outOrbit i q ∧
      markAt m₀ P 3 (Profile.factors (factors z) i) true q = P₀.inOrbit i q :=
    fun q i => hf.both P hL hv hj ⟨q.val,hq q.property⟩ i
  have hs := schedule h₂ (fun _ hx => hlog _ (hR.trans hx))
  have hW : (W:ℝ) ≤ √R := by
    simpa [S,StageWeight.short,frequency] using
      (show (W:ℝ) ≤ S 0 from (le_add_of_nonneg_right zero_le_one).trans h₁.wait)
  have heq : F.plane a R ω S H o n = U := by
    rw [Modal.Trace.plane,reduced_eq (h₂.clock hW he) hγ]
  have hlabel : Modal.Label a R F.base B B⁻¹ ω F.friction 1 l :=
    ⟨hβ,hB,hi,hω.1,hω.2,(inv_mul_le_iff₀ (zero_lt_one.trans_le hB)).mp hω.1,
      hγ.ge,by simp [hγ]⟩
  rw [← heq]
  constructor
  · intro K hK hl
    refine plane_bound (T := F.reduced a R ω S H o) (min_le_right _ n) ?_
    intro v w' _ hv' hw'
    exact ht.past h hs (allowed a R H he) h₁ (hK₀ K hK) hlabel hl
      (hw'.trans (min_le_left ..)) hv' (hw'.trans (min_le_right ..))
  intro j hρ
  refine ⟨old_index hs hi hlabel.lower hρ,?_,?_⟩
  · intro d s t ht' hlow hhigh
    exact hn.edge ht h hs h₁ hlabel hc.room.positive hY.1 hmatch hρ ht' hlow hhigh
  · exact ht.later_products h hs (allowed a R H he) h₁ hlabel
      (by norm_num : (1:ℝ)/2 < 1) (fun i => (ratio h₂ i).le) (Real.exp_pos _).le hr
      (hn.long hY.1 ht.step hmatch) (hY.2.1 _ hq p z hv hj) hρ le_rfl

end Damping.Transfer.Undamped
