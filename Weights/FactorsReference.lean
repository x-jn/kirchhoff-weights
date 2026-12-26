module

public import Weights.FactorsMean
public import Weights.OldModel

@[expose] public section

/-!
# The old-mode reference from the actual long returns

One constant works on the compact physical neighborhood for every
period and every correlated choice of factors in the chart. The incoming
period at the end of generation j is read in generation-j time.
-/

noncomputable section
namespace Kirchhoff.Weights.Coupled

open Slow Slow.Chain Slow.Chain.Pattern Cascade Certificate.Symbolic
open Cascade.Factors Cascade.MarkTemplates Filter Topology Modal Modal.Mark
open Set Metric Homogeneous Gevrey.Averaging
open scoped NNReal

variable {w : AllRows} {ε : ℝ} {D : Paired w ε} {M : Marks w ε D.endpoints}
  {Q : Set Physical} {X : Set ℝ} {F : (M.B 0).Family}
  {p : ℕ} [NeZero p] {z : Param p}

/-- The undilated orbit and both physical speeds. -/
def reference {b : Return} (F : b.Family) (Q : Set Physical) (a : ℝ) (z : Param p) :
    Old.Reference Q where
  orbit q := common F q.val (Real.exp (z none))
  outgoing j := χ z j
  incoming j := a * χ z (j+1)

theorem compact_admissible {A : Type*} [TopologicalSpace A] {S : Set A}
    {f : A → ℝ} (hS : IsCompact S) (hc : ContinuousOn f S) (hp : ∀ x ∈ S, 0 < f x) :
    ∀ᶠ C : ℝ in atTop, ∀ x ∈ S, Admissible C (f x) := by
  obtain ⟨B,hB⟩ := hS.exists_bound_of_continuousOn hc
  obtain ⟨U,hU⟩ := hS.exists_bound_of_continuousOn (hc.inv₀ fun x hx => (hp x hx).ne')
  filter_upwards [eventually_ge_atTop B, eventually_ge_atTop U] with C h1 h2 x hx
  have hl : (f x)⁻¹ ≤ C := (le_abs_self _).trans ((hU x hx).trans h2)
  exact ⟨(inv_anti₀ (inv_pos.mpr (hp x hx)) hl).trans_eq (inv_inv _),
    (le_abs_self _).trans ((hB x hx).trans h1)⟩

theorem LongFamily.regular (H : LongFamily M F Q X) {a : ℝ} (ha : 0 < a) :
    ∀ᶠ C : ℝ in atTop, ∀ (p : ℕ) [NeZero p], ∀ z : Param p, Real.exp (z none) ∈ X →
      (∀ j, χ z j ∈ X) → (reference F Q a z).Regular C := by
  let S := (fun w : Physical × ℝ => longData w.1 w.2) '' (Q ×ˢ X)
  have hs : IsCompact S := (H.compact.prod H.compact_factors).image continuous_longData
  have hS (x : Data₂) (hx : x ∈ S) : x ∈ F.base ∧ 0 < period F x ∧ 0 < x.1.1 := by
    obtain ⟨⟨q,v⟩,⟨hq,hv⟩,rfl⟩ := hx
    have hh := H.scale q hq v hv 1 (mem_of_mem_nhds H.factors)
    exact ⟨hh.1,hh.2.1,(H.positive q hq).1⟩
  have hl : LocallyLipschitzOn S (period F) := by
    intro x hx
    have hd : ContDiffAt ℝ 1 (period F) x := (F.contDiffAt_period (hS x hx).1).of_le (by simp)
    obtain ⟨C,t,ht,hC⟩ := hd.exists_lipschitzOnWith
    exact ⟨C,t,mem_nhdsWithin_of_mem_nhds ht,hC⟩
  obtain ⟨L,hL⟩ := hl.exists_lipschitzOnWith_of_compact hs
  have ht := compact_admissible hs hl.continuousOn (fun x hx => (hS x hx).2.1)
  have hc : ContinuousOn (fun t : Data₂ × ℝ => (orbit F t.1).curve t.2)
      (S ×ˢ Icc (0:ℝ) 1) :=
    fun t hh => (smooth F (u := t) (hS _ hh.1).1).continuousAt.continuousWithinAt
  have hpos (t : Data₂ × ℝ) (hh : t ∈ S ×ˢ Icc (0:ℝ) 1) :
      0 < (orbit F t.1).curve t.2 :=
    profile_pos (hS _ hh.1).2.2 t.1.2 (state F t.1) (period F t.1 * t.2)
  have hb := compact_admissible (hs.prod isCompact_Icc) hc hpos
  have ho := compact_admissible H.compact_factors continuous_id.continuousOn H.pos
  have hi := compact_admissible H.compact_factors (continuous_const.mul continuous_id).continuousOn
    (fun d hd => mul_pos ha (H.pos _ hd))
  obtain ⟨D,_,hD⟩ := H.lipschitz
  filter_upwards [ht,hb,ho,hi,eventually_ge_atTop (L:ℝ),eventually_ge_atTop D]
    with C ht' hb' ho' hi' hL' hD' p hp z hv hj
  let v := Real.exp (z none)
  have hm (q : Q) : longData q.val v ∈ S := ⟨(q.val,v),⟨q.property,hv⟩,rfl⟩
  refine ⟨?_,?_,fun j => ho' _ (hj j),fun j => hi' _ (hj (j+1))⟩
  · intro q
    exact ⟨ht' _ (hm q),continuous_curve F (hS _ (hm q)).1,
      fun u hu => hb' (_,u) ⟨hm q,hu⟩⟩
  · intro q q'
    have hdist : dist (longData q.val v) (longData q'.val v) = dist q q' := by
      simp [longData, Prod.dist_eq]
      rfl
    have htime := hL.dist_le_mul _ (hm q) _ (hm q')
    rw [Real.dist_eq,hdist] at htime
    refine ⟨htime.trans (mul_le_mul_of_nonneg_right hL' dist_nonneg), ?_⟩
    intro u hu
    exact ((hD v hv _ q.property _ q'.property).1 u hu).trans
      (mul_le_mul_of_nonneg_right hD' dist_nonneg)

end Kirchhoff.Weights.Coupled
