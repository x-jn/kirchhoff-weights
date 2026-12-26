module

public import Weights.SlowFrames

@[expose] public section

/-!
# Factoring the detuning out of the second row

The bottom row is (δc,1+δd), with c and d defined even at zero. The
composition below is an exact equality, including the terms of order δ².
-/

noncomputable section

namespace Kirchhoff.Weights.WordTransfer

open Hyperbolic Filter
open scoped Topology

abbrev Entries := Plane × Plane

def act (δ : ℝ) (p : Entries) (u : Plane) : Plane :=
  (u.1 * p.1.1 + u.2 * p.1.2, u.1 * (δ * p.2.1) + u.2 * (1 + δ * p.2.2))

def unitEntries : Entries := ((1,0),(0,0))

def combine (δ : ℝ) (p r : Entries) : Entries :=
  ((p.1.1 * r.1.1 + p.1.2 * (δ * r.2.1),
    p.1.1 * r.1.2 + p.1.2 * (1 + δ * r.2.2)),
   (p.2.1 * r.1.1 + (1 + δ * p.2.2) * r.2.1,
    p.2.1 * r.1.2 + p.2.2 + r.2.2 + δ * p.2.2 * r.2.2))

@[simp] theorem act_unit (δ : ℝ) : act δ unitEntries = id := by
  funext u
  simp [act, unitEntries]

theorem act_combine (δ : ℝ) (p r : Entries) :
    act δ (combine δ p r) = act δ p ∘ act δ r := by
  funext u
  ext <;> simp only [act, combine, Function.comp_apply] <;> ring

theorem act_of_columns {δ : ℝ} {p : Entries} {T : End} (hT : Area T)
    (h₁ : T e₁ = (p.1.1, δ*p.2.1)) (h₂ : T e₂ = (p.1.2, 1+δ*p.2.2)) :
    act δ p = T := by
  funext u
  rw [hT.expansion u, h₁, h₂]
  rfl

theorem det_identity {δ : ℝ} {p : Entries} (h : Area (act δ p)) :
    tr (act δ p) - 2 = δ * (p.1.2 * p.2.1 + (1-p.1.1) * p.2.2) := by
  have he := h e₁ e₂
  rw [wedge_basis] at he
  simp [tr, act, e₁, e₂, wedge] at he ⊢
  linear_combination he

/-- Strict inequalities that persist uniformly on the finite word boxes. -/
def GoodEntries (δ : ℝ) (p : Entries) : Prop :=
  0 < p.1.1 ∧ 0 < p.1.2 ∧ 0 < p.2.1 ∧ 0 < 1 + δ * p.2.2 ∧
  0 < p.1.2 * p.2.1 + (1-p.1.1) * p.2.2

def BaseEntries (p : Entries) (C D : ℝ) : Prop :=
  p.1.1 = 1 ∧ p.1.2 = -C ∧ p.2.1 = D

theorem BaseEntries.combine {p r : Entries} {C D c d : ℝ}
    (hp : BaseEntries p C D) (hr : BaseEntries r c d) :
    BaseEntries (combine 0 p r) (c+C) (d+D) := by
  simp [BaseEntries, WordTransfer.combine, hp.1, hp.2.1, hp.2.2, hr.1, hr.2.1, hr.2.2]
  constructor <;> ring

theorem BaseEntries.good {p : Entries} {C D : ℝ} (hp : BaseEntries p C D)
    (hc : C < 0) (hd : 0 < D) : GoodEntries 0 p := by
  simp [GoodEntries, hp.1, hp.2.1, hp.2.2, hc, hd, mul_neg_of_neg_of_pos hc hd]

theorem GoodEntries.positive {δ : ℝ} {p : Entries} (hp : GoodEntries δ p)
    (h : Area (act δ p)) (he : 0 < δ) : Positive (act δ p) := by
  obtain ⟨ha,hb,hc,hd,_⟩ := hp
  refine ⟨h, ?_, ?_, ?_, ?_⟩ <;> simp [act, e₁, e₂, ha, hb, hd, mul_pos he hc]

theorem GoodEntries.elliptic {δ : ℝ} {p : Entries} (hp : GoodEntries δ p)
    (h : Area (act δ p)) (he : δ < 0) : 0 < tr (act δ p) ∧ tr (act δ p) < 2 := by
  obtain ⟨ha,_,_,hd,hr⟩ := hp
  refine ⟨?_, sub_neg.mp ?_⟩
  · simpa [tr, act, e₁, e₂] using add_pos ha hd
  · rw [det_identity h]
    exact mul_neg_of_neg_of_pos he hr

theorem GoodEntries.eventually {X : Type*} [TopologicalSpace X] {x : X}
    {δ : X → ℝ} {p : X → Entries} (hp : GoodEntries (δ x) (p x))
    (hδ : ContinuousAt δ x) (hc : ContinuousAt p x) :
    ∀ᶠ y in 𝓝 x, GoodEntries (δ y) (p y) := by
  have h₁ := hc.fst.fst
  have h₂ := hc.fst.snd
  have h₃ := hc.snd.fst
  have h₄ := hc.snd.snd
  have h₅ : ContinuousAt (fun y => 1 + δ y * (p y).2.2) x :=
    continuousAt_const.add (hδ.mul h₄)
  have h₆ : ContinuousAt (fun y => (p y).1.2 * (p y).2.1 +
      (1-(p y).1.1) * (p y).2.2) x :=
    (h₂.mul h₃).add ((continuousAt_const.sub h₁).mul h₄)
  obtain ⟨ha,hb,hd,he,hr⟩ := hp
  exact (h₁.eventually (lt_mem_nhds ha)).and <|
    (h₂.eventually (lt_mem_nhds hb)).and <|
    (h₃.eventually (lt_mem_nhds hd)).and <|
    (h₅.eventually (lt_mem_nhds he)).and (h₆.eventually (lt_mem_nhds hr))

def product (δ : ℝ) (f : ℕ → Entries) : ℕ → Entries
  | 0 => unitEntries
  | n+1 => combine δ (f n) (product δ f n)

theorem product_base {f : ℕ → Entries} {C D : ℕ → ℝ} {n : ℕ}
    (h : ∀ i < n, BaseEntries (f i) (C i) (D i)) :
    BaseEntries (product 0 f n) (∑ i ∈ Finset.range n, C i) (∑ i ∈ Finset.range n, D i) := by
  induction n with
  | zero => simp [product, BaseEntries, unitEntries]
  | succ n ih =>
    rw [product, Finset.sum_range_succ, Finset.sum_range_succ]
    exact (h n n.lt_succ_self).combine (ih fun i hi => h _ (Nat.lt_succ_of_lt hi))

theorem continuousAt_product {X : Type*} [TopologicalSpace X] {x : X} {δ : X → ℝ}
    {f : X → ℕ → Entries} {n : ℕ} (hδ : ContinuousAt δ x)
    (hf : ∀ i < n, ContinuousAt (fun y => f y i) x) :
    ContinuousAt (fun y => product (δ y) (f y) n) x := by
  induction n with
  | zero => exact continuousAt_const
  | succ n ih =>
    have hp := ih (fun i hi => hf i (Nat.lt_succ_of_lt hi))
    have hn := hf n n.lt_succ_self
    simp only [product, combine]
    fun_prop

end Kirchhoff.Weights.WordTransfer
