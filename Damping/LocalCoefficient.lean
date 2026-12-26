module

public import Damping.LocalLinear

@[expose] public section

/-!
# The scalar coefficient fixed point

Use the uniform metric on the closed set of Lipschitz paths with prescribed
initial value and lower bound. Outside the time interval the extension has
no effect on the hypotheses or the conclusion.
-/

noncomputable section
open Set Filter
open scoped NNReal Topology

namespace Damping.Local.Coefficient

variable {a b μ c₀ : ℝ} {k : ℝ≥0}

/-- The coefficient conditions in the time domain. -/
structure Admissible (a b μ c₀ : ℝ) (k : ℝ≥0) (c : ℝ → ℝ) : Prop where
  start : c a = c₀
  lower : ∀ s ∈ Icc a b, μ ≤ c s
  lip : LipschitzOnWith k c (Icc a b)

/-- The same set in the Banach space of continuous functions. -/
def paths (hab : a ≤ b) (μ c₀ : ℝ) (k : ℝ≥0) : Set C(Icc a b, ℝ) :=
  {f | f ⟨a, le_rfl, hab⟩ = c₀ ∧ (∀ s, μ ≤ f s) ∧
    ∀ s t, dist (f s) (f t) ≤ (k : ℝ) * dist s t}

theorem closed (hab : a ≤ b) : IsClosed (paths hab μ c₀ k) := by
  unfold paths
  simp only [ofPred_and, ofPred_forall]
  refine (isClosed_eq (continuous_eval_const _) continuous_const).inter
    ((isClosed_iInter fun s => isClosed_le continuous_const (continuous_eval_const s)).inter ?_)
  exact isClosed_iInter fun s => isClosed_iInter fun t =>
    isClosed_le ((continuous_eval_const s).dist (continuous_eval_const t)) continuous_const

def extend (f : C(Icc a b, ℝ)) : ℝ → ℝ :=
  fun s => if h : s ∈ Icc a b then f ⟨s, h⟩ else 0

theorem extend_apply (f : C(Icc a b, ℝ)) (s : ℝ) (hs : s ∈ Icc a b) :
    extend f s = f ⟨s, hs⟩ := dite_eq_left hs

theorem admissible {hab : a ≤ b} {f : C(Icc a b, ℝ)}
    (hf : f ∈ paths hab μ c₀ k) : Admissible a b μ c₀ k (extend f) := by
  refine ⟨(extend_apply f a ⟨le_rfl, hab⟩).trans hf.1, ?_, LipschitzOnWith.of_dist_le_mul ?_⟩
  · intro s hs
    rw [extend_apply f s hs]
    exact hf.2.1 _
  · intro s hs t ht
    rw [extend_apply f s hs, extend_apply f t ht]
    exact hf.2.2 _ _

/-- A uniform contraction on the complete set of admissible coefficient paths
has a fixed point over the whole interval, endpoints included. -/
theorem fixed (hab : a ≤ b) (h₀ : μ ≤ c₀)
    (Ψ : ∀ c : ℝ → ℝ, Admissible a b μ c₀ k c → ℝ → ℝ)
    (hself : ∀ c h, Admissible a b μ c₀ k (Ψ c h))
    (hcontract : ∀ c hc d hd D, 0 ≤ D →
      (∀ s ∈ Icc a b, |c s - d s| ≤ D) →
      ∀ s ∈ Icc a b, |Ψ c hc s - Ψ d hd s| ≤ D / 2) :
    ∃ c : ℝ → ℝ, ∃ hc : Admissible a b μ c₀ k c, EqOn c (Ψ c hc) (Icc a b) := by
  let P := paths hab μ c₀ k
  let : CompleteSpace P := (closed hab (μ := μ) (c₀ := c₀) (k := k)).completeSpace_coe
  let : Nonempty P := by
    refine ⟨⟨ContinuousMap.const _ c₀, rfl, fun _ => h₀, fun s t => ?_⟩⟩
    simp only [ContinuousMap.const_apply, dist_self]
    positivity
  let F (f : P) := Ψ (extend f.val) (admissible f.property)
  have hF (f : P) : Admissible a b μ c₀ k (F f) := hself _ _
  let G (f : P) : P :=
    ⟨⟨fun t => F f t, continuousOn_iff_continuous_domRestrict.mp (hF f).lip.continuousOn⟩,
      (hF f).start, fun t => (hF f).lower _ t.property,
      fun s t => (hF f).lip.dist_le_mul _ s.property _ t.property⟩
  have hG : ContractingWith (1 / 2 : ℝ≥0) G := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul ?_⟩
    intro f g
    rw [Subtype.dist_eq, ContinuousMap.dist_le (by positivity)]
    intro t
    change dist (F f t) (F g t) ≤ _ * dist f g
    rw [Real.dist_eq]
    have hfg (s : ℝ) (hs : s ∈ Icc a b) :
        |extend f.val s - extend g.val s| ≤ dist f g := by
      rw [extend_apply f.val s hs, extend_apply g.val s hs, ← Real.dist_eq]
      exact ContinuousMap.dist_apply_le_dist (f := f.val) (g := g.val) ⟨s, hs⟩
    apply (hcontract _ (admissible f.property) _ (admissible g.property)
      _ dist_nonneg hfg _ t.property).trans
    norm_num
    exact le_of_eq (by ring)
  let f := hG.fixedPoint G
  have hf : G f = f := hG.fixedPoint_isFixedPt
  refine ⟨extend f.val, admissible f.property, ?_⟩
  intro t ht
  rw [extend_apply f.val t ht]
  exact congrArg (fun g : P => g.val ⟨t, ht⟩) hf.symm

end Damping.Local.Coefficient
