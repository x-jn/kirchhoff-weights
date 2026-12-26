module

public import Kirchhoff.Gevrey.ScaleTraceData
public import Kirchhoff.Gevrey.ShiftComparePreserve

@[expose] public section

/-!
# Which logarithmic orders occur for one and the same solution?

For each of the three kinds of state, the endpoint of the interval of
orders is attained for some radius but fails for sufficiently large
radii. Membership at every radius is preserved between any two
preterminal times. No assertion of equality of the initial and weak
terminal radii is needed.
-/

noncomputable section
namespace Kirchhoff.Gevrey.Scale

open Set

def ExactOrder (p : ℝ) (f g : ℝ → ℝ) : Prop :=
  ∀ q : ℝ,
    ((∃ r : ℝ, 0 < r ∧ PhiData q r f g) ↔ p ≤ q) ∧
    ((∀ r : ℝ, 0 < r → PhiData q r f g) ↔ p < q)

def ExactBreakdown (p β E : ℝ) : Prop :=
  ∃ (T : ℝ) (u₀ u₁ : ℝ → ℝ) (u : ℝ → ℝ → ℝ)
    (h : SmoothBreakdown T u₀ u₁ u) (f g : ℝ → ℝ),
    FixedTerminal.Profile β E T u f g h.smooth.energy_domains ∧
    LogRate p T u ∧
    (∀ s : ℝ, 1 < s → ∀ r : ℝ, 0 < r → GevreyData s r u₀ u₁ ∧
      (∀ t ∈ Ico 0 T, GevreyData s r (u t) (velocity u t)) ∧ GevreyData s r f g) ∧
    ExactOrder p u₀ u₁ ∧ (∀ t ∈ Ico 0 T, ExactOrder p (u t) (velocity u t)) ∧
    ExactOrder p f g ∧
    (∀ t ∈ Ico 0 T, ∀ W : ℕ → ℝ, (∀ n, 0 ≤ W n) →
      (WeightedData W (u t) (velocity u t) ↔ WeightedData W u₀ u₁))

variable {p β E : ℝ}

theorem WithTrace.exact_order (h : WithTrace p β E) : ExactBreakdown p β E := by
  obtain ⟨T,u₀,u₁,u,hs,f,g,hf,hg,_,ht,⟨r,hr,h₀,h₁,h₂⟩,R,hR,hb⟩ := h
  obtain ⟨b₀,b₁,b₂⟩ := hb R le_rfl
  exact ⟨T,u₀,u₁,u,hs,f,g,hf,ht,hg,order_iff h₀ hr hR b₀,
    fun t h => order_iff (h₁ t h) hr hR (b₁ t h),order_iff h₂ hr hR b₂,
    fun _ h _ hw => weighted_iff hs.smooth h hw⟩

theorem ExactOrder.unique {f g : ℝ → ℝ} {q : ℝ}
    (hp : ExactOrder p f g) (hq : ExactOrder q f g) : p = q := by
  apply le_antisymm
  · exact (hp q).1.mp ((hq q).1.mpr le_rfl)
  · exact (hq p).1.mp ((hp p).1.mpr le_rfl)

#print axioms WithTrace.exact_order
#print axioms ExactOrder.unique

end Kirchhoff.Gevrey.Scale
