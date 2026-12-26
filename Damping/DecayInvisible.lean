module

public import Damping.Statement

@[expose] public section

/-!
# Restoring frequencies on which the data vanish

Raising inactive frequencies to one lets us use the uniform estimate
even if the measure space has a positive-measure set invisible in L².
The bound forces both components to vanish there on one common set of
full measure, so the original modal equations and decay bound follow.
-/

noncomputable section
open Set MeasureTheory Filter

namespace Damping

variable {Y E : Type*} [MeasurableSpace Y] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {ν : Measure Y} {ω : Y → ℝ} {γ m : ℝ → ℝ}
    {u₀ v₀ : Y → E} {u v : ℝ → Y → E}

def raised (ω : Y → ℝ) (y : Y) : ℝ := max 1 (ω y)

theorem Decay.restore
    (hd : Decay ν (raised ω) (γ ∘ raised ω) u₀ v₀ u v)
    (hs : Local.IsSolution ν (raised ω) (γ ∘ raised ω) m (Ici 0) 0 u₀ v₀ u v)
    (hz : ∀ᵐ y ∂ν, ω y < 1 → u₀ y = 0 ∧ v₀ y = 0) :
    Local.IsSolution ν ω (γ ∘ ω) m (Ici 0) 0 u₀ v₀ u v ∧
      Decay ν ω (γ ∘ ω) u₀ v₀ u v := by
  obtain ⟨C,hC,k,hk,hbound⟩ := hd
  have hvan : ∀ᵐ y ∂ν, (raised ω y = ω y) ∨
      (u₀ y = 0 ∧ v₀ y = 0 ∧ ∀ t ≥ 0, u t y = 0 ∧ v t y = 0) := by
    filter_upwards [hz,hbound] with y hy hb
    rcases le_or_gt 1 (ω y) with hr|hr
    · exact Or.inl (max_eq_right hr)
    obtain ⟨h₀,h₁⟩ := hy hr
    refine Or.inr ⟨h₀,h₁,?_⟩
    intro t ht
    have he := hb t ht
    have he' : ‖u t y‖ ^ 2 + ‖v t y‖ ^ 2 ≤ 0 := by
      simpa only [raised, max_eq_left hr.le, h₀, h₁, one_smul, norm_zero,
        zero_pow (by decide : (2:ℕ) ≠ 0), add_zero, mul_zero] using he
    exact ⟨norm_eq_zero.mp <| sq_eq_zero_iff.mp <|
      le_antisymm (by linarith [sq_nonneg ‖v t y‖]) (sq_nonneg _),
      norm_eq_zero.mp <| sq_eq_zero_iff.mp <|
      le_antisymm (by linarith [sq_nonneg ‖u t y‖]) (sq_nonneg _)⟩
  have hstrain (t : ℝ) (ht : 0 ≤ t) :
      Local.strain ν (raised ω) (u t) = Local.strain ν ω (u t) := by
    apply integral_congr_ae
    filter_upwards [hvan] with y hy
    rcases hy with hy|hy
    · rw [hy]
    · simp [(hy.2.2 t ht).1]
  refine ⟨⟨hs.start,?_,?_,?_⟩, ⟨C,hC,k,hk,?_⟩⟩
  · intro t ht
    have h := hs.domain t ht
    refine ⟨h.measU,h.measV,h.disp,h.weighted.congr ?_⟩
    filter_upwards [hvan] with y hy
    rcases hy with hy|hy
    · rw [hy]
    · simp [Local.density,(hy.2.2 t ht).1,(hy.2.2 t ht).2]
  · intro t ht
    apply (hs.cont t ht).congr'
    filter_upwards [self_mem_nhdsWithin] with s hst
    apply integral_congr_ae
    filter_upwards [hvan] with y hy
    rcases hy with hy|hy
    · rw [hy]
    · simp [Local.density,(hy.2.2 t ht).1,(hy.2.2 t ht).2,
        (hy.2.2 s hst).1,(hy.2.2 s hst).2]
  · filter_upwards [hs.modes,hvan] with y hy h
    refine ⟨hy.initialU,hy.initialV,hy.du,?_⟩
    intro t ht
    have hh := hy.dv t ht
    rw [hstrain t ht] at hh
    rcases h with h|h
    · simpa only [Function.comp_apply,h] using hh
    · simpa only [(h.2.2 t ht).1,(h.2.2 t ht).2,smul_zero] using hh
  · filter_upwards [hbound,hvan] with y hy h
    intro t ht
    rcases h with h|h
    · simpa only [Function.comp_apply,h] using hy t ht
    · simp [h.1,h.2.1,(h.2.2 t ht).1,(h.2.2 t ht).2]

end Damping
