module

public import Unified.StageLossNew
public import Unified.ForecastPhysical

@[expose] public section

/-!
# Damping bounds for the actual labels

The same test on γ is used at every stage. No continuity of γ is
needed, either within one generation or across generations.
-/

noncomputable section
namespace Kirchhoff.Unified.Stage.Loss

open Damping.Waits Cascade Finset Real

variable {a R U α β : ℝ} {V S H : ℕ → ℝ} {K M : ℕ}
    {ω : Label → ℝ} {γ : ℝ → ℝ} {i : Label}

theorem generation_le (hi : introEdge i ≤ M) : i.1 ≤ M/4 + 1 := by
  obtain ⟨l,d⟩ := i
  cases d <;> simp only [introEdge] at hi ⊢ <;> omega

structure Parameters (β : ℝ) (V : ℕ → ℝ) (ω : Label → ℝ) (γ : ℝ → ℝ) (M : ℕ) : Prop where
  bound : β ≤ 1
  pos : ∀ i, introEdge i ≤ M → 0 < ω i
  nonneg : ∀ i, introEdge i ≤ M → 0 ≤ γ (ω i)
  upper : ∀ i, introEdge i ≤ M → 1+γ (ω i) ≤ V i.1

variable {b : Forecast.Scale Label}

theorem physical_rates (h : Ready a R α V S H K) (hf : Parameters β V ω γ M)
    (hb : b = Forecast.physical β (freq R a (M/4)) b.old ω γ) (i : Label) (hi : introEdge i ≤ M) :
    0 ≤ b.d i ∧ b.d i ≤ V i.1 / freq R a (M/4) := by
  rw [hb, Forecast.physical_d β _ γ (hf.pos i hi)]
  have hq := (freq_pos h.rpos h.apos (M/4)).le
  exact ⟨div_nonneg (mul_nonneg (sqrt_nonneg _) (hf.nonneg i hi)) hq,
    div_le_div_of_nonneg_right (scaled_damping_le hf.bound (hf.nonneg i hi) (hf.upper i hi)) hq⟩

theorem New.rates (x : New M) (h : Ready a R α V S H K)
    (hf : Parameters β V ω γ M)
    (hb : x.b = Forecast.physical β (freq R a (M/4)) x.b.old ω γ)
    (hI : ∀ i ∈ x.b.old, introEdge i ≤ M) (hJ : ∀ i ∈ x.J, introEdge i ≤ M) (hU : a ≤ 6*U) :
    x.Rates a R (err V R a (M/4)) U := by
  have hq := (freq_pos h.rpos h.apos (M/4)).le
  constructor
  · intro i hi
    have hn : introEdge i ≤ M :=
      (mem_union.mp hi).elim (fun hi => ((mem_active_iff ..).mp hi).1) (hI i)
    have hu := ((h.Umono (generation_le hn)).trans (h.step _)).trans
      (mul_le_mul_of_nonneg_right hU (zero_le_one.trans (h.one _)))
    obtain ⟨hp,hd⟩ := physical_rates h hf hb i hn
    exact ⟨hp,hd.trans ((div_le_div_of_nonneg_right hu hq).trans_eq
      (by rw [err,div_mul_eq_mul_div,mul_comm (V (M/4))]))⟩
  · intro i hi
    obtain ⟨hp,hd⟩ := physical_rates h hf hb i (hJ i hi)
    exact ⟨hp,hd.trans ((div_le_div_of_nonneg_right (h.U_le_freq _) hq).trans_eq
      (div_eq_inv_mul ..))⟩

end Kirchhoff.Unified.Stage.Loss
