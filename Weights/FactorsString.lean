module

public import Weights.FactorsSchedule
public import Weights.WaitData

@[expose] public section

/-!
# The common preparation threshold at the positive sine frequencies

The offset and the rounded embedding are independent of the weight
parameters Θ and q. Only the three initial labels F₀, G₀ and F₁ are
exempt from the estimate on the sine coefficients.
-/

noncomputable section
namespace Kirchhoff.Weights.Coupled

open Cascade Cascade.Factors Cascade.PassiveRoute Filter Set Topology

variable {p K : ℕ} [NeZero p] {a f g lo hi : ℝ} {φ : ℝ → ℝ}
  {σ : Type*} {F : Family σ} {z : Param p}

theorem Chosen.rounded_schedule (H : Chosen F a f g lo hi K z)
    (hw : IsWeight φ) (hf : FiniteWeight φ) :
    ∃ k : ℕ, 1 ≤ k ∧
      Tendsto (fun R => StageWeight.budget a R (wait φ a k R)) atTop (𝓝 0) ∧
      Tendsto (fun R => StageWeight.total a R (wait φ a k R)) atTop (𝓝 0) ∧
      ∀ᶠ N : ℕ in atTop,
        let A := Ω a f g (factors z)
        StageWeight.Waits a N (wait φ a k N) ∧
        ∃ e : Label ↪ ℕ, (∀ i, e i = Frequencies.index N A i) ∧
          (∀ i, freq (e i) = (Frequencies.ω N A i : ℝ)) ∧
          (∀ j d, freq (e (j+1,d)) ≤ scale N a (j+k)) ∧
          ∀ (u v : ℝ → ℝ) (C μ : ℝ), 0 < μ →
            (∀ n, n ∉ range e → coeff u n = 0 ∧ coeff v n = 0) →
            (∀ i : Label, 0 < i.1 → i ≠ (1,.F) →
              |coeff u (e i)| + |coeff v (e i)| ≤
                C * Real.exp (-μ * wait φ a k N (i.1-1))) →
            AllData φ u v := by
  obtain ⟨k,hk,hb,ht,h⟩ := schedule (F := F) hw hf H.grows f g lo hi
  have hn : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  refine ⟨k,hk,hb,ht,?_⟩
  filter_upwards [H.admissible, hn.eventually (h p K z H (1/2) (by norm_num))]
    with N hN hs
  intro A
  let e := hN.embedding
  have hc (j : ℕ) (d : Letter) : freq (e (j+1,d)) ≤ scale N a (j+k) := by
    rw [show e = hN.embedding from rfl,hN.freq_embedding]
    exact (hs.2.2 j d _ (hN.rounding _)).2.1
  refine ⟨hs.1,e,fun _ => rfl,hN.freq_embedding,hc,?_⟩
  intro u v C μ hμ ho he
  apply allData_of_prepared (R := N) (a := a) (k := k) (C := C) hw hf hμ
  filter_upwards [eventually_gt_atTop (e (0,.F)), eventually_gt_atTop (e (0,.G)),
    eventually_gt_atTop (e (1,.F))] with n hF hG hF'
  by_cases hm : n ∈ range e
  · obtain ⟨⟨j,d⟩,rfl⟩ := hm
    cases j
    · cases d
      · exact (lt_irrefl _ hF).elim
      · exact (lt_irrefl _ hG).elim
    · rename_i j
      have hn' : (j+1,d) ≠ (1,.F) := fun h' => (lt_irrefl _) (h' ▸ hF')
      exact .inr ⟨j,hc j d,he (j+1,d) (Nat.succ_pos _) hn'⟩
  · exact .inl (ho n hm)

end Kirchhoff.Weights.Coupled
