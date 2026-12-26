module

public import Damping.LogWeights
public import Damping.PowersCriteria
public import Damping.Sparse
public import Damping.Statement

@[expose] public section

/-!
# Conditional consequences of the negative half of Theorem 1.1

The hypothesis `hblow` requires the negative theorem only for the
indicated weight, fixed before choosing orders and radii.
-/

noncomputable section

open Set MeasureTheory

namespace Damping.LogWeights

/-- Both smoothness and all the supercritical Gevrey memberships hold for
the very pair satisfying the single logarithmic weight estimate. -/
theorem common_string_data {σ : ℝ} (hlt : σ < 1/4) {u₀ v₀ : ℕ → ℝ}
    (hw : String.AllWeights (weight σ) u₀ v₀) :
    String.SmoothData u₀ ∧ String.SmoothData v₀ ∧
      ∀ s : ℝ, Powers.critical σ < s → String.Gevrey s u₀ ∧ String.Gevrey s v₀ := by
  have hsm := Sparse.smooth_of_data (fun _ hx => weight_nonneg (σ := σ) hx) hw
  refine ⟨fun q hq => (hsm q hq.le).1, fun q hq => (hsm q hq.le).2, ?_⟩
  intro s hs
  obtain ⟨h₀,h₁⟩ := supercritical_components hlt.le hw s hs 1 one_pos
  exact ⟨⟨1, one_pos, h₀⟩, ⟨1, one_pos, h₁⟩⟩

/-- A single pair, a single time, all supercritical orders and all radii. -/
theorem subcritical_all {δ σ : ℝ} (hδ : 0 < δ) (hσ : 0 ≤ σ) (hlt : σ < 1/4)
    (hblow : NegativeCase (Powers.power δ σ) (weight σ)) :
    ∃ (u₀ v₀ : ℕ → ℝ) (T : ℝ) (u v : ℝ → ℕ → ℝ),
      String.SmoothData u₀ ∧ String.SmoothData v₀ ∧
      (∀ s : ℝ, Powers.critical σ < s → ∀ r : ℝ, 0 < r →
        Summable (fun n : ℕ => Real.exp (2*r*(n : ℝ)^(1/s)) * (u₀ n)^2) ∧
        Summable (fun n : ℕ => Real.exp (2*r*(n : ℝ)^(1/s)) * (v₀ n)^2)) ∧
      String.Solves (Powers.power δ σ) (Ico 0 T) u₀ v₀ u v ∧
      String.SmoothRealization T u v ∧ String.Blowup T u v := by
  obtain ⟨u₀,v₀,T,u,v,hw,hs,hr,hb⟩ := hblow
    ⟨Powers.power_mono hδ.le hσ, fun _ hx => Powers.power_nonneg hδ.le σ hx,
      1/2, by norm_num, Powers.subcritical_quotient hδ.le hσ hlt⟩
    ⟨weight_mono hlt.le, fun _ hx => weight_nonneg hx⟩ (weight_dini hδ hσ hlt)
  obtain ⟨hu₀,hv₀,_⟩ := common_string_data hlt hw
  exact ⟨u₀,v₀,T,u,v,hu₀,hv₀,supercritical_components hlt.le hw,hs,hr,hb⟩

theorem subcritical_of_dichotomy {δ σ : ℝ} (hδ : 0 < δ) (hσ : 0 ≤ σ) (hlt : σ < 1/4)
    (hblow : NegativeCase (Powers.power δ σ) (weight σ)) :
    ∃ (u₀ v₀ : ℕ → ℝ) (T : ℝ) (u v : ℝ → ℕ → ℝ),
      String.SmoothData u₀ ∧ String.SmoothData v₀ ∧
      (∀ s : ℝ, Powers.critical σ < s → String.Gevrey s u₀ ∧ String.Gevrey s v₀) ∧
      String.Solves (Powers.power δ σ) (Ico 0 T) u₀ v₀ u v ∧
      String.SmoothRealization T u v ∧ String.Blowup T u v := by
  obtain ⟨u₀,v₀,T,u,v,hu,hv,hgev,hs,hr,hb⟩ := subcritical_all hδ hσ hlt hblow
  refine ⟨u₀,v₀,T,u,v,hu,hv,?_,hs,hr,hb⟩
  intro s hs
  obtain ⟨h₀,h₁⟩ := hgev s hs 1 one_pos
  exact ⟨⟨1, one_pos, h₀⟩, ⟨1, one_pos, h₁⟩⟩

theorem regular_damping (p : ℝ) : RegularDamping (damping p) :=
  ⟨(damping_monotone p).monotoneOn _, fun x _ => (damping_pos p x).le,
    3/4, by norm_num, damping_ratio_mono p⟩

/-- The damping tail with a logarithmic correction has its finite side
strictly above one half. -/
theorem log_damping_of_dichotomy {p : ℝ} (hp : 1/2 < p)
    (hblow : NegativeCase (damping p) (fun _ => 0)) :
    ∃ (u₀ v₀ : ℕ → ℝ) (T : ℝ) (u v : ℝ → ℕ → ℝ),
      String.SmoothData u₀ ∧ String.SmoothData v₀ ∧
      String.Solves (damping p) (Ico 0 T) u₀ v₀ u v ∧
      String.SmoothRealization T u v ∧ String.Blowup T u v := by
  have hi := (log_damping_iff ((damping_monotone p).monotoneOn _)
    (fun x _ => (damping_pos p x).le) (damping_eventuallyEq p)).mpr hp
  obtain ⟨u₀,v₀,T,u,v,hw,hs,hr,hb⟩ := hblow (regular_damping p)
    ⟨monotoneOn_const, fun _ _ => le_rfl⟩ hi
  have hsm := Sparse.smooth_of_data (φ := fun _ => 0) (fun _ _ => le_rfl) hw
  exact ⟨u₀,v₀,T,u,v,fun q hq => (hsm q hq.le).1,fun q hq => (hsm q hq.le).2,hs,hr,hb⟩

end Damping.LogWeights
