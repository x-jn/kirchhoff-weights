module

public import Damping.FrictionObstruction
public import Damping.LogWeightsString

@[expose] public section

/-!
# The constant friction corollary for a prescribed positive mass

Only the negative conclusion for the single logarithmic weight and the
constant damping 1/(2√ε) is needed. The data chosen at that mass work for
all supercritical orders and radii. No assertion about weak continuations
is made.
-/

noncomputable section
open Set

namespace Damping.Friction

open Damping.String

variable {ε : ℝ}

theorem all_radii_of_weight {u₀ v₀ : ℕ → ℝ} (hw : AllWeights (LogWeights.weight 0) u₀ v₀) :
    AllRadii u₀ ∧ AllRadii v₀ := by
  have h (s : ℝ) (hs : 1 < s) := LogWeights.supercritical_components
    (σ := 0) (by norm_num) hw s (by simpa using hs)
  exact ⟨fun s hs r hr => (h s hs r hr).1,fun s hs r hr => (h s hs r hr).2⟩

/-- A counterexample in normalized time gives a smooth field and an
obstruction to every global strong solution with the same initial data. -/
theorem of_counterexample (he : 0 < ε)
    (h : Counterexample (fun _ => delta ε) (LogWeights.weight 0)) :
    ∃ (x y : StringSpace) (T : ℝ) (w : ℝ → ℝ → ℝ),
      Obstruction ε T x y w ∧ ¬ ∃ W, IsStrong ε (Ici 0) x y W := by
  obtain ⟨u₀,v₀,T,u,v,hw,hs,hr,hl⟩ := h
  obtain ⟨ha,hb⟩ := all_radii_of_weight hw
  obtain ⟨x,y,_,_,hxy⟩ := obstruction_of_normalized he hs ha hb hr hl
  exact ⟨x,y,_,_,hxy,hxy.no_global⟩

theorem of_negative_case (he : 0 < ε)
    (h : NegativeCase (fun _ => delta ε) (LogWeights.weight 0)) :
    ∃ (x y : StringSpace) (T : ℝ) (w : ℝ → ℝ → ℝ),
      Obstruction ε T x y w ∧ ¬ ∃ W, IsStrong ε (Ici 0) x y W := by
  have hg : Powers.power (delta ε) 0 = (fun _ => delta ε) := by
    funext t
    simp [Powers.power]
  rw [← hg] at h
  obtain ⟨u₀,v₀,T,u,v,_,_,hgev,hs,hr,hl⟩ :=
    LogWeights.subcritical_all (delta_pos he) le_rfl (by norm_num) h
  rw [hg] at hs
  have h₀ : Powers.critical 0 = 1 := by norm_num [Powers.critical]
  rw [h₀] at hgev
  obtain ⟨x,y,_,_,hxy⟩ := obstruction_of_normalized he hs
    (fun s h r hr => (hgev s h r hr).1) (fun s h r hr => (hgev s h r hr).2) hr hl
  exact ⟨x,y,_,_,hxy,hxy.no_global⟩

/-- The order of quantifiers in the strong-solution version of Ghisi and
Gobbino's question. The data and lifetime can depend on the prescribed ε. -/
theorem no_global_for_each
    (h : ∀ δ : ℝ, 0 < δ → NegativeCase (fun _ => δ) (LogWeights.weight 0)) :
    ∀ ε : ℝ, 0 < ε → ∃ x y : StringSpace,
      (∀ s : ℝ, 1 < s → ∀ r : ℝ, 0 < r → ExpDomain s r x ∧ ExpDomain s r y) ∧
      (∀ q : ℝ, 0 ≤ q → (∃ a, Kirchhoff.Dirichlet.Power q x a) ∧
        (∃ b, Kirchhoff.Dirichlet.Power q y b)) ∧
      (∃ T > 0, ∃ w : ℝ → ℝ → ℝ, Obstruction ε T x y w) ∧
      ¬ ∃ W, IsStrong ε (Ici 0) x y W := by
  intro ε he
  obtain ⟨x,y,T,w,hxy,hn⟩ := of_negative_case he (h (delta ε) (delta_pos he))
  exact ⟨x,y,hxy.exponential,hxy.smooth,⟨T,hxy.positive,w,hxy⟩,hn⟩

end Damping.Friction
