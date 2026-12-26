module

public import Weights.GlobalLimitPropagation

@[expose] public section

/-!
# The singular statement in the graph topology

This specializes the graph interpretation in Kirchhoff.PDE.Topology to
the all-weights problem. The same solution and initial pair serve for all
powers, energy conservation, maximality and the global obstruction.
-/

noncomputable section
namespace Kirchhoff.Weights

open Set Filter MeasureTheory Dirichlet
open scoped Topology

private theorem powers_path {w : ℝ → ℝ → ℝ} {T : ℝ}
    (h : ∀ t ∈ Ico 0 T, ∀ q : ℝ, 0 ≤ q → InDomain q (w t)) :
    ∃ W : ℝ → ℝ → H, ∀ t ∈ Ico 0 T, PowerFamily (w t) (W t) := by
  have h' (t : ℝ) : ∃ P : ℝ → H, t ∈ Ico 0 T → PowerFamily (w t) P := by
    by_cases ht : t ∈ Ico 0 T
    · obtain ⟨P,hP⟩ := (exists_powerFamily_iff (f := w t)).mpr fun k => h t ht k (Nat.cast_nonneg _)
      exact ⟨P,fun _ => hP⟩
    · exact ⟨0,fun hs => (ht hs).elim⟩
  exact Classical.skolem.mp h'

/-- All norms and the strong graph trace in this version refer to real
L² vectors obtained by applying actual Dirichlet powers. -/
theorem breakdown_iff_physical {φ : ℝ → ℝ} :
    Breakdown φ ↔
      ∃ (T : ℝ) (f g : ℝ → ℝ) (u : ℝ → ℝ → ℝ) (U V : ℝ → ℝ → H),
        0 < T ∧ AllData φ f g ∧ SmoothSolution u T f g ∧
        PowerFamily f (U 0) ∧ PowerFamily g (V 0) ∧
        (∀ t ∈ Ico 0 T, PowerFamily (u t) (U t) ∧ PowerFamily (velocity u t) (V t)) ∧
        (∀ t ∈ Ico 0 T, AllData φ (u t) (velocity u t)) ∧
        (∀ t ∈ Ico 0 T, energy (U t) (V t) = energy (U 0) (V 0)) ∧
        ¬ HasGraphTrace T U V ∧
        (∀ σ : ℝ, 0 < σ →
          Tendsto (fun t => ‖U t (1/2 + σ)‖ ^ 2 + ‖V t σ‖ ^ 2) (𝓝[<] T) atTop) ∧
        IsGreatest (smoothLifespans f g) T ∧ ¬ GlobalString f g := by
  constructor
  · rintro ⟨T,f,g,u,hT,hd,hu,hm,he,hn,hb⟩
    have hz : (0:ℝ) ∈ Ico 0 T := ⟨le_rfl,hT⟩
    obtain ⟨U,hU⟩ := powers_path (w := u) fun t ht q hq => (hm t ht q hq).1
    obtain ⟨V,hV⟩ := powers_path (w := velocity u) fun t ht q hq => (hm t ht q hq).2
    have hp (t : ℝ) (ht : t ∈ Ico 0 T) :
        PowerFamily (u t) (U t) ∧ PowerFamily (velocity u t) (V t) :=
      ⟨hU t ht,hV t ht⟩
    refine ⟨T,f,g,u,U,V,hT,hd,hu,⟨(hU 0 hz).1.trans ?_,(hU 0 hz).2⟩,
      ⟨(hV 0 hz).1.trans ?_,(hV 0 hz).2⟩,hp,fun _ ht => hd.propagate hu ht,?_,
      (noStrongTrace_iff_noGraphTrace hT hp).mp hn,
      fun σ hσ => (divergence_iff hT hp hσ).mp (hb σ hσ),
      hu.isGreatest_lifespan hT hn,no_global_of_noStrongTrace hT hu (hm 0 hz) hn⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      exact (hu.initial x (Ioo_subset_Icc_self hx)).1
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      exact (hu.initial x (Ioo_subset_Icc_self hx)).2
    · intro t ht
      rw [← doubledEnergy_eq hu ht (hU t ht) (hV t ht),
        ← doubledEnergy_eq hu hz (hU 0 hz) (hV 0 hz),he t ht]
  rintro ⟨T,f,g,u,U,V,hT,hd,hu,_,_,hp,_,_,hn,hb,_⟩
  exact ⟨T,f,g,u,hT,hd,hu,
    fun t ht _ hq => ⟨(hp t ht).1.inDomain hq,(hp t ht).2.inDomain hq⟩,
    fun _ ht => hu.conserved ht,(noStrongTrace_iff_noGraphTrace hT hp).mpr hn,
    fun σ hσ => (divergence_iff hT hp hσ).mpr (hb σ hσ)⟩

end Kirchhoff.Weights

