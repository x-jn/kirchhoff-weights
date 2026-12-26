module

public import Weights.PhaseCertified
public import Weights.PhaseString

@[expose] public section

/-!
# The normalized Dirichlet string after finite correction

A single finite result gives both the damped trajectory and the
zero-damping specialization, using precisely the original class of
monotone weights in each case.
-/

noncomputable section
namespace Kirchhoff.Weights.Phase.Atomic

open Damping Damping.Clusters
variable {γ φ : ℝ → ℝ}

theorem FiniteSteps.sparse (h : FiniteSteps γ φ)
    (hγ : RegularDamping γ) (hφ : Weight φ) (hfin : Converges γ φ) :
    ∃ Q : Damping.Terminal.Approximation (1/2000) (1001/2000) γ, Q.SparseBound φ := by
  obtain ⟨s,hs⟩ := Certified.exists_available hγ hφ hfin
  obtain ⟨μ,hμ,K,p,hp,z,hz,d,T,hd,hT,hb⟩ := h.scalar s hs
  exact scalar_string hγ (by norm_num) (by norm_num) (by positivity) hμ hd hT s.cap
    s.offset s.shift s.schedule s.windows hz.chosen hb

theorem FiniteSteps.strong (h : FiniteSteps γ φ)
    (hγ : RegularDamping γ) (hφ : Weight φ) (hfin : Converges γ φ) :
    ∃ Q : Damping.Terminal.Approximation (1/2000) (1001/2000) γ,
      ∃ S : Q.Trajectory, S.StrongConclusion φ := by
  obtain ⟨Q,hQ⟩ := h.sparse hγ hφ hfin
  exact ⟨Q,Q.strong hγ hφ hfin hQ⟩

theorem FiniteSteps.counterexample (h : FiniteSteps γ φ)
    (hγ : RegularDamping γ) (hφ : Weight φ) (hfin : Converges γ φ) :
    Damping.String.Counterexample γ φ ∧ Damping.String.PhysicalBreakdown γ φ := by
  obtain ⟨Q,hQ⟩ := h.sparse hγ hφ hfin
  exact Q.counterexample hγ hφ hfin hQ

theorem FiniteSteps.breakdown (h : FiniteSteps (fun _ => 0) φ)
    (hw : IsWeight φ) (hφ : FiniteWeight φ) : Breakdown φ := by
  have hf : Converges (fun _ => 0) φ := by
    rwa [Threshold.converges_iff_profile,Threshold.profile_zero]
  have hφ' := Threshold.weight_iff.mpr hw
  obtain ⟨Q,hQ⟩ := h.sparse Threshold.zero_regular hφ' hf
  exact Q.breakdown hφ' hf hQ

theorem finite_direction
    (h : ∀ φ, IsWeight φ → FiniteWeight φ → FiniteSteps (fun _ => 0) φ) :
    FiniteDirection :=
  fun φ hw hf => (h φ hw hf).breakdown hw hf

end Kirchhoff.Weights.Phase.Atomic
