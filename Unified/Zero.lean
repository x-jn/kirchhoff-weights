module

public import Unified.ZeroTrace
public import Unified.ZeroSolvable
public import Unified.ZeroDomain
public import Damping.PowersNecessity

@[expose] public section

/-!
# The two directions for the string when the damping vanishes

The positive theorem applies to every Dirichlet sequence. Conversely,
even the blow-up condition alone forces finiteness of the integral.
When passing from the physical singular example to spectral variables,
we retain the stronger no-trace conclusion on the same field.
-/

noncomputable section
namespace Kirchhoff.Threshold.Zero

open Weights Set MeasureTheory
open Damping.String (Solves SmoothRealization AllWeights Blowup Counterexample)

variable {φ : ℝ → ℝ} {p q : ℕ → ℝ}

/-- The initial functions need not be supplied. The graph assumption in
the spectral statement suffices to recover real L² representatives. -/
theorem positive_count (hp : p 0 = 0) (hq : q 0 = 0) :
    Damping.PositiveCase Measure.count (fun n : ℕ => (n : ℝ)) (fun _ => 0) φ
      (fun s => 1+s) p q := by
  intro hγ hw hdiv hm hω hn hd hdata
  obtain ⟨f,g,hf,hg,rfl,rfl⟩ := domain_data hp hq hd
  exact positive hf hg hγ hw hdiv hm hω hn hd hdata

/-- This implication needs neither a no-trace hypothesis nor a
construction in the opposite direction. -/
theorem finite_of_counterexample (hw : IsWeight φ)
    (h : Counterexample (fun _ => 0) φ) : FiniteWeight φ := by
  obtain ⟨p,q,T,a,b,hpq,hs,_,hb⟩ := h
  have hz := hs.converges_of_positive hb zero_regular (weight_iff.mpr hw) hpq
    (positive_count hs.1 hs.2.1)
  rwa [converges_iff_profile,profile_zero] at hz

/-- The original solution, all radii, no energy trace and nonexistence
of any global graph solution, witnessed by one pair of functions. -/
theorem sharp_counterexample (h : Breakdown φ) :
    ∃ (T : ℝ) (f g : ℝ → ℝ) (u : ℝ → ℝ → ℝ),
      0 < T ∧ AllData φ f g ∧ (∀ r > 0, InitialEnergy φ r f g) ∧
      AllWeights φ (data f) (data g) ∧ SmoothSolution u T f g ∧
      Solves (fun _ => 0) (Ico 0 T) (data f) (data g) (lift u) (lift (velocity u)) ∧
      SmoothRealization T (lift u) (lift (velocity u)) ∧ Blowup T (lift u) (lift (velocity u)) ∧
      NoStrongTrace u T ∧ ¬ GlobalString f g ∧
      ¬ ∃ a b : ℝ → ℕ → ℝ,
        Damping.Local.IsSolution Measure.count (fun n : ℕ => (n : ℝ)) (fun _ => 0)
          (fun s => 1+s) (Ici 0) 0 (data f) (data g) a b := by
  obtain ⟨T,f,g,u,hT,hd,hu,hs,hr,hb,hn,hg⟩ := of_breakdown h
  obtain ⟨hf,hv⟩ := hu.energy_domains 0 ⟨le_rfl,hT⟩
  have hf' := hf.1.ae_eq (initial_ae hu).1
  have hv' := hv.1.ae_eq (initial_ae hu).2
  have ha := allWeights_iff.mp hd
  exact ⟨T,f,g,u,hT,ha,fun _ => ha.initialEnergy hf' hv',hd,hu,hs,hr,hb,hn,hg,
    mt (global_iff_count hf' hv').mpr hg⟩

theorem negative_of_finiteDirection (h : FiniteDirection) :
    Damping.NegativeCase (fun _ => 0) φ := by
  intro _ hw hfin
  rw [converges_iff_profile,profile_zero] at hfin
  exact counterexample (h φ (weight_iff.mp hw) hfin)

theorem counterexample_iff_of_finiteDirection (h : FiniteDirection) (hw : IsWeight φ) :
    Counterexample (fun _ => 0) φ ↔
      Kirchhoff.Threshold.integral (fun _ => 0) φ < ⊤ := by
  rw [finite_iff zero_regular hw,profile_zero]
  exact ⟨finite_of_counterexample hw, fun hf => counterexample (h φ hw hf)⟩

end Kirchhoff.Threshold.Zero

