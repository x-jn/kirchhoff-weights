module

public import Kirchhoff.Gevrey.Specification
public import Kirchhoff.Gevrey.Statement

@[expose] public section

/-!
# Equivalence with the standalone specification

This file imports only the definitions, elementary order reductions and
Mathlib. In particular it has no import from the existence proof.
-/

namespace Kirchhoff.SineString

variable {T : ℝ} {f g : ℝ → ℝ} {u : ℝ → ℝ → ℝ}

theorem equation_iff : solution T f g u ↔ SmoothSolution u T f g := by
  constructor
  · rintro ⟨a,b,c,d,e,h,i⟩
    exact ⟨a,b,c,d,e,h,i⟩
  · rintro ⟨a,b,c,d,e,h,i⟩
    exact ⟨a,b,c,d,e,h,i⟩

theorem result_iff :
    result ↔ ∃ (T : ℝ) (f g : ℝ → ℝ) (u : ℝ → ℝ → ℝ), SmoothBreakdown T f g u ∧
      ∀ s : ℝ, 1 < s → ∀ r : ℝ, 0 < r → GevreyData s r f g := by
  constructor
  · rintro ⟨T,f,g,u,ht,hi,hg,hs,hd,he,hu,hn,hb⟩
    have h := equation_iff.mp hs
    exact ⟨T,f,g,u,⟨ht,hi,h,hd,he,hn,hb,
      fun t v hv => (hu t v (equation_iff.mpr hv)).2,
      ⟨⟨ht,u,h⟩,by
        rintro t ⟨_,v,hv⟩
        exact (hu t v (equation_iff.mpr hv)).1⟩⟩,hg⟩
  · rintro ⟨T,f,g,u,h,hg⟩
    refine ⟨T,f,g,u,h.positive,h.data,hg,equation_iff.mpr h.smooth,h.domains,
      h.conserved,?_,h.noTrace,h.diverges⟩
    intro t v hv
    have hw := equation_iff.mp hv
    refine ⟨?_,h.unique t v hw⟩
    rcases le_or_gt t 0 with ht | ht
    · exact ht.trans h.positive.le
    · exact h.maximal.2 ⟨ht,v,hw⟩

#print axioms result_iff

end Kirchhoff.SineString
