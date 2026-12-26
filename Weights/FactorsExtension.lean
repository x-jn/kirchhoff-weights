module

public import Kirchhoff.Slow.VertexReturns
public import Weights.FactorsFree

@[expose] public section

/-!
# The two-dimensional family at the long marks

The parameter-dependent returns retain the same symbolic phase and
physical period as the marked continuation. At a long mark the common
factor ratio extracts the entire generation dependence as a scalar.
-/

noncomputable section
namespace Kirchhoff.Weights.Coupled

open Slow Slow.Chain Slow.Chain.Pattern Cascade Certificate.Symbolic
open Cascade.Factors Cascade.MarkTemplates Filter Topology Modal Modal.Mark

variable {p : ℕ} [NeZero p] {a f g : ℝ}

def longRate (f g v : ℝ) : Fin 2 → ℝ := ![f,g*v]

theorem continuous_longRate (f g : ℝ) : Continuous (longRate f g) := by
  apply continuous_pi
  intro i
  fin_cases i
  · exact continuous_const
  · exact continuous_const.mul continuous_id

theorem longFreq (a f g : ℝ) (z : Param p) (j : ℕ) :
    markFreq a f g (factors z) (4*j) =
      (a^j * χ z j) • longRate f g (Real.exp (z none)) := by
  rw [markFreq, show (4*j+3)/4 = j by omega, show (4*j+1)/4 = j by omega,
    family_F, family_G]
  funext i
  fin_cases i <;> simp [longRate] <;> ring

theorem longKey (ha : 0 < a) (f g : ℝ) (z : Param p) (j : ℕ) :
    MarkTemplates.atMark a f g (factors z) (4*j) =
      (0, χ z j • longRate f g (Real.exp (z none))) := by
  rw [MarkTemplates.atMark, show 4*j/4 = j by omega,
    show Fin.ofNat 4 (4*j) = 0 from Fin.ext (show 4*j%4 = 0 by omega), longFreq,
    ← mul_smul, inv_mul_cancel_left₀ (pow_pos ha _).ne']

variable {w : AllRows} {ε : ℝ} {D : Paired w ε} (M : Marks w ε D.endpoints)

theorem first_rate (ε : ℝ) : longRate 1 (18/5) 1 = Pattern.freq ε 0 := by
  rw [← freq_key]
  funext i
  fin_cases i <;>
    norm_num [longRate, key, MarkTemplates.offset, Profile.nominal, Profile.template, endpoint]

/-- This is the continuation used when varying both stiffness and energy.
At the original parameters it agrees with the cut chart in a neighborhood,
not merely at its nominal point. -/
theorem first_family :
    ∃ F : (M.B 0).Family, Nearby.settings (Pattern.freq ε 0) ∈ F.base ∧
      ∀ᶠ h in 𝓝 (Pattern.freq ε 0), (0,h) ∈ M.V ∧ Nearby.settings h ∈ F.base ∧
        start (Nearby.settings h, F.point (Nearby.settings h)) = M.y (0,h) ∧
        (M.B 0).time (Nearby.settings h, F.point (Nearby.settings h)) = M.T (0,h) := by
  obtain ⟨F,S,_,hnear⟩ := M.profile_near D.vertices D.choices 0
  refine ⟨F, hnear.self_of_nhds.2.1.base, ?_⟩
  filter_upwards [hnear] with h hh
  obtain ⟨hv,hp,hy,ht⟩ := hh
  exact ⟨hv,hp.base,hp.start_eq.trans hy.symm,hp.period.trans ht.symm⟩

end Kirchhoff.Weights.Coupled
