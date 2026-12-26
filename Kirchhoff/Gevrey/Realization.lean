module

public import Kirchhoff.Gevrey.Assembly
public import Kirchhoff.Gevrey.ProblemSolve
public import Kirchhoff.Gevrey.ProblemReady
public import Kirchhoff.Gevrey.JointControl

@[expose] public section

/-!
# Realization of the logarithmic clock

Choose the coarse box, the far width, and the entire admissible pattern
in that order. For this pattern the short-arc constants and all the
long-product tolerances are fixed before taking the initial scale large.
There is a common observation family for the causal selection argument.
-/

noncomputable section
namespace Kirchhoff.Gevrey

open Cascade Trial Trial.ArcTable Filter

variable {B : Box} {K J R : ℕ} {b τ ε : ℝ}

namespace Pattern
variable (p : Pattern B K) (he : Frequencies.Admissible R p.freq)

theorem systems
    (hc : ∀ (w : ℕ → ℕ) (N : ℕ), Causal.Window K (B.base J) w → 0 < N →
      ∃ P : ClippedProblem N w, p.Checked he J τ b P)
    (ha : ∀ runs : Set Causal.Run, Joint.Represents p J R b runs →
      Causal.Comparison p.route.model K (B.base J) runs ε) :
    ∃ P : Systems, Systems.Ready p.route.model K (B.base J) he.embedding R B.a B.r
      (B.H J) (B.d/2) B.D B.β B.E ε τ b P := by
  classical
  have h (w : ℕ → ℕ) (N : ℕ) :
      ∃ P : ClippedProblem N w, Causal.Window K (B.base J) w → 0 < N →
        p.Checked he J τ b P := by
    by_cases hx : Causal.Window K (B.base J) w ∧ 0 < N
    · obtain ⟨P,hP⟩ := hc w N hx.1 hx.2
      exact ⟨P,fun _ _ => hP⟩
    · exact ⟨p.problem he J 0 id,fun hw hn => (hx ⟨hw,hn⟩).elim⟩
  choose P hP using h
  refine ⟨P,fun w hw N hn => (hP w N hw hn).prepared,ha _ ?_,
    fun w hw N hn => (hP w N hw hn).bands⟩
  rintro x ⟨w,N,hN,z,rfl⟩ hw
  exact (hP w N hw hN).represents z

theorem realizes (hf : ∀ᶠ o in Orbit.large p, o.FarBounds) : p.Realizes := by
  intro ε τ b hε hτ hb hb₀
  have hb' : b ≤ 1 := hb₀.trans (by norm_num)
  obtain ⟨η,n,C,hη,hC,hc,hs⟩ := p.eventually_solved hb
  have hχ : 0 < η/16 := by positivity
  obtain ⟨M,hr⟩ := p.eventually_reserve hf hχ hb hτ
  filter_upwards [hs,hr,Joint.eventually_comparison hc hC hη hf hb hb' hε]
    with J hJ hj ha R hR he
  refine p.systems he ?_ (ha R)
  intro w N hw hN
  obtain ⟨time,c,h⟩ := hJ (N := N) hR he hw
  exact ⟨_, h.checked hR hN hw hχ hb hb' hj⟩

theorem eventually_realizes (B : Box) :
    ∀ᶠ K : ℕ in atTop, ∀ p : Pattern B K, p.Realizes := by
  filter_upwards [Orbit.eventually_far B] with K hK p
  exact p.realizes (hK p)

#print axioms systems
#print axioms realizes
#print axioms eventually_realizes

end Pattern
end Kirchhoff.Gevrey
