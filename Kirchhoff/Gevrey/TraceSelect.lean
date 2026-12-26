module

public import Kirchhoff.Gevrey.TraceSelectSystems
public import Kirchhoff.Gevrey.Realization
public import Kirchhoff.Gevrey.ScaleWindow

@[expose] public section

/-!
# Physical realizations retaining the right far component

Each selected count list works simultaneously for all cutoffs. The
fixed points determining the stopping times also determine the terminal
transport, before the auxiliary factors are removed.
-/

noncomputable section
namespace Kirchhoff.Gevrey.Pattern

open Cascade Trial Trial.ArcTable Filter
open Gluing (Pair)

variable {B : Box} {K J R N : ℕ} {b τ ε χ : ℝ} {w : ℕ → ℕ}
  {p : Pattern B K} {he : Frequencies.Admissible R p.freq}
  {time : Active.Stops N w} {c : Table N w Pair → Table N w Pair}

/-- This uses the actual orbit associated to each run. The equality of
phases in the observation of a run alone would not identify its transfers. -/
theorem Solved.transports (h : p.Solved he J χ b time c)
    (hR : Real.exp (4 * (J:ℝ)) ≤ R) (hN : 0 < N) (hw : Causal.Window K (B.base J) w)
    (hf : ∀ o : Orbit p, o.J = J → o.FarBounds) :
    (p.problem he J time c).Transports he.embedding R B.a B.β B.E b (B.H J) K B.ξ := by
  intro x i t ht hu z
  let o := h.orbit hR hN hw (h.capped x)
  have hm : offset w (4*min N (i.val.1+K+1)) ≤ min (offset w (4*N)) t := by
    rw [min_eq_right ht]
    exact hu
  exact hf o rfl i (offset w (4*N)) t le_rfl ht (Or.inr hm) z

variable (p : Pattern B K)

/-- Choose one and the same clipped problem for both conclusions. -/
theorem trace_systems (he : Frequencies.Admissible R p.freq)
    (hc : ∀ (w : ℕ → ℕ) (N : ℕ), Causal.Window K (B.base J) w → 0 < N →
      ∃ P : ClippedProblem N w, p.Checked he J τ b P ∧
        P.Transports he.embedding R B.a B.β B.E b (B.H J) K B.ξ)
    (ha : ∀ runs : Set Causal.Run, Joint.Represents p J R b runs →
      Causal.Comparison p.route.model K (B.base J) runs ε) :
    ∃ P : Systems, Systems.Ready p.route.model K (B.base J) he.embedding R B.a B.r
      (B.H J) (B.d/2) B.D B.β B.E ε τ b P ∧
      Systems.Transports K (B.base J) he.embedding R B.a B.β B.E b (B.H J) B.ξ P := by
  classical
  have h (w : ℕ → ℕ) (N : ℕ) :
      ∃ P : ClippedProblem N w, Causal.Window K (B.base J) w → 0 < N →
        p.Checked he J τ b P ∧ P.Transports he.embedding R B.a B.β B.E b (B.H J) K B.ξ := by
    by_cases hx : Causal.Window K (B.base J) w ∧ 0 < N
    · obtain ⟨P,hP⟩ := hc w N hx.1 hx.2
      exact ⟨P,fun _ _ => hP⟩
    · exact ⟨p.problem he J 0 id,fun hw hn => (hx ⟨hw,hn⟩).elim⟩
  choose P hP using h
  refine ⟨P,⟨fun w hw N hn => (hP w N hw hn).1.prepared,ha _ ?_,
    fun w hw N hn => (hP w N hw hn).1.bands⟩,fun w hw N hn => (hP w N hw hn).2⟩
  rintro x ⟨w,N,hN,z,rfl⟩ hw
  exact (hP w N hw hN).1.represents z

def TraceRealizes : Prop :=
  ∀ ε τ b : ℝ, 0 < ε → 0 < τ → 0 < b → b ≤ 1/4 →
  ∀ᶠ J : ℕ in atTop, ∀ R : ℕ, Real.exp (4 * (J:ℝ)) ≤ R →
    ∀ he : Frequencies.Admissible R p.freq, ∃ P : Systems,
      Systems.Ready p.route.model K (B.base J) he.embedding R B.a B.r (B.H J)
        (B.d / 2) B.D B.β B.E ε τ b P ∧
      Systems.Transports K (B.base J) he.embedding R B.a B.β B.E b (B.H J) B.ξ P

theorem trace_realizes (hf : ∀ᶠ o in Orbit.large p, o.FarBounds) : p.TraceRealizes := by
  intro ε τ b hε hτ hb hb₀
  have hb' : b ≤ 1 := hb₀.trans (by norm_num)
  obtain ⟨η,n,C,hη,hC,hc,hs⟩ := p.eventually_solved hb
  have hχ : 0 < η/16 := by positivity
  obtain ⟨M,hr⟩ := p.eventually_reserve hf hχ hb hτ
  filter_upwards [hs,hr,Joint.eventually_comparison hc hC hη hf hb hb' hε,Orbit.eventually_iff.mp hf]
    with J hJ hj ha hF R hR he
  refine p.trace_systems he ?_ (ha R)
  intro w N hw hN
  obtain ⟨time,c,h⟩ := hJ (N := N) hR he hw
  exact ⟨_, h.checked hR hN hw hχ hb hb' hj, h.transports hR hN hw hF⟩

variable {p}

theorem TraceRealizes.realizes (h : p.TraceRealizes) : p.Realizes := by
  intro ε τ b hε hτ hb hb'
  filter_upwards [h ε τ b hε hτ hb hb'] with J hJ R hR he
  obtain ⟨P,hP,_⟩ := hJ R hR he
  exact ⟨P,hP⟩

/-- Preserve the common count list and the right far estimate together. -/
theorem TraceRealizes.common (h : p.TraceRealizes) :
    ∀ᶠ J : ℕ in atTop, ∀ R : ℕ, Real.exp (4*(J:ℝ)) ≤ R →
      ∀ he : Frequencies.Admissible R p.freq, ∃ w : ℕ → ℕ, Causal.Window K (B.base J) w ∧
        ∀ N, 0 < N → ∃ A : ArcTable N w,
          A.FixedFits he.embedding R B.a B.r (B.H J) (B.d/2) B.D B.β B.E ∧
          Scale.TraceFar A he.embedding R B.a B.β B.E (B.H J) K B.ξ := by
  obtain ⟨ε,τ,b,hε,hτ,hb,hb',hs⟩ := Systems.select_trace p.prepared.realize.1
  filter_upwards [h ε τ b hε hτ hb hb'] with J hJ R hR he
  obtain ⟨P,hP,ht⟩ := hJ R hR he
  exact hs _ _ _ _ _ _ _ _ _ _ _ P hP ht

theorem TraceRealizes.family (h : p.TraceRealizes) :
    ∀ᶠ J : ℕ in atTop, ∀ R : ℕ, Real.exp (4*(J:ℝ)) ≤ R →
      ∀ he : Frequencies.Admissible R p.freq,
        Scale.TraceFamily he.embedding R B.a B.r (B.H J) (Causal.budget K)
          (B.d/2) B.D B.β B.E K B.ξ := by
  filter_upwards [h.common] with J hJ R hR he
  obtain ⟨w,hw,hA⟩ := hJ R hR he
  exact fun N hN => ⟨w,Scale.window_fixed hw N,hA N hN⟩

theorem eventually_trace (B : Box) :
    ∀ᶠ K : ℕ in atTop, ∀ p : Pattern B K,
      ∀ᶠ J : ℕ in atTop, ∀ R : ℕ, Real.exp (4*(J:ℝ)) ≤ R →
        ∀ he : Frequencies.Admissible R p.freq,
          Scale.TraceFamily he.embedding R B.a B.r (B.H J) (Causal.budget K)
            (B.d/2) B.D B.β B.E K B.ξ := by
  filter_upwards [Orbit.eventually_far B] with K hK p
  exact (p.trace_realizes (hK p)).family

#print axioms Solved.transports
#print axioms trace_realizes
#print axioms TraceRealizes.common
#print axioms eventually_trace

end Kirchhoff.Gevrey.Pattern
