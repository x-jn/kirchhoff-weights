module

public import Unified.ZeroBreakdown
public import Damping.SineResult

@[expose] public section

/-!
# The precise spectral counterpart of the singular statement

The no-trace property is retained in the spectral formulation. A limit
of higher Sobolev norms alone need not express loss of compactness in
the energy topology.
-/

noncomputable section
namespace Kirchhoff.Threshold.Zero

open Weights Set Filter MeasureTheory
open Damping.String (AllWeights Solves SmoothRealization Blowup SmoothData wave positiveModes)
open scoped Topology

variable {φ f g : ℝ → ℝ} {u : ℝ → ℝ → ℝ} {T : ℝ}

theorem wave_noTrace
    (hs : Solves (fun _ => 0) (Ico 0 T) (data f) (data g) (lift u) (lift (velocity u)))
    (ha : RapidOn T (positiveModes (lift u))) (hb : RapidOn T (positiveModes (lift (velocity u))))
    (hn : NoStrongTrace u T) : NoStrongTrace (wave (lift u)) T := by
  intro a b hab
  have he (t : ℝ) (ht : t ∈ Ico 0 T) :
      energyDiff (wave (lift u)) t a b = energyDiff u t a b := by
    funext n
    obtain ⟨h₁,h₂⟩ := hs.coefficients ha hb ht n
    rw [energyDiff,energyDiff,h₁,h₂,lift_succ,lift_succ]
  obtain ⟨hm,htr⟩ := hn a b hab
  constructor
  · intro t ht
    rw [he t ht]
    exact hm t ht
  intro hl
  apply htr
  apply hl.congr'
  filter_upwards [Ico_mem_nhdsLT hs.2.2.start.2] with t ht
  rw [he t ht]

private theorem rapid_of_all {a b : ℝ → ℕ → ℝ} {p q : ℕ → ℝ}
    (hw : IsWeight φ) (hd : AllWeights φ p q)
    (hs : Solves (fun _ => 0) (Ico 0 T) p q a b) :
    RapidOn T (positiveModes a) ∧ RapidOn T (positiveModes b) := by
  have hf : SmoothData p := fun r hr => (Damping.Sparse.smooth_of_data hw.1 hd r hr.le).1
  have hg : SmoothData q := fun r hr => (Damping.Sparse.smooth_of_data hw.1 hd r hr.le).2
  exact hs.rapid (fun _ => le_rfl) hf hg hs.stiffness_control

/-- Zero damping recovers exactly the undamped claim when the no-trace
clause is included for the same spectral trajectory. -/
theorem breakdown_iff_trace (hw : IsWeight φ) :
    Breakdown φ ↔
      ∃ (p q : ℕ → ℝ) (T : ℝ) (a b : ℝ → ℕ → ℝ),
        AllWeights φ p q ∧ Solves (fun _ => 0) (Ico 0 T) p q a b ∧
        SmoothRealization T a b ∧ Blowup T a b ∧ NoStrongTrace (wave a) T := by
  constructor
  · intro h
    obtain ⟨T,f,g,u,_,hd,_,hs,hr,hbl,hn,_⟩ := of_breakdown h
    obtain ⟨ha,hb⟩ := rapid_of_all hw hd hs
    exact ⟨data f,data g,T,lift u,lift (velocity u),hd,hs,hr,hbl,wave_noTrace hs ha hb hn⟩
  · rintro ⟨p,q,T,a,b,hd,hs,_,hbl,hn⟩
    obtain ⟨ha,hb⟩ := rapid_of_all hw hd hs
    exact hs.breakdown_of_trace ha hb hd hbl hn

end Kirchhoff.Threshold.Zero

