module

public import Kirchhoff.Gevrey.Main
public import Weights.LogSubclass
public import Weights.GlobalLimitPropagation

@[expose] public section

/-!
# A common witness below a fixed logarithmic order

The earlier Gevrey construction supplies the witness. This comparison
does not exhaust the class of weights of finite integral.
-/

noncomputable section
namespace Kirchhoff.Weights
open Filter Kirchhoff.Gevrey.Scale

theorem belowLog_common (p : ℝ) (hp : 1 < p) :
    ∃ T f g u, SmoothBreakdown T f g u ∧
      ∀ φ : ℝ → ℝ, BelowLog p φ → AllData φ f g := by
  obtain ⟨s, hs, hsp⟩ := exists_between hp
  obtain ⟨T,f,g,u,hu,r,hr,hf⟩ := (gevrey_log_family s hs).logBreakdown
  exact ⟨T,f,g,u,hu,fun _ hw => allData_of_phiData hsp hr hf hu.data hw⟩

theorem belowLog_breakdown {p : ℝ} (hp : 1 < p)
    {φ : ℝ → ℝ} (hw : BelowLog p φ) : Breakdown φ := by
  obtain ⟨T,f,g,u,hu,h⟩ := belowLog_common p hp
  exact ⟨T,f,g,u,hu.positive,h φ hw,hu.smooth,fun t ht s _ => hu.domains t ht s,
    hu.conserved,hu.noTrace,hu.diverges⟩

theorem logPower_breakdown_iff (p : ℝ) :
    Breakdown (Examples.logPower p) ↔ 1 < p := by
  constructor
  · intro h
    exact (Examples.finite_logPower_iff p).mp (h.finite (Examples.logPower_weight p))
  · intro hp
    exact belowLog_breakdown hp (logPower_below hp)

end Kirchhoff.Weights
