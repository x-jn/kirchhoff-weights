module

public import Kirchhoff.Gevrey.Necessary
public import Kirchhoff.Gevrey.ShiftCompareOrders

@[expose] public section

/-!
# The logarithmic alternative

We measure the spectrum at an arbitrary real power of log(e+n).
These estimates apply to every smooth classical solution.
-/

noncomputable section
namespace Kirchhoff.Necessary

open Real Filter Gevrey.Scale
open scoped Topology

section
attribute [local instance] Kirchhoff.numeralTwo

def logThreshold (E p r : ℝ) := (2:ℝ)^(p+2) * r / (E * (p-1))

end

def logPoint (E p r : ℝ) := (8*r / (E * (p-1))) ^ (1 / (p-1) : ℝ)
def logCoefficient (E p r : ℝ) := E / ((2:ℝ)^(p+2) * r)

namespace Flow

def LogWeighted (X : Flow) (p r : ℝ) : Prop :=
  Summable (fun n => exp (2*r*phi p (freq n)) * X.e n 0)

def LogControl (X : Flow) (T p r : ℝ) : Prop :=
  Tendsto X.F (𝓝[<] T) atTop ∧ ∀ c : ℝ, logCoefficient X.E p r < c →
    ∀ᶠ t in 𝓝[<] T, X.M2 t ≤ c * X.F t * (log (X.F t))^p

def LogIntegral (X : Flow) (T p r : ℝ) : Prop :=
  ∀ b : ℝ, b < logThreshold X.E p r →
    ∀ᶠ t in 𝓝[<] T, b ≤ (T-t) * (log (X.F t))^(p-1)

def LogFrequent (X : Flow) (T p r : ℝ) : Prop :=
  ∀ b : ℝ, b < logPoint X.E p r →
    ∃ᶠ t in 𝓝[<] T, b < (T-t)^(1/(p-1):ℝ) * log (X.M t)

end Flow
end Kirchhoff.Necessary
