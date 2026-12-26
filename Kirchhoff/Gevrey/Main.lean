module

public import Kirchhoff.Gevrey.ScaleFull
public import Kirchhoff.Gevrey.CheckStatement
public import Kirchhoff.Gevrey.Dichotomy

@[expose] public section

/-!
# One unforced Kirchhoff string for every Gevrey order above one

The selection, compactness extraction, terminal profile and normalization
are performed once. The order and radius are quantified afterwards.
-/

namespace Kirchhoff

/-- Every real logarithmic exponent above one is realized. The wave may
depend on this exponent. Its Gevrey conclusions hold for all orders. -/
theorem gevrey_log_family (p : ℝ) (hp : 1 < p) :
    Gevrey.Scale.WithTrace p (1/2000) (1001/2000) :=
  Gevrey.Scale.full hp

/-- At the initial time, on the whole strip and at the weak trace,
the set of logarithmic orders with positive radius is precisely [p,∞).
Every positive radius works exactly for the orders in (p,∞). -/
theorem gevrey_exact_order (p : ℝ) (hp : 1 < p) :
    Gevrey.Scale.ExactBreakdown p (1/2000) (1001/2000) :=
  (gevrey_log_family p hp).exact_order

/-- The upper and lower bounds on the logarithmic radius include the
two smooth representatives of the weak terminal state. -/
theorem gevrey_with_trace : Gevrey.Scale.WithTrace 4 (1/2000) (1001/2000) :=
  gevrey_log_family 4 (by norm_num)

/-- The same trajectory also realizes the two-sided logarithmic growth
law and a finite positive spectral radius at the fourth logarithmic weight. -/
theorem gevrey_logarithmic : Gevrey.Scale.WithRate 4 (1/2000) (1001/2000) :=
  gevrey_with_trace.rate

/-- One maximal wave with a smooth weak trace and a strictly positive
energy defect. Every positive Gevrey radius works at each order above
one, also for the two terminal representatives. -/
theorem gevrey_all_orders : FixedTerminal.Strengthened (1/2000) (1001/2000) :=
  gevrey_logarithmic.strengthened

/-- The simultaneous version of the initial-data question. -/
theorem gevrey_G2 : G2 := gevrey_all_orders.g2

/-- The separate existence statement follows without a second extraction. -/
theorem gevrey_G1 : G1 := gevrey_G2.g1

/-- The literal energy-weighted sine series, with Lean index n starting at
zero, and the same solution for every order and radius. -/
theorem gevrey_common_data :
    ∃ (T : ℝ) (u₀ u₁ : ℝ → ℝ) (u : ℝ → ℝ → ℝ), SmoothBreakdown T u₀ u₁ u ∧
      ∀ s : ℝ, 1 < s → ∀ r : ℝ, 0 < r →
        Summable (fun n : ℕ => Real.exp (2 * r * ((n : ℝ) + 1) ^ (1 / s : ℝ)) *
          (((n : ℝ) + 1)^2 * coeff u₀ n ^ 2 + coeff u₁ n ^ 2)) := by
  obtain ⟨T,u₀,u₁,u,h,f,g,_,hd,_⟩ := gevrey_all_orders
  exact ⟨T,u₀,u₁,u,h,fun s hs r hr => (hd s hs r hr).1⟩

/-- The explicit formulation importing only Mathlib in its statement file. -/
theorem gevrey_classical : SineString.result :=
  SineString.result_iff.mpr gevrey_common_data

/-- Sharp order dichotomy for the initial sine coefficients on the string. -/
theorem gevrey_breakdown_iff (s : ℝ) (hs : 0 < s) :
    GevreyBreakdown s ↔ 1 < s :=
  ⟨fun h => h.gt_one hs, gevrey_G1 s⟩

/-- In the family of weights n/log(e+n)^p, finite-time smooth
breakdown with positive radius occurs precisely above order one. -/
theorem log_breakdown_iff (p : ℝ) : LogBreakdown p ↔ 1 < p :=
  ⟨fun h => h.gt_one, fun hp => (gevrey_log_family p hp).logBreakdown⟩

#print axioms gevrey_breakdown_iff
#print axioms log_breakdown_iff
#print axioms gevrey_exact_order
#print axioms gevrey_log_family
#print axioms gevrey_classical
#print axioms gevrey_with_trace
#print axioms gevrey_logarithmic
#print axioms gevrey_all_orders
#print axioms gevrey_G2
#print axioms gevrey_G1
#print axioms gevrey_common_data

end Kirchhoff
