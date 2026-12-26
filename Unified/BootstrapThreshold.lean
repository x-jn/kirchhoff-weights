module

public import Unified.BootstrapScope
public import Unified.BootstrapSplice
public import Unified.StagePassiveReady

@[expose] public section

/-!
# Common threshold for the extension and recovery estimates

Only the threshold depends on the energy cap, the active trial radius,
the tame tolerance, the finite band and the window. The half-size
parameter estimate is used on the preceding stage.
-/

noncomputable section
namespace Kirchhoff.Unified.Stage.Bootstrap

open Filter Damping.Waits

variable {a R α μ β E A T η C L V κₜ H₀ : ℝ} {K W : ℕ}
    {q : Passive.Constants} {𝒰 𝒮 ℋ : ℝ → ℕ → ℝ} {U S H : ℕ → ℝ}

structure Threshold (a R α μ β E A T η C L V κₜ H₀ : ℝ) (q : Passive.Constants) (K W : ℕ)
    (U S H : ℕ → ℝ) : Prop where
  base : Scale a R α μ L 1 C U S H
  physical : PhysicalScale a R α β E A T η W U S H
  prior : PhysicalScale a R α β E A T (η/2) W U S H
  trial : TrialScale a R α μ β η C q.J H₀ L V κₜ K W U S H
  uniform : Passive.Uniform q a R α μ U S H K W
  short : ∀ j, S (j+1) ≤ 2*S j

theorem Threshold.shift (h : Threshold a R α μ β E A T η C L V κₜ H₀ q K W U S H) :
    ShiftReady a R α β U S H := h.trial.shift

theorem thresholds (h : Family a 𝒰 𝒮 ℋ)
    (hS : ∀ᶠ R : ℝ in atTop, ∀ j, 𝒮 R (j+1) ≤ 2*𝒮 R j)
    (hμ : 0 < μ) (hβ : 0 < β) (hA : 0 ≤ A) (hT : 0 ≤ T)
    (hη : 0 < η) (hη' : η ≤ 1) (hC : 0 ≤ C) (hL : 0 ≤ L)
    (hV : 0 ≤ V) (hκ : 0 < κₜ) (hH : 0 ≤ H₀)
    (E : ℝ) (q : Passive.Constants) (K W : ℕ) :
    ∀ᶠ R : ℝ in atTop,
      Threshold a R (μ/4) μ β E A T η C L V κₜ H₀ q K W (𝒰 R) (𝒮 R) (ℋ R) := by
  have hα : 0 < μ/4 := by positivity
  have hgap : μ/4 < μ := by linarith
  filter_upwards [scales h hα hgap hL zero_le_one C,
    physical_scales h hα hβ hA hT hη E W,physical_scales h hα hβ hA hT (half_pos hη) E W,
    trial_scales h hα hgap hβ.le hη hη' hC q.hJ hH hL hV hκ K W,
    h.passive_ready hμ rfl q K W,hS] with R hs hp he ht hu hl
  exact ⟨hs,hp,he,ht,hu,hl⟩

theorem short_steps {γ φ : ℝ → ℝ} {B θ : ℝ} {k : ℕ}
    (h : Admissible γ φ a B θ k) (ha : 1 < a) (ha' : a ≤ 2) (hθ : θ ≤ 1) :
    ∀ᶠ R : ℝ in atTop, ∀ j, short γ R a B (j+1) ≤ 2*short γ R a B j := by
  filter_upwards [(Family.of_admissible ha h).schedules,h.1] with R hs hu
  exact hs.short_step ha' hθ (fun j => (hu.1 j).2.2.2.2.1)

end Kirchhoff.Unified.Stage.Bootstrap
