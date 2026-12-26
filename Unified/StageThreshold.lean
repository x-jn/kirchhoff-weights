module

public import Unified.StageChoice
public import Unified.BootstrapShift

@[expose] public section

/-!
# A common scale for the signed updates

The gain controlling the old frequency tests may be large. Its
square multiplies the square of the total clock budget, which tends
to zero after all constants and the waiting family have been fixed.
-/

noncomputable section
namespace Kirchhoff.Unified.Stage.Loss

open Filter

structure ReadyAt (κ : Compact) (l : Input) (q : Passive.Constants)
    (a R β μ : ℝ) (V S H : ℕ → ℝ) (K W : ℕ) : Prop where
  passive : Passive.Uniform q a R (μ/4) μ V S H K W
  shift : Bootstrap.ShiftReady a R (μ/4) β V S H
  energy : EnergyReady a R (μ/4) V S H K W (κ.secondary l a μ) κ.recent
  moments : Moments a R (μ/4) l.L S
  shear : (l.L * total a R V H)^2 ≤ (2*1)⁻¹

variable {a β μ : ℝ} {𝒱 𝒮 ℋ : ℝ → ℕ → ℝ}

theorem scale (κ : Compact) (l : Input) (q : Passive.Constants) (K W : ℕ)
    (hf : Family a 𝒱 𝒮 ℋ) (hβ : 0 ≤ β) (hμ : 0 < μ) :
    ∀ᶠ R : ℝ in atTop, ReadyAt κ l q a R β μ (𝒱 R) (𝒮 R) (ℋ R) K W := by
  have hs := (hf.total_tendsto.const_mul l.L).pow 2
  have hα : 0 < μ/4 := by positivity
  filter_upwards [hf.passive_ready hμ rfl q K W,
    Bootstrap.shift_ready hf hα hβ,κ.threshold l hf hα K W μ,
    hs.eventually_le_const (show (l.L * 0)^2 < (2*1:ℝ)⁻¹ by norm_num)]
    with R hp hx h hw
  exact ⟨hp,hx,h.1,h.2,hw⟩

theorem margin_guard {m δ r : ℝ} (hm : 0 < m) (hd : m ≤ δ/2) (hr : δ^2/2 ≤ r) :
    m^2 ≤ r := by
  nlinarith only [hr,sq_nonneg δ,pow_le_pow_left₀ hm.le hd 2]

end Kirchhoff.Unified.Stage.Loss
