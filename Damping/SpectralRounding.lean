module

public import Damping.SpectralNarrow
public import Damping.TransferWindow
public import Unified.SelectScale

@[expose] public section

/-!
# Rounding inside a normalized spectral cell

With a one-quarter covering radius, every frequency in a physical
window fits the same one-half rounding budget as an eigenvalue. The
clock of the active edge is used for every label in the last estimate.
-/

noncomputable section
namespace Damping.Clusters
open Kirchhoff.Cascade Kirchhoff.Cascade.Factors Kirchhoff.Unified
open Damping.Waits (freq err one_le_freq)
open Damping.Transfer.Modal (relative)
open MeasureTheory

theorem phaseWindow_quarter {γ : ℝ → ℝ} (hγ : RegularDamping γ)
    {x c r : ℝ} (hr : 1 ≤ r) (hx : x ∈ phaseWindow γ c r) : |x - c| ≤ 1/4 := by
  have he : Real.exp (-(r^2)) ≤ 1/2 := by
    rw [Real.exp_neg,← one_div]
    apply one_div_le_one_div_of_le (by norm_num)
    exact (show (2:ℝ) ≤ r^2+1 by linarith only [one_le_pow₀ hr (n := 2)]).trans
      (Real.add_one_le_exp _)
  have hp : 0 ≤ γ 1 := hγ.2.1 _ zero_le_one
  have hd : Real.exp (-(r^2)) / (2 * (1 + γ 1)) ≤ 1/4 := by
    apply (div_le_iff₀ (by positivity)).mpr
    linarith only [he,hp]
  rw [abs_le]
  constructor <;> linarith only [hx.1,hx.2,hd]

namespace Narrow

variable {Y V : Type*} [MeasurableSpace Y] {ν : Measure Y}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {U : V ≃ₗᵢ[ℝ] Lp ℝ 2 ν} {ω : Y → ℝ} {γ : ℝ → ℝ} {c d : Label → ℝ}
    {a R f g : ℝ} {Z S W : ℕ → ℝ} {p : ℕ} [NeZero p] {z : Values p}

theorem rounded (N : Narrow Label U ω γ c (fun i => freq R a i.1))
    (ha : 1 ≤ a) (hR : 1 ≤ R) {w : Label → ℝ}
    (hc : ∀ i, |c i - w i| ≤ 1/4) (hd : ∀ i, d i ∈ N.windows.cell i) (i : Label) :
    |d i - w i| ≤ 1/2 :=
  (abs_sub_le _ (c i) _).trans ((add_le_add
    (phaseWindow_quarter N.regular (one_le_freq hR ha _) (hd i)) (hc i)).trans
    (by norm_num))

theorem rounded_relative (N : Narrow Label U ω γ c (fun i => freq R a i.1))
    (hs : Stage.Schedule a R Z S W)
    (hc : ∀ i, |c i - R * Ω a f g z i| ≤ 1/4)
    (hd : ∀ i, d i ∈ N.windows.cell i) (n : ℕ) (i : Label) :
    |relative a R (n/4) d i - localFreq a f g z n i| ≤ err Z R a (n/4) :=
  (Select.local_error hs.rpos hs.apos (N.rounded hs.growth.le hs.scale hc hd) n i).trans
    (div_le_div_of_nonneg_right ((show (1:ℝ)/2 ≤ 1 by norm_num).trans (hs.one _))
      (Waits.freq_pos hs.rpos hs.apos _).le)

end Narrow
end Damping.Clusters
