module

public import Unified.SelectBand

@[expose] public section

/-!
# Reading displaced physical frequencies on each proposed edge

The common error D/R applies to every time unit. The sharper estimate
D/(R a^j) remains available at the generation of the tested edge.
-/

noncomputable section
namespace Kirchhoff.Unified.Select

open Cascade Cascade.Factors Cascade.MarkTemplates
open Weights.Coupled Filter
open Forecast (Parameter)
open scoped Topology

variable {a f g ζ D R C q d : ℝ} {p K : ℕ} [NeZero p] {b : Values p}
    {r : HalfStay.Route} {F : Models} {q₀ : Parameter} {w : Label → ℝ} {m : ℕ}

/-- Undoing the scale of the current edge, including at a change of
generation. -/
def scaled (w : Label → ℝ) (R a : ℝ) (j : ℕ) (i : Label) := w i / (R * a^j)

theorem local_error (hR : 0 < R) (ha : 0 < a)
    (hw : ∀ i, |w i - R * Ω a f g b i| ≤ D) (m : ℕ) (i : Label) :
    |scaled w R a (m/4) i - localFreq a f g b m i| ≤ D / (R * a^(m/4)) := by
  have he : scaled w R a (m/4) i - localFreq a f g b m i =
      (w i - R * Ω a f g b i) / (R * a^(m/4)) := by
    unfold scaled localFreq
    field_simp
  rw [he,abs_div,abs_of_pos (by positivity : 0 < R * a^(m/4))]
  exact div_le_div_of_nonneg_right (hw i) (by positivity)

theorem active_close {u v x y : ℝ × ℝ} (j : Fin 4)
    (hu : ‖u-x‖ ≤ ζ) (hv : ‖v-y‖ ≤ ζ) :
    ‖active (j,u,v) - active (j,x,y)‖ ≤ ζ := by
  have hζ := (norm_nonneg _).trans hu
  rw [Prod.norm_def] at hu hv
  obtain ⟨hx,hy⟩ := max_le_iff.mp hu
  obtain ⟨hz,hw⟩ := max_le_iff.mp hv
  apply (pi_norm_le_iff_of_nonneg hζ).mpr
  intro i
  fin_cases j <;> fin_cases i <;> first | exact hx | exact hy | exact hz | exact hw

theorem active_error (hR : 0 < R) (ha : 0 < a)
    (hw : ∀ i, |w i - R * Ω a f g b i| ≤ D) (m : ℕ) :
    ‖(show CutAssembly.Rates (edgeData a f g b m).1 from active (Profile.data (scaled w R a) m)) -
      active (edgeData a f g b m)‖ ≤
      D / (R * a^(m/4)) := by
  have hp (k : ℕ) :
      ‖(scaled w R a (m/4) ((k+3)/4,Letter.F),
        scaled w R a (m/4) ((k+1)/4,Letter.G)) - markPair a f g b m k‖ ≤
        D / (R * a^(m/4)) := by
    rw [Prod.norm_def]
    exact max_le (local_error hR ha hw m ((k+3)/4,Letter.F))
      (local_error hR ha hw m ((k+1)/4,Letter.G))
  exact active_close (Fin.ofNat 4 m) (hp m) (hp (m+1))

def physical (F : Models) (a f g : ℝ) (b : Values p) (w : Label → ℝ)
    (R : ℝ) (m : ℕ) (i : Label) : Cell :=
  F (edgeData a f g b m) (active (Profile.data (scaled w R a) m)) (scaled w R a (m/4) i)

/-- Quantitative control for *all* admissible measurements at scale R.
No periodicity of w or restriction on the stage is used. -/
theorem physical_control (hR : 0 < R) (ha : 1 ≤ a) (hD : 0 ≤ D) (hd : D/R ≤ d)
    (h : ∀ i m, m ∈ bands K i → OnTemplate F q₀ (datum r a f g b m i) d C q)
    (hw : ∀ i, |w i - R * Ω a f g b i| ≤ D) (m : ℕ) :
    ∀ i, m ∈ bands K i →
      Controlled (physical F a f g b w R m i) (r.data i (2*m)) q₀ d C q (D/R) := by
  intro i hi
  have ha' := zero_lt_one.trans_le ha
  have hsmall : D / (R * a^(m/4)) ≤ D/R :=
    div_le_div_of_nonneg_left hD hR (le_mul_of_one_le_right hR.le (one_le_pow₀ ha))
  exact h i m hi _ _ _ hd ((active_error hR ha' hw m).trans hsmall)
    ((local_error hR ha' hw m i).trans hsmall)

theorem eventual_control (ha : 1 ≤ a) (hD : 0 ≤ D) (hd : 0 < d)
    (h : ∀ i m, m ∈ bands K i → OnTemplate F q₀ (datum r a f g b m i) d C q) :
    ∀ᶠ R : ℝ in atTop, ∀ w : Label → ℝ, (∀ i, |w i - R * Ω a f g b i| ≤ D) →
      ∀ m i, m ∈ bands K i →
        Controlled (physical F a f g b w R m i) (r.data i (2*m)) q₀ d C q (D/R) := by
  filter_upwards [eventually_gt_atTop (0:ℝ),eventually_ge_atTop (D/d)] with R hR hr w hw
  have hd' : D/R ≤ d := (div_le_iff₀ hR).mpr
    (((div_le_iff₀ hd).mp hr).trans_eq (mul_comm R d))
  exact physical_control hR ha hD hd' h hw

end Kirchhoff.Unified.Select
