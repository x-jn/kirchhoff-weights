module

public import Unified.InverseIdealGate
public import Unified.RestoreAxes
public import Kirchhoff.Cascade.EdgeSampling

@[expose] public section

/-!
# Constants for the physical comparison windows

The compact frequency interval is fixed before the number of
residues or the length of a finite extension. The physical velocity
at a marked section is multiplied by the local frequency.
-/

noncomputable section
namespace Kirchhoff.Unified.Stage.Ideal

open Cascade Cascade.EdgeTypes Cascade.Factors Damping.Arcs Filter

variable {p : ℕ} [NeZero p] {a f g β E lo hi H D T δ ξ : ℝ} {b : Values p}

theorem local_rate (ha : 1 < a) (hf : 0 < f) (hfg : f < g)
    (hlo : 0 < lo) (hb : b ∈ box lo hi) {m : ℕ} {j : Label} (hj : j ∈ activeAt m) :
    f * lo ≤ localFreq a f g b m j ∧ localFreq a f g b m j ≤ g * hi * a := by
  obtain ⟨hl,hu⟩ := Ω_bounds (zero_lt_one.trans ha) hf hfg hlo hb j
  have ha₀ := zero_lt_one.trans ha
  have hg := hf.trans hfg
  have hhi := hlo.trans ((hb (slot p j)).1.trans (hb (slot p j)).2)
  have hn := mem_active_generation hj
  have hr : a^(m/4) ≤ a^j.1 := pow_le_pow_right₀ ha.le (by omega)
  have hr' : a^j.1 ≤ a*a^(m/4) := by
    rw [mul_comm,← pow_succ]
    exact pow_le_pow_right₀ ha.le (by omega)

  rw [localFreq,← div_eq_inv_mul,le_div_iff₀ (pow_pos ha₀ _),div_le_iff₀ (pow_pos ha₀ _)]
  refine ⟨(mul_le_mul_of_nonneg_left hr (by positivity)).trans hl,hu.trans ?_⟩
  rw [mul_assoc (g*hi)]
  exact mul_le_mul_of_nonneg_left hr' (by positivity)

theorem active_rate (ha : 1 < a) (hf : 0 < f) (hfg : f < g)
    (hlo : 0 < lo) (hb : b ∈ box lo hi) (k : K p Bool) (j : Axis k) :
    f * lo ≤ EdgeTypes.freq a f g b k j ∧ EdgeTypes.freq a f g b k j ≤ g * hi * a := by
  let tag : ℕ → Bool := fun _ => k.2
  have h (m : ℕ) (i : Axis (atIndex p tag m)) :
      f * lo ≤ EdgeTypes.freq a f g b (atIndex p tag m) i ∧
      EdgeTypes.freq a f g b (atIndex p tag m) i ≤ g * hi * a := by
    rw [Restore.physical_frequency p tag (zero_lt_one.trans ha)]
    exact local_rate ha hf hfg hlo hb (Restore.physical_active p tag m i)
  have he : atIndex p tag k.1.val = k := Prod.ext
    (Fin.ext (Nat.mod_eq_of_lt k.1.isLt)) rfl
  have hh := h k.1.val
  rw [he] at hh
  exact hh j


theorem selected_bounds (ha : 1 < a) (hf : 0 < f) (hfg : f < g)
    (hlo : 0 < lo) (hb : b ∈ box lo hi) (hβ : 0 < β)
    (hH : 1 ≤ H) (hu : β ≤ H) (hl : 1 ≤ H * β) (he : E ≤ H)
    (hr : g*hi*a ≤ H) (hs : (g*hi*a)^2 ≤ H) (k : K p Bool) :
    Bounds (EdgeSampling.base β E a f g b k) H (f*lo) := by
  have hp := mul_pos hf hlo
  refine ⟨hH,hβ,hu,hl,he,hp,fun j => (active_rate ha hf hfg hlo hb k j).1,?_,?_⟩
  · intro j
    obtain ⟨ht,hh⟩ := active_rate ha hf hfg hlo hb k j
    exact (abs_of_pos (hp.trans_le ht)).trans_le (hh.trans hr)
  · intro j
    obtain ⟨ht,hh⟩ := active_rate ha hf hfg hlo hb k j
    exact (pow_le_pow_left₀ (hp.le.trans ht) hh 2).trans hs


theorem apertures (ht : D < T) (hδ : 0 < δ) (hξ : 0 < ξ) (H : ℝ) :
    ∃ d ν : ℝ, Aperture D H T δ d ν ξ := by
  let ν := ξ * δ / 3
  have hv : 0 < ν := by unfold ν; positivity
  let C := ceiling H * activeSpeed (ceiling H) T
  let d := min δ (ν / (|C|+1))
  have hd : 0 < d := lt_min hδ (by positivity)
  have hm := (le_div_iff₀ (show 0 < |C|+1 by positivity)).mp
    (show d ≤ ν / (|C|+1) from min_le_right ..)
  refine ⟨d,ν,ht,hδ,hd,min_le_left ..,hv,by unfold ν; linarith,?_⟩
  exact (mul_le_mul_of_nonneg_right ((le_abs_self C).trans
    (le_add_of_nonneg_right zero_le_one)) hd.le).trans ((mul_comm ..).trans_le hm)

end Kirchhoff.Unified.Stage.Ideal
