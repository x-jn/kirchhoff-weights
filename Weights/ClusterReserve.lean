module

public import Weights.ClusterLayout
public import Weights.ClusterSection

@[expose] public section

/-!
# Energy on a flat initial packet

At node zero the reconstructed corrections vanish. The finite
section's reserve is exactly the packet reserve, for every choice of
the probability measures on the compact windows.
-/

noncomputable section

namespace Kirchhoff.Weights.Cluster

open Set MeasureTheory Finset

variable {ι : Type*} [Fintype ι] {σ : ι → Param} {r : ι → ℝ}
  (ν : ∀ j, Measure (Band (σ j) (r j))) [∀ j, IsProbabilityMeasure (ν j)]
  {β H : ℝ}

theorem flat_energy (β : ℝ) (z : ι → Pair) :
    energy ν β z 0 = (∑ i, (z i).2^2) + β * (∑ i, (z i).1^2) +
      (1/2)*(∑ i, (z i).1^2)^2 := by
  simp [energy,kinetic,strain,potential,moment,add_assoc]

theorem flat_amplitude (z : ι → Pair) (hH : 1 ≤ H) (hb : 1 ≤ H * β)
    (he : energy ν β z 0 ≤ H) (j : ι) : ‖z j‖ ≤ H := by
  have hH' := zero_le_one.trans hH
  rw [flat_energy] at he
  have hx : (z j).1^2 ≤ ∑ i, (z i).1^2 :=
    single_le_sum (fun i _ => sq_nonneg (z i).1) (mem_univ j)
  have hv : (z j).2^2 ≤ ∑ i, (z i).2^2 :=
    single_le_sum (fun i _ => sq_nonneg (z i).2) (mem_univ j)
  have hm : (z j).1^2 + (z j).2^2 ≤ H^2 := by
    linarith only [hx,hv,mul_le_mul_of_nonneg_left he hH',
      mul_le_mul_of_nonneg_right hH ((sq_nonneg _).trans hv),
      mul_le_mul_of_nonneg_right hb ((sq_nonneg _).trans hx),
      mul_nonneg hH' (sq_nonneg (∑ i, (z i).1^2))]
  rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs]
  have h (x : ℝ) (hp : x^2 ≤ H^2) : |x| ≤ H := by
    simpa only [Real.sqrt_sq_eq_abs,abs_of_nonneg hH'] using Real.sqrt_le_sqrt hp
  exact max_le (h _ (le_trans (le_add_of_nonneg_right (sq_nonneg _)) hm))
    (h _ (le_trans (le_add_of_nonneg_left (sq_nonneg _)) hm))

theorem Candidate.seed_le (w : Candidate σ r) (low : ℕ → ι) {θ : ℕ → ℝ}
    (hH : 1 ≤ H) (hb : 1 ≤ H*β) (ht : (θ 0)^2 = 1) (he : w.value 0 ≤ H)
    (hm : energy ν β (replaceV (low 0) (w.base 0) 0) 0 ≤ w.value 0) (j : ι) :
    ‖w.seed ν β low θ j‖ ≤ H := by
  refine flat_amplitude ν _ hH hb ?_ j
  exact (sectionVelocity_energy ν (low 0) (w.base 0) 0 ht
    (add_nonneg (sub_nonneg.mpr hm) (sq_nonneg _))).trans_le he

end Kirchhoff.Weights.Cluster

namespace Kirchhoff.Unified.Stage.Restore.Clock

open Cascade Weights.Cluster MeasureTheory Finset
open scoped Classical

variable {σ : Type} {p M : ℕ} [NeZero p] (c : Clock σ p M)
  {D : support M → Param} {r : support M → ℝ}
  (ν : ∀ j, Measure (Band (D j) (r j))) [∀ j, IsProbabilityMeasure (ν j)]

theorem packet_reserve (h : 0 < c.N) (β : ℝ) (z : c.Path) (κ : ℕ → Packets D r → ℝ)
    {i : ℕ} (hi : i ≤ c.N) :
    energy ν β (replaceV (c.marked h i) ((c.packetPath z κ).base i) 0) 0 =
      c.energyAt z i - c.margin β z i := by
  have ho := c.packetPath_zero h z κ hi
  have hv : ((c.packetPath z κ).base i (c.marked h i)).2 = 0 := by simp [ho]
  rw [← hv,replaceV_self]
  let x : Label → ℝ → ℝ := fun l _ => (c.chart z i l).1
  let v : Label → ℝ → ℝ := fun l _ => (c.chart z i l).2
  have he : c.chart z i (c.omitted i) = 0 := by
    rw [chart,omitted,c.read_low]
    rfl
  have hx : x (c.omitted i) 0 = 0 := by simp [x,he]
  have hv' : v (c.omitted i) 0 = 0 := by simp [v,he]
  have ha := available_eq (t := 0) (β := β) (E := c.energyAt z i) (y := c.chart z i)
    (x := x) (v := v) (c.omitted_mem h hi) hx (fun _ _ _ => rfl)
  have hf : energy ν β ((c.packetPath z κ).base i) 0 =
      Damping.Arcs.energy (support M) β x v 0 := by
    rw [flat_energy,Damping.Arcs.energy,Damping.Arcs.potential,Damping.Arcs.mass,Damping.Arcs.mass]
    change (∑ j : support M, v j.val 0 ^ 2) + β * (∑ j : support M, x j.val 0 ^ 2) +
      (1/2)*(∑ j : support M, x j.val 0 ^ 2)^2 = _
    rw [sum_coe_sort (support M) (fun l => v l 0 ^ 2),sum_coe_sort (support M)
      (fun l => x l 0 ^ 2)]
    ring
  rw [hf,margin,ha,hv']
  ring

end Kirchhoff.Unified.Stage.Restore.Clock
