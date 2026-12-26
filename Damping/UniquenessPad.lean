module

public import Damping.SpectralReconstruction
public import Weights.ClusterPackets

@[expose] public section

/-!
# Zero extension of a finite cluster trajectory

Labels outside the finite family are given the zero curve on their own
parameter balls. The probability moments and the full equation along
each physical frequency are preserved exactly.
-/

noncomputable section
namespace Damping.Clusters.Narrow

open MeasureTheory Set Filter Kirchhoff.Weights Kirchhoff.Weights.Cluster
open scoped Topology

variable {ι Y H α : Type*} [MeasurableSpace Y] {ν : Measure Y}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {U : H ≃ₗᵢ[ℝ] Lp ℝ 2 ν} {ω : Y → ℝ} {γ : ℝ → ℝ} {c r d : ι → ℝ}
  {β : ℝ} (F : Narrow ι U ω γ c r) (hβ : β ≤ 1)
  (hd : ∀ i, d i ∈ phaseWindow γ (c i) (r i))

open scoped Classical

section Pad

variable {Ω : ι → Type*} [∀ i, TopologicalSpace (Ω i)] (K : Finset ι)

def pad (g : Curves (fun i : K => Ω i.val)) : Curves Ω :=
  fun i => if hi : i ∈ K then g ⟨i,hi⟩ else 0

@[simp] theorem pad_in (g : Curves (fun i : K => Ω i.val)) (i : ι) (hi : i ∈ K) :
    pad (Ω := Ω) K g i = g ⟨i,hi⟩ := dite_eq_left hi

@[simp] theorem pad_out (g : Curves (fun i : K => Ω i.val)) (i : ι) (hi : i ∉ K) :
    pad (Ω := Ω) K g i = 0 := dite_eq_right hi

theorem pad_continuous {J : Set ℝ} {g : ℝ → Curves (fun i : K => Ω i.val)}
    (hg : ContinuousOn g J) (i : ι) : ContinuousOn (fun t => pad (Ω := Ω) K (g t) i) J := by
  by_cases hi : i ∈ K
  · simp only [pad_in K _ i hi]
    exact (continuous_apply (⟨i,hi⟩ : K)).comp_continuousOn hg
  simp only [pad_out K _ i hi]
  exact continuousOn_const

theorem sum_pad (f : ∀ i, C(Ω i, Pair) → ℝ) (hf : ∀ i, f i 0 = 0)
    (g : Curves (fun i : K => Ω i.val)) :
    (∑' i, f i (pad (Ω := Ω) K g i)) = ∑ i : K, f i.val (g i) := by
  have hz : ∀ i ∉ K, f i (pad (Ω := Ω) K g i) = 0 :=
    fun i hi => by rw [pad_out K _ _ hi, hf]
  rw [tsum_eq_sum hz, ← Finset.sum_coe_sort]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [pad_in K _ i.val i.property]

end Pad

abbrev centres (β : ℝ) (γ : ℝ → ℝ) (d : ι → ℝ) (K : Finset ι) (i : K) :=
  spectralParam β γ (d i.val)

abbrev partialCurves (β : ℝ) (γ : ℝ → ℝ) (d r : ι → ℝ) (K : Finset ι) :=
  Packets (centres β γ d K) (fun i => r i.val)

abbrev truncatedLaw (K : Finset ι) (i : K) :=
  F.windows.law (F.curve hβ hd) i.val

variable (K : Finset ι)

theorem strain_pad (g : partialCurves β γ d r K) :
    F.strainSum hβ hd 0 (pad K g) = strain (F.truncatedLaw hβ hd K) 0 g := by
  exact sum_pad (Ω := Balls β γ d r) K
    (fun i h => moment (F.windows.law (F.curve hβ hd) i) 0 (first h))
    (fun i => by simp [moment]) g

theorem kinetic_pad (g : partialCurves β γ d r K) :
    F.kineticSum hβ hd 0 (pad K g) = kinetic (F.truncatedLaw hβ hd K) 0 g := by
  exact sum_pad (Ω := Balls β γ d r) K
    (fun i h => moment (F.windows.law (F.curve hβ hd) i) 0 (second h))
    (fun i => by simp [moment]) g

theorem motion_pad {J : Set ℝ} {g : ℝ → partialCurves β γ d r K}
    (hg : OnArc (F.truncatedLaw hβ hd K) β
      (phase (centres β γ d K) (fun i => r i.val) 1) g J) :
    F.Motion hβ hd J 0 (fun s => pad K (g s)) := by
  intro i x t ht
  let q := F.curve hβ hd i x
  by_cases hi : i ∈ K
  · have h := hg.pointwise ht (⟨i,hi⟩ : K) q
    simpa only [Pi.zero_apply, zero_add, pad_in K _ _ hi, F.strain_pad hβ hd K, phase,
      ContinuousMap.coe_mk, mul_one, coefficient] using h
  simp only [Pi.zero_apply, zero_add, pad_out K _ _ hi, zero_apply,
    Prod.fst_zero, Prod.snd_zero, mul_zero, sub_zero]
  exact hasDerivWithinAt_const _ _ _

end Damping.Clusters.Narrow
