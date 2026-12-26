module

public import Weights.ClusterCurvature
public import Weights.ClusterWeights
public import Weights.ClusterScaled

@[expose] public section

/-!
# Window bounds for the packet solutions

The constants are the constants of the finite-mode estimates. All sums
and derivatives refer to the true spectral average.
-/

noncomputable section

namespace Kirchhoff.Weights.Cluster

open Set MeasureTheory Finset
open Damping.Arcs (boost ceiling_ge)

variable {ι : Type*} [Fintype ι] {Ω : ι → Type*}
  [∀ j, TopologicalSpace (Ω j)] [∀ j, CompactSpace (Ω j)]
  [∀ j, MeasurableSpace (Ω j)] [∀ j, OpensMeasurableSpace (Ω j)]
  {ν : ∀ j, Measure (Ω j)} [∀ j, IsProbabilityMeasure (ν j)]
  {β H T t r : ℝ} {p : Curves Ω} {Z : ℝ → Curves Ω}
  {W : ι → ℝ} {z : Curves Ω}

namespace Profile

theorem initial (b : Profile ν β H T W p) (he : energy ν β 0 z ≤ H) :
    load ν β W z ≤ Damping.Arcs.ceiling H *
      ∑ j, W j * (position2 ν z j + velocity2 ν z j) := by
  rw [load, Finset.mul_sum]
  refine sum_le_sum ?_
  intro j _
  rw [mul_left_comm, mul_add (Damping.Arcs.ceiling H)]
  exact mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_right (b.coeff_le he) (position2_nonneg ν z j))
    (le_mul_of_one_le_left (velocity2_nonneg ν z j) (b.one.trans (ceiling_ge b.pos.le))))
    (b.weight j)

theorem packet_budget (b : Profile ν β H T W p) (h : OnArc ν β p Z (Icc 0 T))
    (he : energy ν β 0 (Z 0) ≤ H) (hw : boost H T * load ν β W (Z 0) ≤ 1)
    (ht : t ∈ Icc 0 T) :
    (∑ j, (H+W j) * (position2 ν (Z t) j + velocity2 ν (Z t) j)) ≤
    Damping.Arcs.ceiling H :=
  (b.shifted ((h.energy_le b.damp ht).trans he)).trans
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl ((b.load_bound h he hw ht).trans hw))
      b.pos.le)

theorem curvature_bound (b : Profile ν β H T W p) (h : OnArc ν β p Z (Icc 0 T))
    (he : energy ν β 0 (Z 0) ≤ H) (hw : boost H T * load ν β W (Z 0) ≤ 1)
    (hsq : ∀ j, ∀ᵐ q ∂ν j, (p j q).1^2 ≤ H + W j)
    (hd : ∀ j, ∀ᵐ q ∂ν j, |(p j q).2| ≤ 2*|(p j q).1|)
    (ht : t ∈ Icc 0 T) :
    |curvature ν β p (Z t)| ≤
      2*(Damping.Arcs.ceiling H + 1) * Damping.Arcs.ceiling H := by
  have hc := b.control h he hw
  have hC := hc.pos
  unfold curvature
  refine (abs_sum_le_sum_abs ..).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (b.packet_budget h he hw ht) (by positivity))
  rw [Finset.mul_sum]
  refine sum_le_sum ?_
  intro j _
  exact (curvatureAt_bound ν p (Z t) j hc.one (hc.abs ht) (hsq j) (hd j)).trans_eq
    (mul_assoc _ _ _)

theorem dissipation_bound (b : Profile ν β H T W p) (h : OnArc ν β p Z (Icc 0 T))
    (he : energy ν β 0 (Z 0) ≤ H) (hw : boost H T * load ν β W (Z 0) ≤ 1)
    (hr : 0 ≤ r) (hd : ∀ j, ∀ᵐ q ∂ν j, (p j q).2 ≤ 2*r*(H+W j))
    (ht : t ∈ Icc 0 T) :
    dissipation ν p (Z t) ≤ 4 * Damping.Arcs.ceiling H * r := by
  change 2 * (∑ j, damping2 ν p (Z t) j) ≤ _
  have ht' := mul_le_mul_of_nonneg_left (b.packet_budget h he hw ht)
    (show 0 ≤ 2*r by positivity)
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left ht' zero_le_two).trans_eq (by ring))
  refine mul_le_mul_of_nonneg_left ?_ zero_le_two
  rw [Finset.mul_sum]
  refine sum_le_sum ?_
  intro j _
  have hp : ∀ᵐ q ∂ν j, |(p j q).2| ≤ 2*r*(H+W j) := by
    filter_upwards [hd j,b.damp j] with q hq hq'
    exact (abs_of_nonneg hq').trans_le hq
  exact (le_abs_self _).trans ((damping2_bound ν p (Z t) j hp).trans_eq (mul_assoc _ _ _))

theorem loss_bound (b : Profile ν β H T W p) (h : OnArc ν β p Z (Icc 0 T))
    (he : energy ν β 0 (Z 0) ≤ H) (hw : boost H T * load ν β W (Z 0) ≤ 1)
    (hr : 0 ≤ r) (hd : ∀ j, ∀ᵐ q ∂ν j, (p j q).2 ≤ 2*r*(H+W j))
    (ht : t ∈ Icc 0 T) :
    0 ≤ loss ν p Z 0 t ∧ loss ν p Z 0 t ≤ 4 * Damping.Arcs.ceiling H * T * r := by
  have hg := h.mono (Icc_subset_Icc_right ht.2)
  refine ⟨hg.loss_nonneg ht.1 b.damp,?_⟩
  have hh := hg.loss_le ht.1
    (fun _ hs => b.dissipation_bound h he hw hr hd (Icc_subset_Icc_right ht.2 hs))
  rw [sub_zero] at hh
  have hC := (b.control h he hw).pos
  exact hh.trans ((mul_le_mul_of_nonneg_right ht.2 (by positivity)).trans_eq (by ring))

end Profile

/-- Physical estimates required for the history kernel on each flight. -/
theorem physical_of_profiles {N : ℕ} {D : ℕ → ℝ} {W : ℕ → ι → ℝ}
    {p : ℕ → Curves Ω} {Z : ℕ → ℝ → Curves Ω}
    (hD : ∀ i, D i ∈ Icc 0 T)
    (hb : ∀ i, Profile ν β H T (W i) (p i))
    (hz : ∀ i, OnArc ν β (p i) (Z i) (Icc 0 T))
    (he : ∀ i, energy ν β 0 (Z i 0) ≤ H)
    (hw : ∀ i, boost H T * load ν β (W i) (Z i 0) ≤ 1) :
    Physical (max T (Damping.Arcs.ceiling H)) N D
      (fun i u => coefficient ν β (Z i u)) := by
  have hc := fun i => ((hb i).control (hz i) (he i) (hw i)).enlarge
    (le_max_right T (Damping.Arcs.ceiling H))
  have hi (i : ℕ) : Icc 0 (D i) ⊆ Icc 0 T := Icc_subset_Icc_right (hD i).2
  exact ⟨fun i => (hD i).1, fun i => (hc i).continuousOn.mono (hi i),
    fun i _ => (hD i).2.trans (le_max_left _ _),fun i _ _ hu => (hc i).abs (hi i hu),
    fun i _ _ hu _ hv => (hc i).increment (hi i hu) (hi i hv)⟩

end Kirchhoff.Weights.Cluster
