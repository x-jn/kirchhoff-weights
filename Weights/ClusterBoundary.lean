module

public import Weights.ClusterPackets
public import Weights.ClusterFeedback

@[expose] public section

/-!
# Matching the nonlinear packet arcs at a central fixed point

Start each flight with the central pair plus its causal correction.
At the endpoint the actual position and all but one actual central
velocity are prescribed by the section coordinates. The scalar loss
constraint and the crossing margins determine the missing velocity.
-/

noncomputable section

namespace Kirchhoff.Weights.Cluster

open MeasureTheory Set

variable {ι : Type*} [Fintype ι] {σ : ι → Param} {r : ι → ℝ}
  {ν : ∀ j, Measure (Band (σ j) (r j))} [∀ j, IsProbabilityMeasure (ν j)]
  {β : ℝ} {ρ D : ℕ → ℝ} {c : ℕ → ℝ → ℝ} {N i : ℕ}

theorem OnArc.step_packet (h : Regular (packed ρ D c)) (hD : 0 < D i)
    {Z : ℝ → Packets σ r} (hz : OnArc ν β (phase σ r (ρ i)) Z (Icc 0 (D i)))
    (he : ∀ u ∈ Icc 0 (D i), c i u = coefficient ν β (Z u))
    (j : ι) (q : Band (σ j) (r j)) :
    step h q i (Z 0 j q) = Z (D i) j q := by
  refine step_eq_endpoint (Y := fun u => Z u j q) h hD
    (fun _ ht => (hz.pointwise ht j q).continuousWithinAt) ?_
  intro u hu
  rw [he _ (Ico_subset_Icc_self hu)]
  apply (hz.pointwise (Ico_subset_Icc_self hu) j q).mono_of_mem_nhdsWithin
  exact Filter.mem_of_superset (Icc_mem_nhdsGE hu.2) (Icc_subset_Icc_left hu.1)

theorem OnArc.end_packet (h : Regular (packed ρ D c)) (hD : 0 < D i)
    {Z : ℝ → Packets σ r} (hz : OnArc ν β (phase σ r (ρ i)) Z (Icc 0 (D i)))
    (he : ∀ u ∈ Icc 0 (D i), c i u = coefficient ν β (Z u))
    {z : ι → Pair} {g : Packets σ r} (h0 : Z 0 = assemble z g) :
    Z (D i) = assemble (nextCentral h σ i z)
      (nextDeviation h i z g) := by
  funext j
  apply ContinuousMap.ext
  intro q
  rw [assemble_apply, ← hz.step_packet h hD he, h0, assemble_apply]
  change _ = nextCentral h σ i z j +
    (step h q i (z j + g j q) - nextCentral h σ i z j)
  abel

theorem OnArc.end_central (h : Regular (packed ρ D c)) (hD : 0 < D i)
    {Z : ℝ → Packets σ r} (hz : OnArc ν β (phase σ r (ρ i)) Z (Icc 0 (D i)))
    (he : ∀ u ∈ Icc 0 (D i), c i u = coefficient ν β (Z u))
    {z w : ι → Pair} (h0 : Z 0 = assemble z (reconstructed h σ r w i)) :
    central (Z (D i)) = nextCentral h σ i z := by
  have hc : central (Z 0) = z := by
    rw [h0,central_reconstructed]
  funext j
  change Z (D i) j (centre σ r j) = _
  rw [← hz.step_packet h hD he, show Z 0 j (centre σ r j) = z j from congrFun hc j]
  rfl

/-- The compatibility identities are scalar section equations, including
one scalar energy with the true integrated dissipation. They suffice
to recover every spectral component, even on continuous spectrum. -/
theorem packet_matching (h : Regular (packed ρ D c))
    (hD : ∀ i < N, 0 < D i) (z : ℕ → ι → Pair) (Z : ℕ → ℝ → Packets σ r)
    (low : ℕ → ι) (θ : ℕ → ℝ)
    (hZ : ∀ i < N, OnArc ν β (phase σ r (ρ i)) (Z i) (Icc 0 (D i)))
    (hc : ∀ i < N, ∀ u ∈ Icc 0 (D i), c i u = coefficient ν β (Z i u))
    (h0 : ∀ i < N, Z i 0 = assemble (z i) (reconstructed h σ r (z 0) i))
    (hx : ∀ i < N, (z (i+1) (low i)).1 = (central (Z i (D i)) (low i)).1)
    (hz : ∀ i < N, ∀ j, j ≠ low i → z (i+1) j = central (Z i (D i)) j)
    (he : ∀ i < N, energy ν β (z (i+1)) (reconstructed h σ r (z 0) (i+1)) +
      loss ν (phase σ r (ρ i)) (Z i) 0 (D i) =
      energy ν β (z i) (reconstructed h σ r (z 0) i))
    (hθ : ∀ i < N, (θ i)^2 = 1)
    (hs : ∀ i < N, ‖reconstructed h σ r (z 0) (i+1) (low i)‖ ≤
      θ i * (z (i+1) (low i)).2)
    (ht : ∀ i < N, ‖reconstructed h σ r (z 0) (i+1) (low i)‖ ≤
      θ i * (central (Z i (D i)) (low i)).2) :
    (∀ i ≤ N, ∀ j, z i j = transfer h (σ j) i (z 0 j)) ∧
    (∀ i < N, Z i (D i) =
      assemble (z (i+1)) (reconstructed h σ r (z 0) (i+1))) ∧
    (∀ i, i+1 < N → Z i (D i) = Z (i+1) 0) := by
  have hcentral := fun i hi => (hZ i hi).end_central h (hD i hi) (hc i hi) (h0 i hi)
  have hfull := fun i hi => (hZ i hi).end_packet h (hD i hi) (hc i hi) (h0 i hi)
  have ho := orbith ν (β := β) (N := N) h z low θ
    (fun i hi => by rw [← hcentral i hi]; exact hx i hi)
    (fun i hi => by rw [← hcentral i hi]; exact hz i hi)
    (fun i hi => by
      have hh := (hZ i hi).energy_balance (hD i hi).le
      rw [hfull i hi, h0 i hi, energy_assemble, energy_assemble] at hh
      exact add_right_cancel ((he i hi).trans hh.symm))
    hθ hs (fun i hi => by rw [← hcentral i hi]; exact ht i hi)
  have hfinish (i : ℕ) (hi : i < N) :
      Z i (D i) = assemble (z (i+1)) (reconstructed h σ r (z 0) (i+1)) := by
    funext j
    apply ContinuousMap.ext
    intro q
    rw [← (hZ i hi).step_packet h (hD i hi) (hc i hi), h0 i hi, assemble_apply,
      assemble_apply, (ho i hi.le j).2 q, (ho (i+1) hi j).2 q]
    rfl
  exact ⟨fun i hi j => (ho i hi j).1, hfinish,
    fun i hi => (hfinish i (by omega)).trans (h0 (i+1) hi).symm⟩

end Kirchhoff.Weights.Cluster
