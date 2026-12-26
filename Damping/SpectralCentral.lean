module

public import Damping.SpectralReadings
public import Weights.ClusterCentralPrefix

@[expose] public section

/-!
# Scalar matching conditions for the finite cluster problem

All prefixes at a fixed physical scale use the same marked frequencies.
The labels, outgoing counts and section variables may vary with the
prefix. The estimate on an initial coefficient starts at a prefix
length that may depend on the label.
-/

noncomputable section
namespace Damping.Clusters

open Set MeasureTheory Filter Kirchhoff.Cascade
open Kirchhoff.Weights.Cluster (CentralPrefix)
open Damping.Waits (freq short long tail ups)
open Kirchhoff.Unified

variable {Y V : Type*} [MeasurableSpace Y] {ν : Measure Y}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {U : V ≃ₗᵢ[ℝ] Lp ℝ 2 ν} {ω : Y → ℝ} {γ : ℝ → ℝ} {c : Label → ℝ}
    {a R β T : ℝ} {Z S W : ℕ → ℝ}

def CentralFamily (J : ℕ) (t E α : ℝ) (hs : Stage.Schedule a R Z S W)
    (F : Narrow Label U ω γ c (fun i => freq R a i.1))
    (hb : 0 < β) (hβ : β ≤ 1) (hT : 0 ≤ T) : Prop :=
  ∃ d : Label → ℝ, ∃ hd : ∀ i, d i ∈ phaseWindow γ (c i) (freq R a i.1),
    ∃ v : ∀ n, CentralPrefix (4*(n+1)) J t E α hs F hb hβ hT hd,
      ∃ A : ℝ, 0 ≤ A ∧ ∃ η : ℝ, 0 < η ∧
        ∀ i : Label, 1 ≤ i.1 → i ≠ (1,.F) → ∀ᶠ n in atTop, ∀ hi : i ∈ (v n).K,
          let z := (v n).nodes.base 0 ⟨i,hi⟩
          z.1 ^ 2 + z.2 ^ 2 ≤ (A * Real.exp (-η * W (i.1-1))) ^ 2

def CentralAt (U : V ≃ₗᵢ[ℝ] Lp ℝ 2 ν) (ω : Y → ℝ)
    (γ φ : ℝ → ℝ) (a M L : ℝ) (k K : ℕ) (Ω₀ : Label → ℝ) (C₀ : ℝ) : Prop :=
    ∃ α β E t T : ℝ, ∃ J : ℕ, 0 < α ∧ ∃ hb : 0 < β, ∃ hβ : β ≤ 1,
      0 < E ∧ 0 < t ∧ ∃ hT : 0 ≤ T, ∃ᶠ R : ℝ in atTop,
        let S := short γ R a M
        let W := long γ φ (tail γ φ) R a M k
        let Z := ups γ R a M
        let r := fun i : Label => freq R a i.1
        ∀ hs : Stage.Ready a R α Z S W K,
        ∀ c : Label → ℝ, (∀ i, |c i - R * Ω₀ i| ≤ C₀) →
          ∀ N : Narrow Label U ω γ c r, N.Readings φ a R M L k →
            CentralFamily J t E α hs.toSchedule N hb hβ hT

def CentralConstruction (U : V ≃ₗᵢ[ℝ] Lp ℝ 2 ν) (ω : Y → ℝ)
    (γ φ : ℝ → ℝ) (a M L : ℝ) (k K : ℕ) (Ω₀ : Label → ℝ) : Prop :=
  ∀ C₀ : ℝ, 0 < C₀ → CentralAt U ω γ φ a M L k K Ω₀ C₀

end Damping.Clusters
