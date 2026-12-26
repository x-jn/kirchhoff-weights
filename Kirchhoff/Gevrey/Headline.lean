module

public import Kirchhoff.Gevrey.Main

@[expose] public section

/-!
# The simultaneous conclusions in physical variables

The common radius bounds also cover the smooth weak trace. Its sine
coordinates are the limits of every energy coordinate. The conserved
energy bounds the path in the energy space, so these coordinate limits
determine weak convergence. The logarithmic exponent is fixed before
the data are chosen.
-/

namespace Kirchhoff

open Set Filter
open scoped Topology ContDiff
open Gevrey.Scale (PhiData ExactOrder WeightedData)

/-- One classical string for each logarithmic order above one. The same
wave and weak terminal pair work for every Gevrey order and radius. -/
theorem gevrey_string (p : ℝ) (hp : 1 < p) :
    ∃ (T : ℝ) (u₀ u₁ : ℝ → ℝ) (u : ℝ → ℝ → ℝ) (f g : ℝ → ℝ),
      SmoothBreakdown T u₀ u₁ u ∧
      (∀ t ∈ Ico 0 T, doubledEnergy u t = 2002000) ∧
      (ContDiff ℝ ∞ f ∧ ContDiff ℝ ∞ g) ∧
      (f 0 = 0 ∧ f Real.pi = 0 ∧ g 0 = 0 ∧ g Real.pi = 0) ∧
      (∀ b : ℝ, InDomain b f ∧ InDomain b g) ∧
      (∀ n : ℕ,
        Tendsto (fun t => freq n * coeff (u t) n) (𝓝[<] T) (𝓝 (freq n * coeff f n)) ∧
        Tendsto (fun t => coeff (velocity u t) n) (𝓝[<] T) (𝓝 (coeff g n))) ∧
      (∀ t ∈ Ico 0 T, 1001000 ≤ doubledEnergy u t -
        ((∫ y in Ioo 0 Real.pi, g y ^ 2) + strain f + strain f ^ 2 / 2)) ∧
      (∀ r : ℕ → ℝ, Tendsto r atTop (𝓝[<] T) → ∀ a b : ℕ → ℝ,
        Summable (fun n => a n ^ 2 + b n ^ 2) →
          ¬ Tendsto (fun k => ∑' n, energyDiff u (r k) a b n) atTop (𝓝 0)) ∧
      (∀ s : ℝ, 0 < s →
        (∀ t ∈ Ico 0 T, Sobolev.ordinarySq (1 + s) (u t) +
          Sobolev.ordinarySq s (velocity u t) ≠ ⊤) ∧
        Tendsto (fun t => Sobolev.pairNorm s (u t) (velocity u t)) (𝓝[<] T) atTop) ∧
      (∀ σ : ℝ, 0 < σ → ∃ c > 0, ∃ C > 0, ∀ᶠ t in 𝓝[<] T,
        let z := normSq (1/2 + σ) (u t) + normSq σ (velocity u t)
        0 < z ∧ c * (1 / (T-t)) ^ (1 / (p-1) : ℝ) ≤ Real.log z ∧
          Real.log z ≤ C * (1 / (T-t)) ^ (1 / (p-1) : ℝ)) ∧
      (∀ s : ℝ, 1 < s → ∀ r : ℝ, 0 < r → GevreyData s r u₀ u₁ ∧
        (∀ t ∈ Ico 0 T, GevreyData s r (u t) (velocity u t)) ∧ GevreyData s r f g) ∧
      (∃ r R : ℝ, 0 < r ∧ r < R ∧
        (PhiData p r u₀ u₁ ∧ (∀ t ∈ Ico 0 T, PhiData p r (u t) (velocity u t)) ∧
          PhiData p r f g) ∧
        ∀ d ≥ R, ¬ PhiData p d u₀ u₁ ∧
          (∀ t ∈ Ico 0 T, ¬ PhiData p d (u t) (velocity u t)) ∧ ¬ PhiData p d f g) ∧
      ExactOrder p u₀ u₁ ∧ (∀ t ∈ Ico 0 T, ExactOrder p (u t) (velocity u t)) ∧
      ExactOrder p f g ∧
      (∀ t ∈ Ico 0 T, ∀ W : ℕ → ℝ, (∀ n, 0 ≤ W n) →
        (WeightedData W (u t) (velocity u t) ↔ WeightedData W u₀ u₁)) := by
  obtain ⟨T,u₀,u₁,u,hs,f,g,hf,hg,hSob,ht,⟨r,hr,h₀,h₁,h₂⟩,R,hR,hb⟩ := gevrey_log_family p hp
  obtain ⟨b₀,b₁,b₂⟩ := hb R le_rfl
  have hlt : r < R := lt_of_not_ge fun h => (hb r h).1 h₀
  refine ⟨T,u₀,u₁,u,f,g,hs,?_,hf.smooth,hf.boundary,hf.domains,hf.limits,?_,?_,hSob,ht,hg,
    ⟨r,R,hr,hlt,⟨h₀,h₁,h₂⟩,hb⟩,Gevrey.Scale.order_iff h₀ hr hR b₀,
    fun t h => Gevrey.Scale.order_iff (h₁ t h) hr hR (b₁ t h),
    Gevrey.Scale.order_iff h₂ hr hR b₂,fun _ h _ hw => Gevrey.Scale.weighted_iff hs.smooth h hw⟩
  · intro t h
    exact (hf.energy t h).trans (by norm_num)
  · intro t h
    exact le_trans (by norm_num) (hf.defect.2 t h)
  · intro v hv a b hab h
    have ha : Summable (fun n => a n ^ 2) :=
      Summable.of_nonneg_of_le (fun _ => sq_nonneg _)
        (fun _ => le_add_of_nonneg_right (sq_nonneg _)) hab
    have hb' : Summable (fun n => b n ^ 2) :=
      Summable.of_nonneg_of_le (fun _ => sq_nonneg _)
        (fun _ => le_add_of_nonneg_left (sq_nonneg _)) hab
    let w : EnergySeq × EnergySeq :=
      (⟨a, mem_energySeq_iff.mpr ha⟩, ⟨b, mem_energySeq_iff.mpr hb'⟩)
    obtain ⟨z,hz⟩ := Dirichlet.coordinates.surjective w
    have hv' : Ico 0 T ∈ Filter.map v atTop := hv (Ico_mem_nhdsLT hs.positive)
    apply hf.noStrong v hv z
    apply tendsto_map'_iff.mp
    apply (Dirichlet.physicalPath_tendsto_iff hs.smooth.energy_domains hv' z).mpr
    rw [hz]
    exact tendsto_map'_iff.mpr h

end Kirchhoff
