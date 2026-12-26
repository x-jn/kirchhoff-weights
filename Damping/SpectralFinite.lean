module

public import Damping.SpectralOutcome
public import Damping.SpectralPassage
public import Damping.SpectralPrefixExtract
public import Damping.UniquenessExtraction

@[expose] public section

/-!
# From finite prefix estimates to an operator counterexample

The hypotheses concern the finite curves only. The common time,
limiting trajectory, all data moments and the obstruction in each
model are conclusions.
-/

noncomputable section
namespace Damping.Clusters.Narrow
open MeasureTheory Set Filter Kirchhoff.Cascade Kirchhoff.Weights.Cluster
open Damping.Spectral Damping.SpectralTail

variable {Y H : Type*} [MeasurableSpace Y] {ν : Measure Y}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {U : H ≃ₗᵢ[ℝ] Lp ℝ 2 ν} {ω : Y → ℝ} {γ φ : ℝ → ℝ}
  {c r d : Label → ℝ} {β : ℝ} {A : H →ₗ.[ℝ] H}
  (F : Narrow Label U ω γ c r)
  (hβ : β ≤ 1) (hd : ∀ i, d i ∈ phaseWindow γ (c i) (r i))
  {E δ B C μ R a M : ℝ} {ℓ p : ℕ → ℝ} {b b' : Label → ℝ} {k : ℕ}

theorem example_of_prefixes (hA : IsSelfAdjoint A) (hnn : Nonnegative A)
    (hU : Represents A U ω) (hβ₀ : 0 < β) (hE : 0 < E) (hδ : δ ≤ E / 2)
    (hφ : Weight φ) (hfin : Converges γ φ)
    (hR : 1 ≤ R) (ha : 1 < a) (hM : 1 ≤ M) (hμ : 0 < μ) (hC : 0 ≤ C)
    (hk : 1 ≤ k) (hshift : M ≤ a ^ (k-1))
    (hcap : ∀ i, F.windows.hi i ≤ M * Waits.freq R a i.1)
    (hdiv : Tendsto p atTop atTop)
    (hfreq : ∀ j, ∀ i ∈ activeAt j, p j ≤ F.windows.lo i)
    (hℓ : ∀ j, 0 < ℓ j) (hb₀ : ∀ i, 0 ≤ b' i)
    (hb : ∀ i, 3 * b i ≤ b' i)
    (hmom : ∀ q : ℕ, Summable (fun i => F.windows.hi i ^ q * b' i))
    (hsmall : 2 * (∑' i, b' i) ^ 2 ≤ retained E β / 2)
    (P : ∀ n, F.Prefix hβ hd E δ B ℓ b (4*(n+1)))
    (hpre : Prefix.Prepared P C μ (Waits.long γ φ (Waits.tail γ φ) R a M k)) :
    OperatorExample hA hnn γ φ (δ / β ^ 2) := by
  let s (n : ℕ) := (P n).τ (4*(n+1))
  have hs (n : ℕ) : s n ∈ Icc 0 B := (P n).end_mem hℓ
  obtain ⟨ψ,hψ,τ,T,g,_,hτ,h₀,hz,hh,hlim,hN₀,hN,hZ,hG,hm,hpass,hinit,hret,hzero⟩ :=
    F.extract_chains hβ hd (I := fun n => (P n).I) (W := fun n => (P n).W)
      (s := s) (τN := fun n => (P n).τ) (A := activeAt) (b := b') (δ := δ)
      hβ₀.le hE.le hs (fun n => (P n).arc) (fun n => (P n).initial)
      (fun n => (P n).terminal) (fun n => (P n).flat) (fun n => (P n).start)
      (Prefix.eventual_time P hℓ) (Prefix.eventual_gap P hℓ) hb₀
      (Prefix.eventual_passive P hb)
  let y := fun n => stopped (P (ψ n)).I (P (ψ n)).W (hs (ψ n)).1
  let z := fun t => mark (g t)
  let h := fun t => deviation (g t)
  have hc := Prefix.Prepared.subsequence P hpre (fun n => (hs n).1) hψ
  obtain ⟨hT,_,_,hp,hq,_,hdata,hout⟩ := F.passage_data hβ hd
    (z := z) (h := h) (Z := fun n t => mark (y n t)) (G := fun n t => deviation (y n t))
    (τN := fun n => (P (ψ n)).τ) (A := activeAt) (b := b')
    hA hnn hU hβ₀ hE hδ hdiv hτ h₀ hz hh hlim hN₀ hN hZ hG hm hpass hfreq
    hb₀ hmom hsmall hinit hret hzero .F hφ hfin hR ha hM hμ hC hk hshift hcap hc
  exact ⟨Real.sqrt β * T,hT,physicalU F.windows β (fun t => F.X hβ hd (z t) (h t)),
    physicalV F.windows β (fun t => F.V hβ hd (z t) (h t)),hp,hq,hdata,hout⟩

end Damping.Clusters.Narrow
