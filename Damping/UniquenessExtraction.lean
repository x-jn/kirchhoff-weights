module

public import Damping.UniquenessClocks
public import Damping.UniquenessStopped
public import Damping.UniquenessSplit

@[expose] public section

/-!
# Simultaneous extraction of times, central pairs and deviations

All estimates are made on the finite chains. The compactness argument
requires neither a limiting equation nor a separate compactness input
for the nonlinear coefficient.
-/

noncomputable section
namespace Damping.Clusters.Narrow

open MeasureTheory Set Filter Kirchhoff.Weights Kirchhoff.Weights.Cluster Damping.SpectralTail
open scoped Topology

variable {ι Y H α : Type*} [MeasurableSpace Y] {ν : Measure Y}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {U : H ≃ₗᵢ[ℝ] Lp ℝ 2 ν} {ω : Y → ℝ} {γ : ℝ → ℝ} {c r d : ι → ℝ}
  {β : ℝ} (F : Narrow ι U ω γ c r) (hβ : β ≤ 1)
  (hd : ∀ i, d i ∈ phaseWindow γ (c i) (r i))

variable [Countable ι] {B E δ : ℝ} {I : ℕ → Finset ι}
  {W : ∀ n, ℝ → partialCurves β γ d r (I n)}
  {s : ℕ → ℝ} {τN : ℕ → ℕ → ℝ} {A : ℕ → Finset ι} {b : ι → ℝ}

theorem extract_chains
    (hβ₀ : 0 ≤ β) (hE : 0 ≤ E) (hs : ∀ n, s n ∈ Icc 0 B)
    (hW : ∀ n, OnArc (F.truncatedLaw hβ hd (I n)) β (unitPhase β γ d r (I n))
      (W n) (Icc 0 (s n)))
    (he : ∀ n, energy (F.truncatedLaw hβ hd (I n)) β 0 (W n 0) = E)
    (hr : ∀ n, E - δ ≤ energy (F.truncatedLaw hβ hd (I n)) β 0 (W n (s n)))
    (hflat : ∀ n, ∀ i : I n, ∃ z : Pair, ∀ q, W n 0 i q = z)
    (hstart : ∀ n, τN n 0 = 0)
    (hn : ∀ j, ∀ᶠ n in atTop, τN n j ∈ Icc 0 (s n))
    (hgap : ∀ j, ∃ a : ℝ, 0 < a ∧ ∀ᶠ n in atTop, τN n j + a ≤ τN n (j+1))
    (hb₀ : ∀ i, 0 ≤ b i)
    (hp : ∀ j, ∀ᶠ n in atTop, ∀ t ∈ Ico (τN n j) (τN n (j+1)), ∀ i : I n,
      i.val ∉ A j → 3 * ‖W n t i‖ ≤ b i.val) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ τ : ℕ → ℝ, ∃ T : ℝ, ∃ g : ℝ → Curves (Balls β γ d r),
      let z := fun t => mark (g t)
      let h := fun t => deviation (g t)
      let Y := fun n => stopped (I (φ n)) (W (φ n)) (hs (φ n)).1
      let Z := fun n t => mark (Y n t)
      let G := fun n t => deviation (Y n t)
      T ∈ Ioc 0 B ∧ StrictMono τ ∧ τ 0 = 0 ∧
      (∀ i, ContinuousOn (fun t => z t i) (Ico 0 T)) ∧
      (∀ i, ContinuousOn (fun t => h t i) (Ico 0 T)) ∧
      Tendsto τ atTop (𝓝 T) ∧ (∀ᶠ n in atTop, τN (φ n) 0 = 0) ∧
      (∀ j, Tendsto (fun n => τN (φ n) j) atTop (𝓝 (τ j))) ∧
      (∀ a ∈ Ico 0 T, ∀ i,
        TendstoUniformlyOn (fun n t => Z n t i) (fun t => z t i) atTop (Icc 0 a)) ∧
      (∀ a ∈ Ico 0 T, ∀ i,
        TendstoUniformlyOn (fun n t => G n t i) (fun t => h t i) atTop (Icc 0 a)) ∧
      (∀ j, ∀ᶠ n in atTop, F.Motion hβ hd (Icc 0 (τN (φ n) j)) (Z n) (G n)) ∧
      (∀ j, ∀ᶠ n in atTop, ∀ t ∈ Ico (τN (φ n) j) (τN (φ n) (j+1)), ∀ i ∉ A j,
        ‖Z n t i‖ + ‖G n t i‖ ≤ b i) ∧
      (∀ᶠ n in atTop, F.momentEnergy hβ hd (Z n 0) (G n 0) = E) ∧
      (∀ j, ∀ᶠ n in atTop, ∀ t ∈ Icc 0 (τN (φ n) j),
        E - δ ≤ F.momentEnergy hβ hd (Z n t) (G n t)) ∧
      (∀ i, ∀ᶠ n in atTop, G n 0 i = 0) := by
  have hnode (j : ℕ) : ∀ᶠ n in atTop, τN n j ∈ Icc 0 B :=
    (hn j).mono fun n h => ⟨h.1,h.2.trans (hs n).2⟩
  obtain ⟨ψ,hψ,τ,T,hT,hτ,h₀,hlim,hc⟩ := extract_clocks
    ((hs 0).1.trans (hs 0).2) (Eventually.of_forall hstart) hnode hgap
  obtain ⟨χ,hχ,g,hg,hY⟩ := F.extract_stopped hβ hd (I := I ∘ ψ) (s := s ∘ ψ)
    (W := fun n => W (ψ n)) hβ₀ hE (fun n => (hs (ψ n)).1)
    (fun n => (hs (ψ n)).2) (fun n => hW (ψ n)) (fun n => (he (ψ n)).le)
    (fun n => hflat (ψ n))
  let φ := ψ ∘ χ
  have hφ : StrictMono φ := hψ.comp hχ
  let Y := fun n => stopped (I (φ n)) (W (φ n)) (hs (φ n)).1
  obtain ⟨hz,hh,hZ,hG⟩ := split_limit (G := Y) (g := g) hg hY
  have hsub : Ico 0 T ⊆ Icc 0 B := fun _ ht => ⟨ht.1,ht.2.le.trans hT.2⟩
  refine ⟨φ,hφ,τ,T,g,hT,hτ,h₀,fun i => (hz i).mono hsub,fun i => (hh i).mono hsub,
    hlim,Eventually.of_forall fun n => hstart (φ n),fun j => (hc j).comp hχ.tendsto_atTop,
    fun a ha i => (hZ i).mono (Icc_subset_Icc_right (hsub ha).2),
    fun a ha i => (hG i).mono (Icc_subset_Icc_right (hsub ha).2),?_,?_,?_,?_,?_⟩
  · intro j
    filter_upwards [hφ.tendsto_atTop.eventually (hn j)] with n hnj
    exact F.motion_stopped hβ hd (I (φ n)) (hs (φ n)).1 (hW (φ n))
      (Icc_subset_Icc_right hnj.2)
  · intro j
    filter_upwards [hφ.tendsto_atTop.eventually (hn j), hφ.tendsto_atTop.eventually (hn (j+1)),
      hφ.tendsto_atTop.eventually (hp j)] with n hl hu hpn t ht i hi
    refine (mark_bound (Y n t) i).trans ?_
    have hts : t ∈ Icc 0 (s (φ n)) := ⟨hl.1.trans ht.1,ht.2.le.trans hu.2⟩
    unfold Y
    rw [stopped_eq _ _ _ hts]
    by_cases hI : i ∈ I (φ n)
    · rw [pad_in _ _ i hI]
      exact hpn t ht ⟨i,hI⟩ hi
    rw [pad_out _ _ i hI, norm_zero, mul_zero]
    exact hb₀ i
  · apply Eventually.of_forall
    intro n
    dsimp only
    rw [stopped_eq _ _ _ (left_mem_Icc.mpr (hs (φ n)).1), F.energy_pad]
    exact he (φ n)
  · intro j
    filter_upwards [hφ.tendsto_atTop.eventually (hn j)] with n hnj t ht
    have hts : t ∈ Icc 0 (s (φ n)) := ⟨ht.1,ht.2.trans hnj.2⟩
    rw [stopped_eq _ _ _ hts,F.energy_pad]
    exact (hr (φ n)).trans ((hW (φ n)).energy_antitoneOn ordConnected_Icc
      (F.dissipative_truncated hβ hd _ zero_le_one) hts
      (right_mem_Icc.mpr (hs (φ n)).1) hts.2)
  intro i
  exact Eventually.of_forall fun n => congrFun
    (deviation_zero (stopped_flat _ (hs (φ n)).1 (hflat (φ n)))) i

end Damping.Clusters.Narrow
