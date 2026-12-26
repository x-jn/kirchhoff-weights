module

public import Damping.UniquenessControl
public import Damping.UniquenessApproximation
public import Damping.SpectralReconstruction

@[expose] public section

/-!
# Energy and convergence on narrow spectral windows

The finite energy is computed with the actual probability laws of the
windows. The limit passage allows moving observation times, and hence
also treats the coefficient appearing in the modal equation.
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

def momentEnergy (z : ι → Pair) (h : Curves (Balls β γ d r)) : ℝ :=
  F.kineticSum hβ hd z h + potential β (F.strainSum hβ hd z h)

theorem momentEnergy_fintype [Fintype ι] (z : ι → Pair) (h : Curves (Balls β γ d r)) :
    F.momentEnergy hβ hd z h = energy (F.windows.law (F.curve hβ hd)) β z h := by
  simp only [momentEnergy, kineticSum, strainSum, tsum_fintype, energy, kinetic, strain]

variable {l : Filter α}

theorem tendsto_X {z : ι → Pair} {h : Curves (Balls β γ d r)}
    {Z : α → ι → Pair} {G : α → Curves (Balls β γ d r)} {i : ι}
    (hz : Tendsto (fun n => Z n i) l (𝓝 (z i)))
    (hh : Tendsto (fun n => G n i) l (𝓝 (h i))) :
    Tendsto (fun n => F.X hβ hd (Z n) (G n) i) l (𝓝 (F.X hβ hd z h i)) := by
  have hs : Tendsto (fun n => ContinuousMap.const (Balls β γ d r i) (Z n i).1) l
      (𝓝 (ContinuousMap.const (Balls β γ d r i) (z i).1)) :=
    (ContinuousMap.continuous_const'.tendsto _).comp hz.fst_nhds
  exact ((ContinuousMap.compCLM ℝ ℝ (F.curve hβ hd i)).continuous.tendsto _).comp
    (hs.add ((first.continuous.tendsto _).comp hh))

theorem tendsto_V {z : ι → Pair} {h : Curves (Balls β γ d r)}
    {Z : α → ι → Pair} {G : α → Curves (Balls β γ d r)} {i : ι}
    (hz : Tendsto (fun n => Z n i) l (𝓝 (z i)))
    (hh : Tendsto (fun n => G n i) l (𝓝 (h i))) :
    Tendsto (fun n => F.V hβ hd (Z n) (G n) i) l (𝓝 (F.V hβ hd z h i)) := by
  have hs : Tendsto (fun n => ContinuousMap.const (Balls β γ d r i) (Z n i).2) l
      (𝓝 (ContinuousMap.const (Balls β γ d r i) (z i).2)) :=
    (ContinuousMap.continuous_const'.tendsto _).comp hz.snd_nhds
  exact ((ContinuousMap.compCLM ℝ ℝ (F.curve hβ hd i)).continuous.tendsto _).comp
    (hs.add ((second.continuous.tendsto _).comp hh))

theorem profile_bounds (z : ι → Pair) (h : Curves (Balls β γ d r)) (i : ι)
    {b : ℝ} (hb : ‖z i‖ + ‖h i‖ ≤ b) :
    ‖F.X hβ hd z h i‖ ≤ b ∧ ‖F.V hβ hd z h i‖ ≤ b :=
  ⟨(F.windows.position_bound (F.curve hβ hd) z h i).trans hb,
   (F.windows.velocity_bound (F.curve hβ hd) z h i).trans hb⟩

variable [CompleteSpace H] {T : ℝ} {τ : ℕ → ℝ} {τN : α → ℕ → ℝ}
  {A : ℕ → Finset ι} {b : ι → ℝ} {Z : α → ℝ → ι → Pair}
  {G : α → ℝ → Curves (Balls β γ d r)}

omit [CompleteSpace H] in
theorem momentEnergy_eq (z : ι → Pair) (h : Curves (Balls β γ d r))
    (hX : Summable (F.windows.piece (F.X hβ hd z h)))
    (hV : Summable (F.windows.piece (F.V hβ hd z h))) :
    F.momentEnergy hβ hd z h = packetEnergy F.windows β (F.X hβ hd z h) (F.V hβ hd z h) := by
  have hx : F.strainSum hβ hd z h = ‖F.windows.total (F.X hβ hd z h)‖ ^ 2 :=
    (F.windows.position_hasSum (F.curve hβ hd) z h hX).tsum_eq
  have hv : F.kineticSum hβ hd z h = ‖F.windows.total (F.V hβ hd z h)‖ ^ 2 :=
    (F.windows.velocity_hasSum (F.curve hβ hd) z h hV).tsum_eq
  rw [momentEnergy, hx, hv, potential, packetEnergy]
  ring

/-- Summability outside the finitely many active labels suffices for
the energy identity on the entire finite prefix. -/
theorem momentEnergy_of_prefix
    (hτ : StrictMono τ) (hN₀ : ∀ᶠ n in l, τN n 0 = 0)
    (hN : ∀ j, Tendsto (fun n => τN n j) l (𝓝 (τ j))) (hb : Summable b)
    (hpass : ∀ j, ∀ᶠ n in l, ∀ t ∈ Ico (τN n j) (τN n (j+1)), ∀ i ∉ A j,
      ‖Z n t i‖ + ‖G n t i‖ ≤ b i) (k : ℕ) :
    ∀ᶠ n in l, ∀ t ∈ Icc 0 (τN n k), F.momentEnergy hβ hd (Z n t) (G n t) =
      packetEnergy F.windows β (F.X hβ hd (Z n t) (G n t)) (F.V hβ hd (Z n t) (G n t)) := by
  classical
  have ha : ∀ᶠ n in l, ∀ j ∈ Finset.range (k+1),
      ∀ t ∈ Ico (τN n j) (τN n (j+1)), ∀ i ∉ A j, ‖Z n t i‖ + ‖G n t i‖ ≤ b i :=
    (eventually_all_finite (Finset.range (k+1)).finite_toSet).mpr fun j _ => hpass j
  obtain ⟨a,ha₁,ha₂⟩ := exists_between (hτ (Nat.lt_succ_self k))
  filter_upwards [hN₀,ha,(hN k).eventually (gt_mem_nhds ha₁),
    (hN (k+1)).eventually (lt_mem_nhds ha₂)] with n h₀ hn hn₁ hn₂ t ht
  obtain ⟨j,hj,hjt⟩ := cover_prefix (σ := τN n) (K := k+1) (h₀.trans_le ht.1)
    (ht.2.trans_lt (lt_trans hn₁ hn₂))
  have hbound := hn j (Finset.mem_range.mpr hj) t hjt
  let f := fun i => ‖Z n t i‖ + ‖G n t i‖
  have hs : Summable f := by
    have hfin : Summable (fun i => (if i ∈ A j then f i else b i) - b i) :=
      summable_of_ne_finset_zero (s := A j) (fun i hi => by simp [hi])
    have hsum : Summable (fun i => if i ∈ A j then f i else b i) :=
      (hfin.add hb).congr fun i => sub_add_cancel _ _
    refine Summable.of_nonneg_of_le (fun i => add_nonneg (norm_nonneg _) (norm_nonneg _)) ?_ hsum
    intro i
    split_ifs with hi
    · exact le_rfl
    exact hbound i hi
  refine F.momentEnergy_eq hβ hd _ _ (Summable.of_norm_bounded hs fun i => ?_)
    (Summable.of_norm_bounded hs fun i => ?_)
  · exact (F.windows.piece_bound _ _).trans
      (F.windows.position_bound (F.curve hβ hd) _ _ _)
  exact (F.windows.piece_bound _ _).trans
    (F.windows.velocity_bound (F.curve hβ hd) _ _ _)


/-- The nonlinear coefficient at a varying observation time is obtained
without assuming an independent limit for the strain. -/
theorem strain_at_times [l.NeBot] {s : α → ℝ} {t : ℝ}
    {z : ι → Pair} {h : Curves (Balls β γ d r)}
    (hs₀ : ∀ᶠ n in l, 0 ≤ s n) (hst : Tendsto s l (𝓝 t)) (ht : t < T)
    (hlim : Tendsto τ atTop (𝓝 T)) (hN₀ : ∀ᶠ n in l, τN n 0 = 0)
    (hN : ∀ j, Tendsto (fun n => τN n j) l (𝓝 (τ j)))
    (hZ : ∀ i, Tendsto (fun n => Z n (s n) i) l (𝓝 (z i)))
    (hG : ∀ i, Tendsto (fun n => G n (s n) i) l (𝓝 (h i))) (hb : Summable b)
    (hpass : ∀ j, ∀ᶠ n in l, ∀ r ∈ Ico (τN n j) (τN n (j+1)), ∀ i ∉ A j,
      ‖Z n r i‖ + ‖G n r i‖ ≤ b i) :
    Tendsto (fun n => F.strainSum hβ hd (Z n (s n)) (G n (s n))) l
      (𝓝 (F.strainSum hβ hd z h)) := by
  let Y := fun n => F.X hβ hd (Z n (s n)) (G n (s n))
  let y := F.X hβ hd z h
  have hY (i : ι) : Tendsto (fun n => Y n i) l (𝓝 (y i)) :=
    F.tendsto_X hβ hd (Z := fun n => Z n (s n)) (G := fun n => G n (s n))
      (z := z) (h := h) (i := i) (hZ i) (hG i)
  have hpass' (j : ℕ) : ∀ᶠ n in l, s n ∈ Ico (τN n j) (τN n (j+1)) →
      ∀ i ∉ A j, ‖Y n i‖ ≤ b i ∧ ‖Y n i‖ ≤ b i := by
    filter_upwards [hpass j] with n hn hs i hi
    have hle := (F.profile_bounds hβ hd _ _ i (hn _ hs i hi)).1
    exact ⟨hle,hle⟩
  obtain ⟨e,he,he'⟩ := majorant_at_times (V := fun i => C(↥(F.windows.cell i), ℝ))
    hs₀ hst ht hlim hN₀ hN hY hY hb hpass'
  obtain ⟨hy,hn,hT⟩ := profile_limit (S := F.windows) (X := Y) (x := y) he hY
    (he'.mono fun _ h' i => (h' i).1)
  have heq : F.strainSum hβ hd z h = ‖F.windows.total y‖ ^ 2 :=
    (F.windows.position_hasSum (F.curve hβ hd) z h hy).tsum_eq
  rw [heq]
  apply (hT.norm.pow 2).congr'
  filter_upwards [hn] with n hn'
  exact (F.windows.position_hasSum (F.curve hβ hd) (Z n (s n)) (G n (s n)) hn').tsum_eq.symm

end Damping.Clusters.Narrow
