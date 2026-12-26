module

public import Damping.TerminalClock
public import Mathlib.Analysis.Normed.Group.Tannery

@[expose] public section

/-!
# Passive bounds through moving crossing times

There are two distinct uses of the passive estimates. At a fixed time,
a finite prefix suffices for domination, even if this time is a crossing.
To preserve the sharper active set of a single limiting edge, first pass
the bound at interior times and then use continuity at the left endpoint.
-/

noncomputable section
open Set Filter
open scoped Topology

namespace Damping.SpectralTail

variable {α ι : Type*} {V : ι → Type*} [∀ i, NormedAddCommGroup (V i)]
  {l : Filter α} {T : ℝ} {τ : ℕ → ℝ} {τN : α → ℕ → ℝ}
  {A : ℕ → Finset ι} {b : ι → ℝ}
  {X Z : α → ℝ → ∀ i, V i} {x z : ℝ → ∀ i, V i}

lemma cover_prefix {σ : ℕ → ℝ} {K : ℕ} {t : ℝ} (h₀ : σ 0 ≤ t)
    (ht : t < σ K) : ∃ j < K, t ∈ Ico (σ j) (σ (j + 1)) := by
  induction K with
  | zero => exact (ht.not_ge h₀).elim
  | succ K ih =>
    rcases le_or_gt (σ K) t with h | h
    · exact ⟨K, Nat.lt_succ_self K, h, ht⟩
    obtain ⟨j,hj,hj'⟩ := ih h
    exact ⟨j, Nat.lt_succ_of_lt hj, hj'⟩

/-- The observation time is allowed to vary with the approximation.
This form also gives uniform estimates near the initial time. -/
theorem majorant_at_times {s : α → ℝ} {t : ℝ}
    {Y W : α → ∀ i, V i} {y w : ∀ i, V i}
    (hs₀ : ∀ᶠ n in l, 0 ≤ s n) (hst : Tendsto s l (𝓝 t)) (ht : t < T)
    (hlim : Tendsto τ atTop (𝓝 T))
    (hN₀ : ∀ᶠ n in l, τN n 0 = 0) (hN : ∀ j, Tendsto (fun n => τN n j) l (𝓝 (τ j)))
    (hX : ∀ i, Tendsto (fun n => Y n i) l (𝓝 (y i)))
    (hZ : ∀ i, Tendsto (fun n => W n i) l (𝓝 (w i)))
    (hb : Summable b)
    (hpass : ∀ j, ∀ᶠ n in l, s n ∈ Ico (τN n j) (τN n (j+1)) → ∀ i ∉ A j,
      ‖Y n i‖ ≤ b i ∧ ‖W n i‖ ≤ b i) :
    ∃ d : ι → ℝ, Summable d ∧ ∀ᶠ n in l, ∀ i, ‖Y n i‖ ≤ d i ∧ ‖W n i‖ ≤ d i := by
  classical
  obtain ⟨K,hK⟩ := (hlim.eventually (lt_mem_nhds ht)).exists
  let F := (Finset.range K).biUnion A
  let c := fun i => ‖y i‖ + ‖w i‖ + 1
  let d := fun i => if i ∈ F then c i else b i
  have hs : Summable (fun i => d i - b i) := by
    refine summable_of_ne_finset_zero (s := F) fun i hi => ?_
    simp [d, hi]
  have hc : ∀ᶠ n in l, ∀ i ∈ F, ‖Y n i‖ ≤ c i ∧ ‖W n i‖ ≤ c i := by
    apply (eventually_all_finite F.finite_toSet).mpr
    intro i _
    have hx : ‖y i‖ < c i := by unfold c; linarith [norm_nonneg (w i)]
    have hz : ‖w i‖ < c i := by unfold c; linarith [norm_nonneg (y i)]
    filter_upwards [(hX i).norm.eventually (gt_mem_nhds hx),
      (hZ i).norm.eventually (gt_mem_nhds hz)] with n h₁ h₂
    exact ⟨le_of_lt h₁,le_of_lt h₂⟩
  have ha : ∀ᶠ n in l, ∀ j ∈ Finset.range K,
      s n ∈ Ico (τN n j) (τN n (j+1)) → ∀ i ∉ A j,
        ‖Y n i‖ ≤ b i ∧ ‖W n i‖ ≤ b i :=
    (eventually_all_finite (Finset.range K).finite_toSet).mpr fun j _ => hpass j
  refine ⟨d, (hs.add hb).congr fun i => sub_add_cancel (d i) (b i), ?_⟩
  obtain ⟨a,ha₁,ha₂⟩ := exists_between hK
  filter_upwards [hN₀, hs₀, hst.eventually (gt_mem_nhds ha₁),
    (hN K).eventually (lt_mem_nhds ha₂), ha, hc] with n h₀ hs hn hnk han hcn i
  by_cases hi : i ∈ F
  · simpa only [d, ite_eq_left hi] using hcn i hi
  obtain ⟨j,hj,hjt⟩ := cover_prefix (σ := τN n) (K := K) (h₀.trans_le hs) (lt_trans hn hnk)
  have hj' := Finset.mem_range.mpr hj
  have hnot : i ∉ A j := fun h => hi (Finset.mem_biUnion.mpr ⟨j,hj',h⟩)
  simpa only [d, ite_eq_right hi] using han j hj' hjt i hnot

theorem majorant_of_prefix
    (hlim : Tendsto τ atTop (𝓝 T))
    (hN₀ : ∀ᶠ n in l, τN n 0 = 0) (hN : ∀ j, Tendsto (fun n => τN n j) l (𝓝 (τ j)))
    (hX : ∀ t ∈ Ico 0 T, ∀ i, Tendsto (fun n => X n t i) l (𝓝 (x t i)))
    (hZ : ∀ t ∈ Ico 0 T, ∀ i, Tendsto (fun n => Z n t i) l (𝓝 (z t i)))
    (hb : Summable b)
    (hpass : ∀ j, ∀ᶠ n in l, ∀ t ∈ Ico (τN n j) (τN n (j+1)), ∀ i ∉ A j,
      ‖X n t i‖ ≤ b i ∧ ‖Z n t i‖ ≤ b i)
    (t : ℝ) (ht : t ∈ Ico 0 T) :
    ∃ d : ι → ℝ, Summable d ∧ ∀ᶠ n in l, ∀ i, ‖X n t i‖ ≤ d i ∧ ‖Z n t i‖ ≤ d i := by
  apply majorant_at_times (s := fun _ => t) (Y := fun n => X n t) (W := fun n => Z n t)
    (A := A) (Eventually.of_forall fun _ => ht.1) tendsto_const_nhds ht.2 hlim hN₀ hN
    (hX t ht) (hZ t ht) hb
  exact fun j => (hpass j).mono fun _ hn => hn t

/-- The limiting edge retains its own passive estimate at both the
interior times and the left crossing, without any rate for τN → τ. -/
theorem passive_limit [l.NeBot] (hτ : StrictMono τ) (h₀ : τ 0 = 0)
    (hlim : Tendsto τ atTop (𝓝 T)) (hN : ∀ j, Tendsto (fun n => τN n j) l (𝓝 (τ j)))
    (hX : ∀ t ∈ Ico 0 T, ∀ i, Tendsto (fun n => X n t i) l (𝓝 (x t i)))
    (hZ : ∀ t ∈ Ico 0 T, ∀ i, Tendsto (fun n => Z n t i) l (𝓝 (z t i)))
    (hx : ∀ i, ContinuousOn (fun t => x t i) (Ico 0 T))
    (hz : ∀ i, ContinuousOn (fun t => z t i) (Ico 0 T))
    (hpass : ∀ j, ∀ᶠ n in l, ∀ t ∈ Ico (τN n j) (τN n (j+1)), ∀ i ∉ A j,
      ‖X n t i‖ ≤ b i ∧ ‖Z n t i‖ ≤ b i)
    (j : ℕ) (t : ℝ) (ht : t ∈ Ico (τ j) (τ (j+1))) (i : ι) (hi : i ∉ A j) :
    ‖x t i‖ ≤ b i ∧ ‖z t i‖ ≤ b i := by
  have hts : t ∈ Ico 0 T := ⟨h₀ ▸ (hτ.monotone (Nat.zero_le j)).trans ht.1,
    ht.2.trans (hτ.gt_of_tendsto hlim (j+1))⟩
  have hright : 𝓝[>] t ≤ 𝓝[Ico 0 T] t :=
    le_inf nhdsWithin_le_nhds (le_principal_iff.mpr (mem_of_superset
      (Ioo_mem_nhdsGT hts.2) (fun _ h => ⟨hts.1.trans h.1.le, h.2⟩)))
  have ha : ∀ᶠ r in 𝓝[>] t, ‖x r i‖ ≤ b i ∧ ‖z r i‖ ≤ b i := by
    filter_upwards [Ioo_mem_nhdsGT ht.2] with r hr
    have hrs : r ∈ Ico 0 T := ⟨hts.1.trans hr.1.le, hr.2.trans (hτ.gt_of_tendsto hlim (j+1))⟩
    have hr' := ht.1.trans_lt hr.1
    have hfin : ∀ᶠ n in l, ‖X n r i‖ ≤ b i ∧ ‖Z n r i‖ ≤ b i := by
      filter_upwards [(hN j).eventually (gt_mem_nhds hr'),
        (hN (j+1)).eventually (lt_mem_nhds hr.2), hpass j] with n h₁ h₂ hn
      exact hn r ⟨le_of_lt h₁,h₂⟩ i hi
    exact ⟨le_of_tendsto (hX r hrs i).norm (hfin.mono fun _ h => h.1),
      le_of_tendsto (hZ r hrs i).norm (hfin.mono fun _ h => h.2)⟩
  exact ⟨le_of_tendsto (((hx i t hts).tendsto.mono_left hright).norm) (ha.mono fun _ h => h.1),
    le_of_tendsto (((hz i t hts).tendsto.mono_left hright).norm) (ha.mono fun _ h => h.2)⟩

theorem prefix_eventual {P : α → ℝ → Prop}
    (hlim : Tendsto τ atTop (𝓝 T)) (hN : ∀ j, Tendsto (fun n => τN n j) l (𝓝 (τ j)))
    (hP : ∀ j, ∀ᶠ n in l, ∀ t ∈ Icc 0 (τN n j), P n t)
    {t : ℝ} (ht : t ∈ Ico 0 T) :
    ∀ᶠ n in l, P n t := by
  obtain ⟨j,hj⟩ := (hlim.eventually (lt_mem_nhds ht.2)).exists
  filter_upwards [(hN j).eventually (lt_mem_nhds hj), hP j] with n hn hp
  exact hp t ⟨ht.1,le_of_lt hn⟩

end Damping.SpectralTail
