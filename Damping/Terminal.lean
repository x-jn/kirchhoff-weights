module

public import Damping.TerminalMass
public import Damping.TerminalClock
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section

/-!
# From active frequencies to the full blow-up limit

The active set may be the union of the active sets of the four edges
of one generation. No uniform bound on its cardinality is needed.
-/

noncomputable section
namespace Damping.Terminal
open Set Filter Damping.String Damping.Waits
open scoped Topology

variable {c T : ℝ} {τ p : ℕ → ℝ} {A : ℕ → Finset ℕ} {u v : ℝ → ℕ → ℝ}

/-- The approach takes place through the physical lifespan. -/
theorem left_filter (hT : 0 < T) :
    (𝓝[Ico 0 T] T).NeBot ∧ 𝓝[Ico 0 T] T = 𝓝[<] T := by
  have heq : 𝓝[Ico 0 T] T = 𝓝[<] T :=
    le_antisymm (nhdsWithin_mono _ Ico_subset_Iio_self)
      (le_inf nhdsWithin_le_nhds (le_principal_iff.mpr (Ico_mem_nhdsLT hT)))
  exact ⟨heq.symm ▸ (inferInstance : (𝓝[<] T).NeBot), heq⟩

/-- Any strictly positive order exhibits blow-up. The assumption on
summability is local in time and does not impose a uniform bound. -/
theorem blowup_of_active (hτ : StrictMono τ) (h₀ : τ 0 = 0)
    (hlim : Tendsto τ atTop (𝓝 T)) (hc : 0 < c)
    (hp : ∀ j, 0 ≤ p j) (htop : Tendsto p atTop atTop)
    (hfreq : ∀ j, ∀ n ∈ A j, p j ≤ (n : ℝ))
    (hmass : ∀ j, ∀ t ∈ Ico (τ j) (τ (j + 1)), c ≤ ∑ n ∈ A j, mass (u t) (v t) n)
    (hsum : ∀ b : ℝ, 0 < b → ∀ t ∈ Ico 0 T, Summable (higherTerm b (u t) (v t))) :
    Blowup T u v := by
  have hT : 0 < T := h₀ ▸ hτ.gt_of_tendsto hlim 0
  refine ⟨hT, fun b hb => ⟨hsum b hb, ?_⟩⟩
  have hbound : Tendsto (fun j => (p j) ^ (4 * b) * c) atTop atTop :=
    ((tendsto_rpow_atTop (show 0 < 4 * b by positivity)).comp htop).atTop_mul_const hc
  apply tendsto_atTop_of_intervals hτ hlim hbound
  intro j t ht
  have ht' : t ∈ Ico 0 T :=
    ⟨h₀ ▸ (hτ.monotone (Nat.zero_le j)).trans ht.1,
      ht.2.trans (hτ.gt_of_tendsto hlim (j + 1))⟩
  exact higherEnergy_ge_block hb.le (hp j) (hsum b hb t ht') (A j) (hfreq j)
    (hmass j t ht)

/-- Convergence in the energy norm already fails despite bounded energy.
This statement does not assume finiteness of any higher norm. -/
theorem no_strong_limit_of_active (hτ : StrictMono τ) (hlim : Tendsto τ atTop (𝓝 T))
    (hc : 0 < c) (htop : Tendsto p atTop atTop)
    (hfreq : ∀ j, ∀ n ∈ A j, p j ≤ (n : ℝ))
    (hmass : ∀ j, ∀ t ∈ Ico (τ j) (τ (j + 1)), c ≤ ∑ n ∈ A j, mass (u t) (v t) n)
    (U V : ℕ → ℝ) :
    ¬ StrongLimit T u v U V := by
  intro h
  obtain ⟨K, hK⟩ := strongLimit_uniform_tail h hc
  obtain ⟨k, hk⟩ := eventually_atTop.1 (htop.eventually (eventually_ge_atTop (K : ℝ)))
  obtain ⟨t, hsmall, j, hj, ht⟩ := (hK.and (eventually_covered hτ hlim k)).exists
  refine (hmass j t ht).not_gt (hsmall (A j) ?_)
  intro n hn
  exact_mod_cast (hk j hj).trans (hfreq j n hn)

variable {R a C L μ : ℝ} {N : ℕ → ℕ} {D : ℕ → ℕ → ℝ} {H U : ℕ → ℝ}

theorem freq_lower_tends (hR : 0 < R) (ha : 1 < a) (hμ : 0 < μ) :
    Tendsto (fun j => μ * freq R a j) atTop atTop :=
  ((tendsto_pow_atTop_atTop_of_one_lt ha).const_mul_atTop hR).const_mul_atTop hμ

/-- The duration data and one H3 sum suffice for a finite positive
terminal time. Active mass is required throughout each generation. -/
theorem generation_blowup
    (hR : 0 < R) (ha : 1 < a)
    (hU : ∀ j, 1 ≤ U j) (hmono : Monotone U) (hH : ∀ j, 0 ≤ H j)
    (hs : Summable (fun j => H j * U j / freq R a j))
    (hC : 0 ≤ C) (hN : ∀ j, 0 < N j)
    (hN' : ∀ j, (N j : ℝ) ≤ L * H (j + 1))
    (hD : ∀ j i, i < N j → 0 < D j i)
    (hD' : ∀ j i, i < N j → D j i ≤ C)
    (hμ : 0 < μ) (hc : 0 < c)
    (hfreq : ∀ j, ∀ n ∈ A j, μ * freq R a j ≤ (n : ℝ))
    (hmass : ∀ j, ∀ t ∈ Ico (time (duration R a N D) j)
      (time (duration R a N D) (j + 1)), c ≤ ∑ n ∈ A j, mass (u t) (v t) n)
    (hsum : ∀ b : ℝ, 0 < b → ∀ t ∈ Ico 0 (∑' j, duration R a N D j),
      Summable (higherTerm b (u t) (v t))) :
    ∃ T : ℝ, 0 < T ∧ T = ∑' j, duration R a N D j ∧
      T ≤ L * C * ∑' j, H (j + 1) / freq R a j ∧ (𝓝[Ico 0 T] T).NeBot ∧
      Blowup T u v ∧ ∀ f g, ¬ StrongLimit T u v f g := by
  obtain ⟨hd, ht, hbound⟩ := finite_duration hR ha hU hmono hH hs hC hN hN' hD hD'
  have hτ := time_strictMono (duration_pos hR ha hN hD)
  have hlim := time_tendsto hd
  have htop := freq_lower_tends hR ha hμ
  have hp (j : ℕ) : 0 ≤ μ * freq R a j :=
    (mul_pos hμ (freq_pos hR (zero_lt_one.trans ha) j)).le
  exact ⟨_, ht, rfl, hbound, (left_filter ht).1,
    blowup_of_active hτ (time_zero _) hlim hc hp htop hfreq hmass hsum,
    no_strong_limit_of_active hτ hlim hc htop hfreq hmass⟩

end Damping.Terminal
