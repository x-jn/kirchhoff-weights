module

public import Unified.EdgeFloor
public import Damping.TerminalWeak

@[expose] public section

/-!
# Modal and spatial lower bounds on the physical string

The edge partition gives a uniform quantitative estimate at every
intermediate time. The change of time for the equation with constant
term one multiplies every endpoint by the same square root.
-/

noncomputable section
namespace Kirchhoff.Unified.Join.EdgeFloor

open Cascade Filter Set Damping.String
open Damping.Terminal (Approximation)
open Damping.Waits (middle)
open scoped Topology

variable {a R c T β E L : ℝ} {γ : ℝ → ℝ}
    {S H : ℕ → ℝ} {p : ℕ → ℕ} {e : Label ↪ ℕ} {Q : Approximation β E γ}
    {Z : Q.Trajectory} {τ : ℕ → ℝ}
    (d : EdgeFloor a R c T L S H p e Z τ)
include d

theorem mapped_frequency (m : ℕ) : ∀ n ∈ (activeAt m).map e,
    L * Damping.Waits.freq R a (m/4) ≤ freq n := by
  intro n hn
  obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hn
  exact d.frequency m i hi

theorem mapped_mass {m : ℕ} {t : ℝ} (ht : t ∈ closedEdge S H p τ m) :
    E/2 ≤ ∑ n ∈ (activeAt m).map e, (Z.x t n ^ 2 + Z.v t n ^ 2) := by
  simpa only [Finset.sum_map] using d.lower m t ht

theorem moment (hL : 0 ≤ L) (hR : 0 ≤ R) (ha : 0 ≤ a)
    {m : ℕ} {t q : ℝ} (ht : t ∈ closedEdge S H p τ m) (hq : 0 ≤ q) :
    E/2 * (L * Damping.Waits.freq R a (m/4)) ^ (4*q) ≤
      ∑' n, freq n ^ (4*q) * (Z.x t n ^ 2 + Z.v t n ^ 2) := by
  have hpos : 0 ≤ L * Damping.Waits.freq R a (m/4) := by
    unfold Damping.Waits.freq
    positivity
  refine Escape.moment_lower (by positivity) hpos (d.mapped_frequency m) (d.mapped_mass ht) ?_
  have hi := d.toEdgeClock.within ht
  exact ((Z.modes.rapidX.square.summable_rpow hi (4*q)).add
    (Z.modes.rapidV.square.summable_rpow hi (4*q))).congr
      (fun n => (mul_add _ _ _).symm)

/-- Every sufficiently late time belongs to an edge of large index. -/
theorem moment_limit (hL : 0 < L) (hR : 0 < R) (ha : 1 < a)
    {q : ℝ} (hq : 0 < q) :
    Tendsto (fun t => ∑' n, freq n ^ (4*q) * (Z.x t n ^ 2 + Z.v t n ^ 2))
      (𝓝[<] Z.T) atTop := by
  have hdiv : Tendsto (fun m : ℕ => m/4) atTop atTop := by
    refine tendsto_atTop.2 fun k => ?_
    filter_upwards [eventually_ge_atTop (4*k)] with m hm
    omega
  have hfreq : Tendsto (Damping.Waits.freq R a) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt ha).const_mul_atTop hR
  have hlim : Tendsto (fun m => E/2 * (L * Damping.Waits.freq R a (m/4)) ^ (4*q))
      atTop atTop :=
    ((tendsto_rpow_atTop (by positivity : 0 < 4*q)).comp
      ((hfreq.comp hdiv).const_mul_atTop hL)).const_mul_atTop (half_pos Q.energy_pos)
  exact Damping.Terminal.tendsto_atTop_of_intervals d.toEdgeClock.edge_strict
    d.toEdgeClock.edge_limit hlim (fun _ _ ht => d.moment hL.le hR.le
      (zero_le_one.trans ha.le) (Ico_subset_Icc_self ht) hq.le)

theorem physical_mass {m : ℕ} {t : ℝ}
    (ht : t ∈ closedEdge S H p (fun s => √β * τ s) m) :
    (E/2)/β ≤ ∑ i ∈ activeAt m, (Z.displacement t (e i) ^ 2 + Z.speed t (e i) ^ 2) := by
  have hβ := Q.hβ.1
  have hb := Real.sqrt_pos_of_pos hβ
  have hs : t / √β ∈ closedEdge S H p τ m :=
    ⟨(le_div_iff₀' hb).mpr ht.1,(div_le_iff₀' hb).mpr ht.2⟩
  refine (div_le_div_of_nonneg_right (d.lower m _ hs) hβ.le).trans ?_
  rw [Finset.sum_div]
  apply Finset.sum_le_sum
  intro i _
  simp only [Damping.Terminal.Approximation.Trajectory.displacement,
    Damping.Terminal.Approximation.Trajectory.speed,Rescale.X,Rescale.V,div_pow,
    Real.sq_sqrt hβ.le,add_div]
  exact add_le_add le_rfl (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
    (by nlinarith [Q.hβ.2]))

theorem physical_moment (hL : 0 ≤ L) (hR : 0 ≤ R) (ha : 0 ≤ a)
    {m : ℕ} {t q : ℝ} (ht : t ∈ closedEdge S H p (fun s => √β * τ s) m) (hq : 0 ≤ q) :
    ((E/2)/β) * (L * Damping.Waits.freq R a (m/4)) ^ (4*q) ≤
      normSq (1/2 + q) (Z.field t) + normSq q (velocity Z.field t) := by
  have hb := Real.sqrt_pos_of_pos Q.hβ.1
  have hs : t / √β ∈ closedEdge S H p τ m :=
    ⟨(le_div_iff₀' hb).mpr ht.1,(div_le_iff₀' hb).mpr ht.2⟩
  have hi := d.toEdgeClock.within hs
  have ht' : t ∈ Ico 0 Z.time :=
    ⟨by simpa only [mul_zero] using (le_div_iff₀' hb).mp hi.1,(div_lt_iff₀' hb).mp hi.2⟩
  have hdom := Z.solves.all_domains Z.normalized.rapidX.div_freq Z.normalized.rapidV ht'
  have hd := (hdom (1/2 + q)).1
  have hv := (hdom q).2
  rw [weightedEnergy_eq hd hv]
  have hpos : 0 ≤ L * Damping.Waits.freq R a (m/4) := by
    unfold Damping.Waits.freq
    positivity
  refine Escape.moment_lower (by positivity) hpos (d.mapped_frequency m) ?_
    (summable_weightedEnergy hd hv)
  rw [Finset.sum_map]
  apply (d.physical_mass ht).trans
  refine Finset.sum_le_sum fun i _ => ?_
  rw [(Z.coefficients ht' (e i)).1,(Z.coefficients ht' (e i)).2]

end Kirchhoff.Unified.Join.EdgeFloor
