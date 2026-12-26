module

public import Kirchhoff.PDE.Escape

@[expose] public section

/-!
# An energy criterion for escape to high frequencies

Assume that each coordinate of the trajectory converges at the endpoint.
Conservation of the nonlinear energy gives a dichotomy. If the trace carries
the full energy then convergence is strong. A strict energy deficit gives a
uniform lower bound on the mass above every fixed frequency cutoff. This
yields the same terminal conclusions as a direct estimate on the active modes.
-/

noncomputable section

namespace Kirchhoff.Escape

open Filter Set
open scoped Topology

variable {ι : Type*} {l : Filter ι} {β E : ℝ} {p q : ℕ → ℝ} {x v : ι → ℕ → ℝ}

/-- Energy of a pair of phase sequences restricted to a finite set. -/
def cutEnergy (β : ℝ) (p q : ℕ → ℝ) (F : Finset ℕ) : ℝ :=
  (∑ n ∈ F, q n ^ 2) + β * (∑ n ∈ F, p n ^ 2) + (∑ n ∈ F, p n ^ 2) ^ 2 / 2

/-- Total energy, used with explicit square-summability assumptions. -/
def phaseEnergy (β : ℝ) (p q : ℕ → ℝ) : ℝ :=
  (∑' n, q n ^ 2) + β * (∑' n, p n ^ 2) + (∑' n, p n ^ 2) ^ 2 / 2

/-- Squared amplitude in the omitted modes. -/
def tailMass (p q : ℕ → ℝ) (F : Finset ℕ) : ℝ :=
  ∑' n : ↑((↑F : Set ℕ)ᶜ), (p n ^ 2 + q n ^ 2)

private theorem phase_nonneg (hβ : 0 < β) (p q : ℕ → ℝ) : 0 ≤ phaseEnergy β p q := by
  have hp : 0 ≤ ∑' n, p n ^ 2 := tsum_nonneg (fun n => sq_nonneg (p n))
  have hq : 0 ≤ ∑' n, q n ^ 2 := tsum_nonneg (fun n => sq_nonneg (q n))
  unfold phaseEnergy
  positivity

private theorem tail_nonneg (p q : ℕ → ℝ) (F : Finset ℕ) : 0 ≤ tailMass p q F :=
  tsum_nonneg (fun _ => add_nonneg (sq_nonneg _) (sq_nonneg _))

private theorem tail_eq (hp : Summable (fun n => p n ^ 2)) (hq : Summable (fun n => q n ^ 2))
    (F : Finset ℕ) : tailMass p q F =
      ((∑' n, p n ^ 2) - ∑ n ∈ F, p n ^ 2) + ((∑' n, q n ^ 2) - ∑ n ∈ F, q n ^ 2) := by
  have h := (hp.add hq).sum_add_tsum_compl (s := F)
  rw [Finset.sum_add_distrib, hp.tsum_add hq] at h
  unfold tailMass
  linarith only [h]

private theorem phase_bounds (hβ : 0 < β) (p q : ℕ → ℝ) :
    (∑' n, p n ^ 2) ≤ phaseEnergy β p q / β ∧ (∑' n, q n ^ 2) ≤ phaseEnergy β p q := by
  have hp : 0 ≤ ∑' n, p n ^ 2 := tsum_nonneg (fun n => sq_nonneg _)
  have hq : 0 ≤ ∑' n, q n ^ 2 := tsum_nonneg (fun n => sq_nonneg _)
  unfold phaseEnergy
  constructor
  · apply (le_div_iff₀ hβ).mpr
    linarith only [hq, sq_nonneg (∑' n, p n ^ 2)]
  · linarith only [mul_nonneg hβ.le hp, sq_nonneg (∑' n, p n ^ 2)]

/-- The lost energy is comparable to the missing mass, independently of the cut. -/
theorem cut_estimate (hβ : 0 < β) (hp : Summable (fun n => p n ^ 2))
    (hq : Summable (fun n => q n ^ 2)) (F : Finset ℕ) :
    min 1 β * tailMass p q F ≤ phaseEnergy β p q - cutEnergy β p q F ∧
    phaseEnergy β p q - cutEnergy β p q F ≤
      (1 + β + phaseEnergy β p q / β) * tailMass p q F := by
  let S := ∑' n, p n ^ 2
  let V := ∑' n, q n ^ 2
  let s := ∑ n ∈ F, p n ^ 2
  let v := ∑ n ∈ F, q n ^ 2
  have hs : 0 ≤ s := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hsS : s ≤ S := hp.sum_le_tsum F (fun _ _ => sq_nonneg _)
  have hvV : v ≤ V := hq.sum_le_tsum F (fun _ _ => sq_nonneg _)
  have hS : S ≤ phaseEnergy β p q / β := (phase_bounds hβ p q).1
  have hfac : phaseEnergy β p q - cutEnergy β p q F =
      (β + (S + s) / 2) * (S - s) + 1 * (V - v) := by
    unfold phaseEnergy cutEnergy S s V v
    ring
  rw [tail_eq hp hq, hfac, mul_add, mul_add]
  constructor
  · exact add_le_add
      (mul_le_mul_of_nonneg_right ((min_le_right _ β).trans
        (le_add_of_nonneg_right (by linarith only [hs, hsS]))) (sub_nonneg.mpr hsS))
      (mul_le_mul_of_nonneg_right (min_le_left _ _) (sub_nonneg.mpr hvV))
  · exact add_le_add
      (mul_le_mul_of_nonneg_right (by linarith only [hsS, hS]) (sub_nonneg.mpr hsS))
      (mul_le_mul_of_nonneg_right (by linarith only [hβ, hs, hsS, hS]) (sub_nonneg.mpr hvV))

private theorem tendsto_squareSum (hxp : ∀ n, Tendsto (fun t => x t n) l (𝓝 (p n)))
    (F : Finset ℕ) :
    Tendsto (fun t => ∑ n ∈ F, x t n ^ 2) l (𝓝 (∑ n ∈ F, p n ^ 2)) :=
  tendsto_finsetSum F (fun n _ => (hxp n).pow 2)

private theorem tendsto_cut (β : ℝ) (hxp : ∀ n, Tendsto (fun t => x t n) l (𝓝 (p n)))
    (hvq : ∀ n, Tendsto (fun t => v t n) l (𝓝 (q n))) (F : Finset ℕ) :
    Tendsto (fun t => cutEnergy β (x t) (v t) F) l (𝓝 (cutEnergy β p q F)) := by
  have hx := tendsto_squareSum hxp F
  have hv := tendsto_squareSum hvq F
  exact (hv.add (hx.const_mul β)).add ((hx.pow 2).div_const 2)

private theorem tendsto_full (β : ℝ) (hp : Summable (fun n => p n ^ 2))
    (hq : Summable (fun n => q n ^ 2)) :
    Tendsto (cutEnergy β p q) atTop (𝓝 (phaseEnergy β p q)) := by
  have hx : Tendsto (fun F : Finset ℕ => ∑ n ∈ F, p n ^ 2) atTop (𝓝 (∑' n, p n ^ 2)) :=
    hp.hasSum
  have hv : Tendsto (fun F : Finset ℕ => ∑ n ∈ F, q n ^ 2) atTop (𝓝 (∑' n, q n ^ 2)) :=
    hq.hasSum
  exact (hv.add (hx.const_mul β)).add ((hx.pow 2).div_const 2)

theorem trace_summable [l.NeBot] (hβ : 0 < β)
    (hxp : ∀ n, Tendsto (fun t => x t n) l (𝓝 (p n)))
    (hvq : ∀ n, Tendsto (fun t => v t n) l (𝓝 (q n)))
    (hs : ∀ᶠ t in l, Summable (fun n => x t n ^ 2) ∧ Summable (fun n => v t n ^ 2))
    (he : ∀ᶠ t in l, phaseEnergy β (x t) (v t) = E) :
    Summable (fun n => p n ^ 2) ∧ Summable (fun n => q n ^ 2) := by
  constructor
  · refine summable_of_sum_le (fun n => sq_nonneg _) (c := E / β) fun F =>
      le_of_tendsto (tendsto_squareSum hxp F) ?_
    filter_upwards [hs, he] with t hst het
    rw [← het]
    exact (hst.1.sum_le_tsum F (fun _ _ => sq_nonneg _)).trans (phase_bounds hβ _ _).1
  · refine summable_of_sum_le (fun n => sq_nonneg _) (c := E) fun F =>
      le_of_tendsto (tendsto_squareSum hvq F) ?_
    filter_upwards [hs, he] with t hst het
    rw [← het]
    exact (hst.2.sum_le_tsum F (fun _ _ => sq_nonneg _)).trans (phase_bounds hβ _ _).2

private theorem cut_le_full (hβ : 0 < β) (hp : Summable (fun n => p n ^ 2))
    (hq : Summable (fun n => q n ^ 2)) (F : Finset ℕ) :
    cutEnergy β p q F ≤ phaseEnergy β p q := by
  exact sub_nonneg.mp ((mul_nonneg (le_min zero_le_one hβ.le)
    (tail_nonneg p q F)).trans (cut_estimate hβ hp hq F).1)

/-- Coordinatewise convergence cannot increase energy. -/
theorem trace_energy_le [l.NeBot] (hβ : 0 < β)
    (hxp : ∀ n, Tendsto (fun t => x t n) l (𝓝 (p n)))
    (hvq : ∀ n, Tendsto (fun t => v t n) l (𝓝 (q n)))
    (hs : ∀ᶠ t in l, Summable (fun n => x t n ^ 2) ∧ Summable (fun n => v t n ^ 2))
    (he : ∀ᶠ t in l, phaseEnergy β (x t) (v t) = E) :
    phaseEnergy β p q ≤ E := by
  obtain ⟨hp, hq⟩ := trace_summable hβ hxp hvq hs he
  refine le_of_tendsto (tendsto_full β hp hq) (Eventually.of_forall fun F =>
    le_of_tendsto (tendsto_cut β hxp hvq F) ?_)
  filter_upwards [hs, he] with t hst het
  exact (cut_le_full hβ hst.1 hst.2 F).trans_eq het

private theorem high_packet {R c : ℝ} {N : ℕ} (hR : R ≤ N)
    (hp : Summable (fun n => p n ^ 2)) (hq : Summable (fun n => q n ^ 2))
    (h : c < tailMass p q (Finset.range N)) :
    ∃ F : Finset ℕ, (∀ n ∈ F, R ≤ freq n) ∧ c ≤ ∑ n ∈ F, (p n ^ 2 + q n ^ 2) := by
  let A := (↑(Finset.range N) : Set ℕ)ᶜ
  have hs : Tendsto (fun F : Finset A => ∑ n ∈ F, (p n ^ 2 + q n ^ 2))
      atTop (𝓝 (tailMass p q (Finset.range N))) := ((hp.add hq).subtype (· ∈ A)).hasSum
  obtain ⟨F, hF⟩ := (hs.eventually_const_lt h).exists
  let e : A ↪ ℕ := Function.Embedding.subtype (· ∈ A)
  refine ⟨F.map e, ?_, ?_⟩
  · intro n hn
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hn
    have hni : N ≤ e i := Nat.le_of_not_gt fun hlt => i.2 (Finset.mem_range.mpr hlt)
    exact hR.trans ((Nat.cast_le.mpr hni).trans (le_add_of_nonneg_right zero_le_one))
  · rw [Finset.sum_map]
    exact hF.le

/-- A strict energy deficit by itself forces a uniform positive tail. No
assumptions on the supports of the approximating solutions enter here. -/
theorem exists_escape_of_defect [l.NeBot] (hβ : 0 < β)
    (hxp : ∀ n, Tendsto (fun t => x t n) l (𝓝 (p n)))
    (hvq : ∀ n, Tendsto (fun t => v t n) l (𝓝 (q n)))
    (hs : ∀ᶠ t in l, Summable (fun n => x t n ^ 2) ∧ Summable (fun n => v t n ^ 2))
    (he : ∀ᶠ t in l, phaseEnergy β (x t) (v t) = E) (hgap : phaseEnergy β p q < E) :
    ∃ c > 0, Escapes l x v c := by
  obtain ⟨hp, hq⟩ := trace_summable hβ hxp hvq hs he
  have hE := (phase_nonneg hβ p q).trans_lt hgap
  let C := 1 + β + E / β
  have hC : 0 < C := by unfold C; positivity
  have hd := sub_pos.mpr hgap
  refine ⟨((E - phaseEnergy β p q) / 2) / C, by positivity, ?_⟩
  intro R
  obtain ⟨N, hN⟩ := exists_nat_ge R
  let F := Finset.range N
  have hbound : cutEnergy β p q F < (E + phaseEnergy β p q) / 2 := by
    linarith only [hgap, cut_le_full hβ hp hq F]
  filter_upwards [hs, he, (tendsto_cut β hxp hvq F).eventually_lt_const hbound] with t hst het hlt
  apply high_packet hN hst.1 hst.2
  apply (div_lt_iff₀ hC).2
  rw [mul_comm]
  have htail := (cut_estimate hβ hst.1 hst.2 F).2
  rw [het] at htail
  exact lt_of_lt_of_le (by linarith only [hlt]) htail

private theorem distance_summable {a b : ℕ → ℝ}
    (ha : Summable (fun n => a n ^ 2)) (hb : Summable (fun n => b n ^ 2))
    (hp : Summable (fun n => p n ^ 2)) (hq : Summable (fun n => q n ^ 2)) :
    Summable (fun n => (a n - p n) ^ 2 + (b n - q n) ^ 2) := by
  refine Summable.of_nonneg_of_le (fun _ => add_nonneg (sq_nonneg _) (sq_nonneg _))
    ?_ (((ha.add hb).add (hp.add hq)).mul_left 2)
  intro n
  nlinarith only [sq_nonneg (a n + p n), sq_nonneg (b n + q n)]

private theorem distance_bound {a b : ℕ → ℝ}
    (ha : Summable (fun n => a n ^ 2)) (hb : Summable (fun n => b n ^ 2))
    (hp : Summable (fun n => p n ^ 2)) (hq : Summable (fun n => q n ^ 2))
    (F : Finset ℕ) :
    (∑' n, ((a n - p n) ^ 2 + (b n - q n) ^ 2)) ≤
      (∑ n ∈ F, ((a n - p n) ^ 2 + (b n - q n) ^ 2)) +
      2 * (tailMass a b F + tailMass p q F) := by
  have hd := distance_summable ha hb hp hq
  rw [← hd.sum_add_tsum_compl (s := F)]
  apply add_le_add le_rfl
  let A := (↑F : Set ℕ)ᶜ
  have h₁ : Summable (fun i : A => a i ^ 2 + b i ^ 2) := (ha.add hb).subtype _
  have h₂ : Summable (fun i : A => p i ^ 2 + q i ^ 2) := (hp.add hq).subtype _
  unfold tailMass
  rw [← h₁.tsum_add h₂, ← tsum_mul_left]
  refine Summable.tsum_le_tsum ?_ (hd.subtype _) ((h₁.add h₂).mul_left 2)
  intro n
  nlinarith only [sq_nonneg (a n + p n), sq_nonneg (b n + q n)]

private theorem tendsto_cut_distance (hxp : ∀ n, Tendsto (fun t => x t n) l (𝓝 (p n)))
    (hvq : ∀ n, Tendsto (fun t => v t n) l (𝓝 (q n))) (F : Finset ℕ) :
    Tendsto (fun t => ∑ n ∈ F, ((x t n - p n) ^ 2 + (v t n - q n) ^ 2)) l (𝓝 0) := by
  have hx : ∀ n, Tendsto (fun t => (x t n - p n) ^ 2) l (𝓝 0) :=
    fun n => by simpa using ((hxp n).sub_const (p n)).pow 2
  have hv : ∀ n, Tendsto (fun t => (v t n - q n) ^ 2) l (𝓝 0) :=
    fun n => by simpa using ((hvq n).sub_const (q n)).pow 2
  simpa using tendsto_finsetSum F (fun n _ => (hx n).add (hv n))

/-- Equality of the two energies forces convergence in the energy norm. -/
theorem strong_of_energy_le (hβ : 0 < β)
    (hp : Summable (fun n => p n ^ 2)) (hq : Summable (fun n => q n ^ 2))
    (hxp : ∀ n, Tendsto (fun t => x t n) l (𝓝 (p n)))
    (hvq : ∀ n, Tendsto (fun t => v t n) l (𝓝 (q n)))
    (hs : ∀ᶠ t in l, Summable (fun n => x t n ^ 2) ∧ Summable (fun n => v t n ^ 2))
    (he : ∀ᶠ t in l, phaseEnergy β (x t) (v t) = E)
    (hle : E ≤ phaseEnergy β p q) :
    Tendsto (fun t => ∑' n, ((x t n - p n) ^ 2 + (v t n - q n) ^ 2)) l (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  let μ := min 1 β
  have hμ : 0 < μ := lt_min zero_lt_one hβ
  have hδ : phaseEnergy β p q - μ * (ε / 8) < phaseEnergy β p q :=
    sub_lt_self _ (by positivity)
  obtain ⟨F, hF⟩ := ((tendsto_full β hp hq).eventually_const_lt hδ).exists
  have htail : tailMass p q F < ε / 8 := by
    apply lt_of_mul_lt_mul_left _ hμ.le
    exact (cut_estimate hβ hp hq F).1.trans_lt (by linarith only [hF])
  have hnear : E - μ * (ε / 8) < cutEnergy β p q F := by linarith only [hF, hle]
  filter_upwards [hs, he, (tendsto_cut β hxp hvq F).eventually_const_lt hnear,
    (tendsto_cut_distance hxp hvq F).eventually_lt_const (show 0 < ε / 2 by positivity)]
    with t hst het hlow hdist
  have ht : tailMass (x t) (v t) F < ε / 8 := by
    apply lt_of_mul_lt_mul_left _ hμ.le
    exact (cut_estimate hβ hst.1 hst.2 F).1.trans_lt (by linarith only [het, hlow])
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (tsum_nonneg (fun _ =>
      add_nonneg (sq_nonneg _) (sq_nonneg _)))]
  exact (distance_bound hst.1 hst.2 hp hq F).trans_lt (by linarith only [hdist, ht, htail])

/-- Strict deficit and escape are equivalent for a conserving trajectory
whose individual coordinates have limits. -/
theorem defect_iff_escape [l.NeBot] (hβ : 0 < β)
    (hxp : ∀ n, Tendsto (fun t => x t n) l (𝓝 (p n)))
    (hvq : ∀ n, Tendsto (fun t => v t n) l (𝓝 (q n)))
    (hs : ∀ᶠ t in l, Summable (fun n => x t n ^ 2) ∧ Summable (fun n => v t n ^ 2))
    (he : ∀ᶠ t in l, phaseEnergy β (x t) (v t) = E) :
    phaseEnergy β p q < E ↔ ∃ c > 0, Escapes l x v c := by
  refine ⟨exists_escape_of_defect hβ hxp hvq hs he, ?_⟩
  rintro ⟨c, hc, h⟩
  obtain ⟨hp, hq⟩ := trace_summable hβ hxp hvq hs he
  have hd := hs.mono fun _ ht => distance_summable ht.1 ht.2 hp hq
  exact lt_of_not_ge fun hle => h.no_strong_subseq hc (hp.add hq) hd tendsto_id
    (strong_of_energy_le hβ hp hq hxp hvq hs he hle)

section String

variable {T : ℝ} {x v : ℝ → ℕ → ℝ} {u : ℝ → ℝ → ℝ}

theorem summable_of_tendsto_energy (hT : 0 < T) (hβ : 0 < β)
    (hxp : ∀ n, Tendsto (fun t => x t n) (𝓝[<] T) (𝓝 (p n)))
    (hvq : ∀ n, Tendsto (fun t => v t n) (𝓝[<] T) (𝓝 (q n)))
    (hs : ∀ t ∈ Ico 0 T, Summable (fun n => x t n ^ 2) ∧ Summable (fun n => v t n ^ 2))
    (he : ∀ t ∈ Ico 0 T, (∑' n, v t n ^ 2) + β * (∑' n, x t n ^ 2) +
      (∑' n, x t n ^ 2) ^ 2 / 2 = E) :
    Summable (fun n => p n ^ 2) ∧ Summable (fun n => q n ^ 2) := by
  have ht : ∀ᶠ t in 𝓝[<] T, t ∈ Ico 0 T := Ico_mem_nhdsLT hT
  exact trace_summable hβ hxp hvq (ht.mono hs) (ht.mono he)

/-- A converse to the escape criterion for the actual string. Together with
coordinatewise trace existence this uses the no-strong-limit conclusion alone,
without assuming divergence in any higher norm. -/
theorem exists_escape_of_noStrongTrace (hT : 0 < T) (hβ : 0 < β)
    (hx : ∀ t ∈ Ico 0 T, ∀ n, freq n * coeff (u t) n = x t n)
    (hv : ∀ t ∈ Ico 0 T, ∀ n, coeff (velocity u t) n = v t n)
    (hp : Summable (fun n => p n ^ 2)) (hq : Summable (fun n => q n ^ 2))
    (hxp : ∀ n, Tendsto (fun t => x t n) (𝓝[<] T) (𝓝 (p n)))
    (hvq : ∀ n, Tendsto (fun t => v t n) (𝓝[<] T) (𝓝 (q n)))
    (hs : ∀ t ∈ Ico 0 T, Summable (fun n => x t n ^ 2) ∧ Summable (fun n => v t n ^ 2))
    (he : ∀ t ∈ Ico 0 T, (∑' n, v t n ^ 2) + β * (∑' n, x t n ^ 2) +
      (∑' n, x t n ^ 2) ^ 2 / 2 = E)
    (hns : NoStrongTrace u T) : ∃ c > 0, Escapes (𝓝[<] T) x v c := by
  have ht : ∀ᶠ t in 𝓝[<] T, t ∈ Ico 0 T := Ico_mem_nhdsLT hT
  have henergy : ∀ᶠ t in 𝓝[<] T, phaseEnergy β (x t) (v t) = E := ht.mono he
  refine exists_escape_of_defect hβ hxp hvq (ht.mono hs) henergy (lt_of_not_ge fun hle => ?_)
  apply (hns p q (hp.add hq)).2
  refine (strong_of_energy_le hβ hp hq hxp hvq (ht.mono hs) henergy hle).congr' ?_
  filter_upwards [ht] with t h₀
  exact tsum_congr fun n => by rw [energyDiff, hx t h₀ n, hv t h₀ n]

end String
end Kirchhoff.Escape
