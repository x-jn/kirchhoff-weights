module

public import Kirchhoff.Cascade.Exclusions
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Tactic.FinCases

@[expose] public section

/-!
# A compact box of admissible active frequencies

Only the factors of the present and the following generation occur in an edge.
A neighborhood of each of the four nominal data therefore gives one compact
set of admissible active frequencies, before the band width or periodicity
of the factors is chosen. The same coordinates are used at both ends of each
planar edge and for the retained oscillator on each switch.
-/

noncomputable section

namespace Kirchhoff.Cascade.Factors.Profile

open Function Set Filter Metric Letter
open scoped Topology

/-- In order, the four factors belong to the F and G labels of generation
`j`, followed by the F and G labels of generation `j+1`. -/
abbrev Quad := Fin 4 → ℝ

/-- The four edges in one generation, expressed in that generation's time units. -/
def template (a f g : ℝ) (r : Fin 4) (z : Quad) : EdgeData :=
  let x := (f * z 0, g * z 1)
  let y := (a * f * z 2, g * z 1)
  let u := (a * f * z 2, a * g * z 3)
  (r, if r = 0 then (x,y) else if r = 1 then (y,y) else if r = 2 then (y,u) else (u,u))

/-- Nominal data, without perturbation. -/
def nominal (a f g : ℝ) (r : Fin 4) : EdgeData := template a f g r (fun _ => 1)

theorem nominal_edges (a f g : ℝ) :
    nominal a f g 0 = (0,(f,g),(a*f,g)) ∧
    nominal a f g 1 = (1,(a*f,g),(a*f,g)) ∧
    nominal a f g 2 = (2,(a*f,g),(a*f,a*g)) ∧
    nominal a f g 3 = (3,(a*f,a*g),(a*f,a*g)) := by
  simp [nominal, template]

theorem continuous_template (a f g : ℝ) (r : Fin 4) :
    Continuous (template a f g r) := by
  unfold template
  fin_cases r <;> simp <;> (repeat' apply And.intro) <;> fun_prop

variable {a f g : ℝ} {p : ℕ} [NeZero p]

/-- The four relevant coordinates of an arbitrarily long periodic array. -/
def factors (b : Values p) (j : ℕ) : Quad :=
  ![b (slot p (j,F)), b (slot p (j,G)), b (slot p (j+1,F)), b (slot p (j+1,G))]

theorem continuous_factors (j : ℕ) :
    Continuous (fun b : Values p => factors b j) := by
  apply continuous_pi
  intro i
  fin_cases i <;> exact continuous_apply _

theorem localFreq_now (ha : 0 < a) (f g : ℝ) (b : Values p) (m : ℕ) (d : Letter) :
    localFreq a f g b m (m / 4,d) =
      base f g d * b (slot p (m / 4,d)) := by
  simp only [localFreq, Ω, mul_assoc]
  exact inv_mul_cancel_left₀ (pow_pos ha _).ne' _

theorem localFreq_next (ha : 0 < a) (f g : ℝ) (b : Values p) (m : ℕ) (d : Letter) :
    localFreq a f g b m (m / 4 + 1,d) =
      a * base f g d * b (slot p (m / 4+1,d)) := by
  simp only [localFreq, Ω, pow_succ, mul_assoc]
  exact inv_mul_cancel_left₀ (pow_pos ha _).ne' _

theorem edge_eq (ha : 0 < a) (f g : ℝ) (b : Values p) (m : ℕ) :
    edgeData a f g b m =
      template a f g (Fin.ofNat 4 m) (factors b (m/4)) := by
  have hs : Fin.ofNat 4 m = 0 ∨ Fin.ofNat 4 m = 1 ∨ Fin.ofNat 4 m = 2 ∨
      Fin.ofNat 4 m = 3 := by
    generalize Fin.ofNat 4 m = r
    fin_cases r <;> decide
  rcases hs with h|h|h|h
  all_goals
    have he := congrArg Fin.val h
    norm_num [Fin.val_ofNat] at he
    simp only [edgeData, markPair, h]
    repeat first
      | rw [show (m+3)/4 = m/4 by omega]
      | rw [show (m+3)/4 = m/4 + 1 by omega]
      | rw [show (m+1)/4 = m/4 by omega]
      | rw [show (m+1)/4 = m/4 + 1 by omega]
      | rw [show (m+1+3)/4 = m/4 + 1 by omega]
      | rw [show (m+1+1)/4 = m/4 by omega]
      | rw [show (m+1+1)/4 = m/4 + 1 by omega]
    simp [localFreq_now ha, localFreq_next ha, template, factors, base]

/-- The terminal mark of one edge is the initial mark of the next. The
rescaling is one within a generation and is exactly `a` at its boundary. -/
theorem shared_pair (ha : 0 < a) (f g : ℝ) (b : Values p) (m : ℕ) :
    (edgeData a f g b m).2.2 =
      a ^ ((m+1)/4 - m/4) • (edgeData a f g b (m+1)).2.1 := by
  have hs (i : Label) :
      localFreq a f g b m i = a ^ ((m+1)/4 - m/4) * localFreq a f g b (m+1) i := by
    rw [localFreq, localFreq, ← mul_assoc, pow_sub₀ a ha.ne' (by omega : m / 4 ≤ (m + 1) / 4)]
    field_simp
  exact Prod.ext (hs _) (hs _)

/-- A separate neighborhood may be used for each edge, including the two
planar edges. A single radius works on the closed box, simultaneously in all
periods and all generations. -/
theorem uniform_radius_of_preimage (a f g : ℝ) {U : Fin 4 → Set EdgeData}
    (hU : ∀ r : Fin 4, template a f g r ⁻¹' U r ∈ 𝓝 (fun _ => 1)) :
    ∃ d : ℝ, 0 < d ∧ d < 1 ∧ ∀ r : Fin 4,
      MapsTo (template a f g r) (closedBall (fun _ => 1) d) (U r) := by
  have he : ∀ᶠ z : Quad in 𝓝 (fun _ => 1), ∀ r : Fin 4, template a f g r z ∈ U r :=
    eventually_all.mpr fun r => hU r
  obtain ⟨c, hc, hsub⟩ := Metric.mem_nhds_iff.mp he
  obtain ⟨d, hd, hu⟩ := exists_between (lt_min hc zero_lt_one)
  refine ⟨d, hd, (lt_min_iff.mp hu).2, fun r z hz => ?_⟩
  exact hsub (Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hz).trans_lt
    (lt_min_iff.mp hu).1)) r

theorem uniform_radius (a f g : ℝ) {U : Fin 4 → Set EdgeData}
    (hU : ∀ r : Fin 4, U r ∈ 𝓝 (nominal a f g r)) :
    ∃ d : ℝ, 0 < d ∧ d < 1 ∧ ∀ r : Fin 4,
      MapsTo (template a f g r) (closedBall (fun _ => 1) d) (U r) :=
  uniform_radius_of_preimage a f g fun r =>
    (continuous_template a f g r).continuousAt.preimage_mem_nhds (hU r)

theorem factors_closed {b : Values p} {d : ℝ} (hd : 0 ≤ d)
    (hb : ∀ i, b i ∈ Icc (1-d) (1+d)) (j : ℕ) :
    factors b j ∈ closedBall (fun _ => 1) d := by
  have hx (i : Fin p × Letter) : dist (b i) 1 ≤ d := by
    rw [Real.dist_eq, abs_le]
    constructor <;> linarith [(hb i).1, (hb i).2]
  rw [Metric.mem_closedBall, dist_pi_le_iff hd]
  intro r
  fin_cases r <;> exact hx _

/-- A compact set containing all perturbed active data, uniform in the choice of
the period, including perturbations lying on the boundary of the factor box. -/
theorem compact_box_closed_of_preimage (ha : 0 < a) (f g : ℝ) {U : Set EdgeData}
    (hU : ∀ r : Fin 4, template a f g r ⁻¹' U ∈ 𝓝 (fun _ => 1)) :
    ∃ lo hi : ℝ, 0 < lo ∧ lo < 1 ∧ 1 < hi ∧ ∃ S : Set EdgeData, IsCompact S ∧ S ⊆ U ∧
      ∀ (p : ℕ) [NeZero p], ∀ b : Values p, (∀ i, b i ∈ Icc lo hi) →
        ∀ m, edgeData a f g b m ∈ S := by
  obtain ⟨d, hd, hd', hsub⟩ := uniform_radius_of_preimage a f g (U := fun _ => U) hU
  let B : Set Quad := closedBall (fun _ => 1) d
  refine ⟨1-d, 1+d, by linarith, by linarith, by linarith,
    ⋃ r : Fin 4, template a f g r '' B, ?_, ?_, ?_⟩
  · exact isCompact_iUnion fun r =>
      (isCompact_closedBall _ _).image (continuous_template a f g r)
  · apply iUnion_subset
    intro r
    exact (hsub r).image_subset
  · intro p hp b hb m
    rw [edge_eq ha]
    exact mem_iUnion.mpr ⟨_, _, factors_closed hd.le hb _, rfl⟩

theorem compact_box_of_preimage (ha : 0 < a) (f g : ℝ) {U : Set EdgeData}
    (hU : ∀ r : Fin 4, template a f g r ⁻¹' U ∈ 𝓝 (fun _ => 1)) :
    ∃ lo hi : ℝ, 0 < lo ∧ lo < 1 ∧ 1 < hi ∧ ∃ S : Set EdgeData, IsCompact S ∧ S ⊆ U ∧
      ∀ (p : ℕ) [NeZero p], ∀ b : Values p, b ∈ box lo hi →
        ∀ m, edgeData a f g b m ∈ S := by
  obtain ⟨lo, hi, hlo, hx, hhi, S, hS, hsub, hmem⟩ := compact_box_closed_of_preimage ha f g hU
  exact ⟨lo, hi, hlo, hx, hhi, S, hS, hsub,
    fun p _ b hb => hmem p b (fun i => Ioo_subset_Icc_self (hb i))⟩

theorem compact_box (ha : 0 < a) (f g : ℝ) {U : Set EdgeData}
    (hU : ∀ r : Fin 4, U ∈ 𝓝 (nominal a f g r)) :
    ∃ lo hi : ℝ, 0 < lo ∧ lo < 1 ∧ 1 < hi ∧ ∃ S : Set EdgeData, IsCompact S ∧ S ⊆ U ∧
      ∀ (p : ℕ) [NeZero p], ∀ b : Values p, b ∈ box lo hi →
        ∀ m, edgeData a f g b m ∈ S :=
  compact_box_of_preimage ha f g fun r =>
    (continuous_template a f g r).continuousAt.preimage_mem_nhds (hU r)

end Kirchhoff.Cascade.Factors.Profile
