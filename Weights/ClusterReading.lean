module

public import Weights.ClusterActive
public import Weights.ClusterTrialCompare

@[expose] public section

/-!
# The final reading before matching

The last node of an unmatched trial has no outgoing trajectory.
The unweighted moment estimate still gives the signed energy
identity and a uniform bound for every central coordinate.
-/

noncomputable section

namespace Kirchhoff.Weights.Cluster

open MeasureTheory Finset

variable {ι : Type*} [Fintype ι] {D : ι → Param} {r : ι → ℝ}
    {ν : ∀ j, Measure (Band (D j) (r j))} [∀ j, IsProbabilityMeasure (ν j)]
    {H β T : ℝ} {L : ι → ℝ} {p : Packets D r}

theorem Profile.final_energy (a : Profile ν β H T L p) {z : ι → Pair}
    (he : energy ν β z 0 ≤ H) (ht : (∑ j, tolerance (r j)) ≤ 1)
    {h : Packets D r} (hh : ∀ j, ‖h j‖ ≤ tolerance (r j)) :
    |energy ν β z h - energy ν β z 0| ≤ energyFactor β H * ∑ j, tolerance (r j) := by
  let L₀ := fun _ : ι => (1:ℝ)
  have ha : Profile ν β H T (excess L₀) 0 := by
    refine ⟨a.one,a.time,a.beta,a.upper,a.lower,excess_nonneg (fun _ => le_rfl),?_,?_⟩
    · intro j
      exact Filter.Eventually.of_forall fun q => by
        change |(0:ℝ)| ≤ _
        simpa [excess,L₀] using a.pos.le
    exact fun j => Filter.Eventually.of_forall fun _ => le_rfl
  have hb : initialBudget L₀ (fun j => tolerance (r j)) z ≤ 1 := by
    refine (sum_le_sum ?_).trans ht
    intro j _
    simpa [L₀,excess,sq] using
      mul_le_of_le_one_right (tolerance_pos (r j)).le (tolerance_le_one _)
  have h₀ : ∀ j, ‖(0 : Packets D r) j‖ ≤ tolerance (r j) :=
    fun j => by simpa using (tolerance_pos (r j)).le
  have hl : ∀ j, 1 ≤ L₀ j := fun _ => le_rfl
  have hm := ha.initial_pair he he h₀ h₀ hl hb hb
  have hM : 0 ≤ chartMoment H := by unfold chartMoment; positivity
  refine (energy_change_bound ν β z z hh h₀ hl hM hm).trans
    (mul_le_mul_of_nonneg_left ?_ (energyFactor_nonneg β H))
  simp only [pathGap,sub_self,norm_zero,mul_zero,sum_const_zero,Pi.zero_apply,sub_zero,zero_add]
  exact sum_le_sum fun j _ => hh j

theorem Profile.reading_bound (a : Profile ν β H T L p) {z : ι → Pair}
    {h : Packets D r} (hh : ∀ j, ‖h j‖ ≤ tolerance (r j))
    (he : energy ν β z h ≤ H) (j : ι) : ‖z j‖ ≤ 2*H := by
  have ha := a.total ((energy_assemble ν β z h).trans_le he)
  rw [strain_zero,kinetic_zero,← sum_add_distrib] at ha
  have hs : position2 ν (assemble z h) j + velocity2 ν (assemble z h) j ≤ H * H :=
    (single_le_sum (f := fun l => position2 ν (assemble z h) l + velocity2 ν (assemble z h) l)
      (fun l _ => add_nonneg (position2_nonneg ν _ l) (velocity2_nonneg ν _ l))
      (mem_univ j)).trans ha
  have hz := ((pair_average ν z hh j).1).trans hs
  have hu := pow_le_pow_left₀ (tolerance_pos (r j)).le (tolerance_le_one _) 2
  nlinarith only [hz,hu,a.one,norm_nonneg (z j)]

end Kirchhoff.Weights.Cluster

namespace Kirchhoff.Unified.Stage.Restore.Clock.PacketSystem.Trials

open MeasureTheory Cascade Weights.Cluster

variable {σ : Type} {p M : ℕ} [NeZero p] {c : Clock σ p M}
    {D : support M → Param} {r : support M → ℝ}
    {ν : ∀ j, Measure (Band (D j) (r j))} [∀ j, IsProbabilityMeasure (ν j)]
    {g : c.PacketSystem D r ν} {H B C : ℝ} {i : ℕ}
    {X : Type*} [TopologicalSpace X] {z : X → c.Path}
    {κ : X → ℕ → Packets D r → ℝ} {L : ℕ → support M → ℝ}
    (q : g.Trials z κ L H B C) (x : X)
include q

theorem reading_energy (hi : i ≤ c.N) (ht : (∑ j, tolerance (r j)) ≤ 1)
    (hE : c.energyAt (z x) i ≤ H)
    (hm : energyFactor g.β H * (∑ j, tolerance (r j)) ≤ c.margin g.β (z x) i) :
    energy ν g.β (g.point (z x) (κ x) i) (g.error (z x) (κ x) i) = c.energyAt (z x) i := by
  have ha := (q.window x).profile 0 g.start
  have he := c.packet_reserve ν g.start g.β (z x) (κ x) hi
  have hm₀ := (mul_nonneg (energyFactor_nonneg _ _)
    (Finset.sum_nonneg fun _ _ => (tolerance_pos _).le)).trans hm
  have h₀ := he.trans_le ((sub_le_self _ hm₀).trans hE)
  have hh : ∀ j, ‖g.error (z x) (κ x) i j‖ ≤ tolerance (r j) := q.inside x i hi
  have hd := (ha.final_energy h₀ ht hh).trans hm
  let l := c.marked g.start i
  let y := (c.packetPath (z x) (κ x)).base i
  have hθ : (g.θ i)^2 = 1 := by rw [← sq_abs,q.sign i hi,one_pow]
  refine sectionVelocity_energy ν l y (g.error (z x) (κ x) i) hθ ?_
  refine add_nonneg ?_ (sq_nonneg _)
  apply sub_nonneg.mpr
  change energy ν g.β (replaceV (c.marked g.start i) ((c.packetPath (z x) (κ x)).base i) 0)
    (g.error (z x) (κ x) i) ≤ c.energyAt (z x) i
  linarith only [he,(abs_le.mp hd).2]

theorem reading_bound (hi : i ≤ c.N) (ht : (∑ j, tolerance (r j)) ≤ 1)
    (hE : c.energyAt (z x) i ≤ H)
    (hm : energyFactor g.β H * (∑ j, tolerance (r j)) ≤ c.margin g.β (z x) i)
    (j : support M) : ‖g.point (z x) (κ x) i j‖ ≤ 2*H :=
  ((q.window x).profile 0 g.start).reading_bound
    (h := g.error (z x) (κ x) i) (q.inside x i hi)
    ((q.reading_energy x hi ht hE hm).trans_le hE) j

end Kirchhoff.Unified.Stage.Restore.Clock.PacketSystem.Trials
