module

public import Weights.ClusterTrial
public import Weights.ClusterGate

@[expose] public section

/-!
# From a scalar trial input to the marked packet input

At zero correction the two root formulas coincide, with their chosen
signs. Throughout the correction tube the shift of every marked pair
is controlled by the sum of the packet tolerances.
-/

noncomputable section

namespace Kirchhoff.Unified.Stage.Restore.Clock.PacketSystem

open MeasureTheory Set Cascade Weights.Cluster
open scoped Classical

variable {σ : Type} {p M : ℕ} [NeZero p] {c : Clock σ p M}
  {D : support M → Param} {r : support M → ℝ}
  {ν : ∀ j, Measure (Band (D j) (r j))} [∀ j, IsProbabilityMeasure (ν j)]
  (a : c.PacketSystem D r ν) {H δ : ℝ} {L : ℕ → support M → ℝ}
  {z : c.Path} {κ : ℕ → Packets D r → ℝ} {i : ℕ}

def restoredAt (z : c.Path) (i : ℕ) (g : Packets D r) :=
  restored ν (c.marked a.start i) (a.θ i) a.β (c.energyAt z i) (fun j => c.read i j.val z) g

theorem flat_restored (z : c.Path) (hi : i ≤ c.N) (j : support M) :
    a.restoredAt z i 0 j = c.state a.β a.θ z i j.val := by
  by_cases hj : j = c.marked a.start i
  · subst j
    have he := c.packet_reserve ν a.start a.β z (fun _ _ => 0) hi
    have hz := c.packetPath_zero a.start z (D := D) (r := r) (fun _ _ => 0) hi
    rw [c.marked_val a.start hi,c.state_low]
    change restored ν (c.marked a.start i) (a.θ i) a.β (c.energyAt z i)
      ((c.packetPath z (D := D) (r := r) (fun _ _ => 0)).base i) 0 (c.marked a.start i) = _
    rw [restored,sectionVelocity,lowRoot,he]
    simp [replaceV,hz,meanV]
  have hl : j.val ≠ c.omitted i := fun h =>
    hj (Subtype.ext (h.trans (c.marked_val a.start hi).symm))
  rw [state,sectionPair_other hl]
  simp [restoredAt,restored,replaceV,hj,chart]

def markFactor (β H δ : ℝ) := 1 + velocityCost β (chartMoment H) δ

theorem markFactor_nonneg (β H : ℝ) (hd : 0 < δ) : 0 ≤ markFactor β H δ := by
  unfold markFactor velocityCost chartMoment
  positivity

theorem restored_le
    (m : (c.packetPath z κ).Window (ν := ν) (β := a.β) (T := a.T)
      (ρ := a.ρ) (c.marked a.start) c.N H L)
    (hi : i < c.N) (hθ : |a.θ i| = 1) (hd : 0 < δ)
    (hr : δ^2 + energyFactor a.β H * (∑ j, tolerance (r j)) ≤ c.margin a.β z i)
    {g : Packets D r} (hg : g ∈ Candidate.Tube D r) (j : support M) :
    ‖a.restoredAt z i g j - a.restoredAt z i 0 j‖ ≤
      velocityCost a.β (chartMoment H) δ * ∑ j, tolerance (r j) := by
  let l := c.marked a.start i
  let x := a.restoredAt z i g
  let y := a.restoredAt z i 0
  let ε := fun j => tolerance (r j)
  have hε (j : support M) : 0 ≤ ε j := (tolerance_pos _).le
  have h₀ : (0 : Packets D r) ∈ Candidate.Tube D r := fun j => by simpa using hε j
  have hK : 0 ≤ velocityCost a.β (chartMoment H) δ := by
    unfold velocityCost chartMoment
    positivity
  have ho (k : support M) (hk : k ≠ l) : x k = y k := by
    simp [x,y,restoredAt,restored,replaceV,show k ≠ c.marked a.start i from hk]
  change ‖x j-y j‖ ≤ _
  by_cases hj : j = l
  · subst j
    have he : energy ν a.β x g = c.energyAt z i ∧ δ ≤ a.θ i * ((x l).2 + meanV ν l g) :=
      a.signed_energy m hi hθ hr hg
    have he' : energy ν a.β y 0 = c.energyAt z i ∧ δ ≤ a.θ i * ((y l).2 + meanV ν l 0) :=
      a.signed_energy m hi hθ hr h₀
    have hs (f : Packets D r) : initialBudget (L i) ε (a.restoredAt z i f) ≤ 1 := by
      rw [restoredAt,restored,initialBudget_replaceV _ (m.active i hi)]
      exact initialBudget_le_one (m.profile i hi).one a.time (m.unit i hi) (m.small i hi)
    have ht : (a.θ i)^2 = 1 := by rw [← sq_abs,hθ,one_pow]
    have hv := (m.profile i hi).initial_pair (z := x) (y := y) (κ := ε) (M := 1)
      (he.1.trans_le (m.energy i hi)) (he'.1.trans_le (m.energy i hi)) hg h₀
      (m.unit i hi) (hs g) (hs 0)
    have hv' := low_velocity_delta ν (z := x) (y := y) (h := g) (g := 0)
      (L := L i) (κ := ε) (M := chartMoment H) l ht hd he.2 (hd.le.trans he'.2)
      hg h₀ (m.unit i hi) (show 0 ≤ chartMoment H by unfold chartMoment; positivity) hv a.β
    have hxy : (x l).1 = (y l).1 := by simp only [x,y,restoredAt,restored,replaceV]
    refine (low_gap l (z := x) (y := y) hxy).trans_le
      (hv'.trans (mul_le_mul_of_nonneg_left ?_ hK))
    rw [he.1,he'.1,sub_self,abs_zero,zero_add,baseDistance,
      replaceV_eq (low := l) (z := x) (w := y) hxy ho]
    simp only [pathGap,sub_self,norm_zero,mul_zero,Finset.sum_const_zero,Pi.zero_apply,
      sub_zero,zero_add]
    exact Finset.sum_le_sum fun j _ => hg j
  rw [ho j hj,sub_self,norm_zero]
  exact mul_nonneg hK (Finset.sum_nonneg fun j _ => hε j)

theorem input_le
    (m : (c.packetPath z κ).Window (ν := ν) (β := a.β) (T := a.T)
      (ρ := a.ρ) (c.marked a.start) c.N H L)
    (hi : i < c.N) (hθ : |a.θ i| = 1) (hd : 0 < δ)
    (hr : δ^2 + energyFactor a.β H * (∑ j, tolerance (r j)) ≤ c.margin a.β z i)
    {g : Packets D r} (hg : g ∈ Candidate.Tube D r) (j : support M) :
    ‖central (a.input z i g) j - c.state a.β a.θ z i j.val‖ ≤
      markFactor a.β H δ * ∑ j, tolerance (r j) := by
  rw [← a.flat_restored z hi.le,markFactor,add_mul,one_mul]
  change ‖assemble (a.restoredAt z i g) g j (centre D r j) - a.restoredAt z i 0 j‖ ≤ _
  rw [assemble_apply,add_comm,add_sub_assoc]
  exact (norm_add_le _ _).trans (add_le_add (((g j).norm_coe_le_norm _).trans
    ((hg j).trans (Finset.single_le_sum (fun k _ => (tolerance_pos (r k)).le)
      (Finset.mem_univ j)))) (a.restored_le m hi hθ hd hr hg j))

end Kirchhoff.Unified.Stage.Restore.Clock.PacketSystem
