module

public import Damping.TerminalResult
public import Damping.SineTerminal

@[expose] public section

/-!
# Full-lifetime estimates on the same string solution

Before normalization the entire active packet has mass at least E/2.
The exact amplitudes give the lower bound E/(2β) in the physical string.
The total dissipation is bounded through the terminal instant without
assuming a strong limit there.
-/

noncomputable section
namespace Damping.Terminal.Approximation.Trajectory

open Kirchhoff Set Filter MeasureTheory
open Kirchhoff.Duration
open Damping.String
open scoped Topology

variable {β E G : ℝ} {γ φ : ℝ → ℝ} {P : Approximation β E γ} (S : P.Trajectory)

theorem physical_packet {j : ℕ} {t : ℝ}
    (ht : t / √β ∈ Icc (start S.d j) (start S.d (j+1))) :
    (E / 2) / β ≤ ∑ n ∈ P.packet j, (S.displacement t n ^ 2 + S.speed t n ^ 2) := by
  have hb := P.hβ.1
  refine (div_le_div_of_nonneg_right (S.packet_lower ht) hb.le).trans ?_
  rw [Finset.sum_div]
  apply Finset.sum_le_sum
  intro n hn
  simp only [displacement,speed,Rescale.X,Rescale.V,div_pow,Real.sq_sqrt hb.le,add_div]
  exact add_le_add le_rfl (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
    (by nlinarith [P.hβ.2]))

theorem physical_escape :
    Escape.Escapes (𝓝[<] S.time) S.displacement S.speed ((E/2)/β) := by
  intro R
  have htime := Rescale.time_tendsto P.hβ.1 S.T
  filter_upwards [htime.eventually (eventually_mem_set.mpr (Ico_mem_nhdsLT S.pos)),
    htime.eventually ((tendsto_generation S.d_pos S.summable).eventually (P.high R))]
    with t ht hj
  exact ⟨P.packet (generation S.d (t / √β)),hj,
    S.physical_packet (Ico_subset_Icc_self (generation_mem S.summable ht))⟩

theorem singularity (hG : 0 ≤ G) (hg : ∀ n, |γ (freq n)| ≤ G * freq n)
    (hγ : ∀ n, 0 ≤ γ (freq n)) (hm : P.Moments φ) :
    Solves γ (Ico 0 S.time) (unweight S.displacement 0) (slots S.speed 0)
      (unweight S.displacement) (slots S.speed) ∧
    SmoothRealization S.time (unweight S.displacement) (slots S.speed) ∧
    Blowup S.time (unweight S.displacement) (slots S.speed) ∧
    (∀ t ∈ Ico 0 S.time, ∀ n, freq n * coeff (S.field t) n = S.displacement t n ∧
      coeff (velocity S.field t) n = S.speed t n) ∧
    PhysicalSingularity γ φ S.time ((E/2)/β) S.field :=
  singularity_of_weighted_modes S.time_pos S.normalized.rapidX S.normalized.rapidV
    S.normalized.dx (S.modes.normalized_dv P.hβ.1) hG hg hγ (S.allWeights hm)
    (div_pos (half_pos P.energy_pos) P.hβ.1) S.physical_escape

theorem physical_singularity (hγ : RegularDamping γ) (hφ : Weight φ)
    (hfin : Converges γ φ) (h : P.SparseBound φ) :
    PhysicalSingularity γ φ S.time ((E/2)/β) S.field := by
  obtain ⟨G,hG,hg⟩ := damping_bound_of_regular hγ
  exact (S.singularity hG hg (fun n => hγ.2.1 _ (by unfold freq; positivity))
    (h.moments hγ hφ hfin)).2.2.2.2

/-- In the physical variables the total loss up to and including the
improper endpoint is at most one quarter of the initial energy. -/
theorem lifetime (h : PhysicalSingularity γ φ S.time ((E/2)/β) S.field) :
    IntegrableOn (spatialPower γ S.field) (Ico 0 S.time) ∧
    ∃ L ∈ Icc (3 * (E / β^2) / 4) (E / β^2),
      Tendsto (doubledEnergy S.field) (𝓝[<] S.time) (𝓝 L) ∧
      L + 4 * (∫ s in Ico 0 S.time, spatialPower γ S.field s) = E / β^2 ∧
      4 * (∫ s in Ico 0 S.time, spatialPower γ S.field s) ≤ (E / β^2) / 4 := by
  obtain ⟨hi,L,_,_,ht,he⟩ := h.lifetime
  rw [S.energy_initial] at he
  have hL : L ∈ Icc (3 * (E / β^2) / 4) (E / β^2) := by
    apply isClosed_Icc.mem_of_tendsto ht
    filter_upwards [Ico_mem_nhdsLT S.time_pos] with t htime using S.retained htime
  exact ⟨hi,L,hL,ht,he,by linarith only [hL.1,he]⟩

/-- An arbitrary proved upper bound on the finite losses survives the
limit. In particular one can preserve the full scale-dependent estimate
before reducing it to the fixed quarter-energy allowance. -/
theorem retained_of_cost {δ t : ℝ}
    (hcost : ∀ᶠ N in atTop, ∀ s ∈ Icc 0 (P.finish N),
      E - δ ≤ modalEnergy β (P.X N) (P.V N) s)
    (ht : t ∈ Ico 0 S.time) :
    E / β^2 - δ / β^2 ≤ doubledEnergy S.field t := by
  have ht' := Rescale.time_mem P.hβ.1 ht
  rw [S.energy_physical ht,← sub_div]
  apply div_le_div_of_nonneg_right _ (sq_nonneg β)
  apply ge_of_tendsto (S.energy_limit ht')
  filter_upwards [S.strict.tendsto_atTop.eventually hcost,S.before ht'] with N hN hsub
  exact hN _ (hsub ⟨ht'.1,le_rfl⟩)

theorem total_loss_le {δ : ℝ}
    (hcost : ∀ᶠ N in atTop, ∀ s ∈ Icc 0 (P.finish N),
      E - δ ≤ modalEnergy β (P.X N) (P.V N) s)
    (h : PhysicalSingularity γ φ S.time ((E/2)/β) S.field) :
    4 * (∫ s in Ico 0 S.time, spatialPower γ S.field s) ≤ δ / β^2 := by
  obtain ⟨_,L,_,ht,he,_⟩ := S.lifetime h
  have hL : E / β^2 - δ / β^2 ≤ L := by
    apply ge_of_tendsto ht
    filter_upwards [Ico_mem_nhdsLT S.time_pos] with t ht using S.retained_of_cost hcost ht
  linarith only [he,hL]

end Damping.Terminal.Approximation.Trajectory
