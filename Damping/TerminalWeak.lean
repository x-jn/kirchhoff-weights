module

public import Damping.TerminalEndpoint
public import Damping.TerminalSingularity

@[expose] public section

/-!
# Weak terminal trace and the separate nonlinear energy deficit

For the actual string solution the total decrease splits into the
integrated damping loss and the remaining energy lost under weak
convergence. The latter is bounded below by half the initial energy.
The estimates adapt Jianuo Xu, Kirchhoff/Analysis/Trace.lean,
ce2beb3e420baa4b9fc26f1520cacfe27ef0c743 (CC BY 4.0).
-/

noncomputable section
namespace Damping.Terminal.Approximation.Trajectory

open Kirchhoff Set Filter MeasureTheory
open Damping.String
open scoped Topology

variable {β E : ℝ} {γ φ : ℝ → ℝ} {P : Approximation β E γ} (S : P.Trajectory)

theorem domains (t : ℝ) (ht : t ∈ Ico 0 S.time) :
    InDomain (1/2) (S.field t) ∧ InDomain 0 (velocity S.field t) :=
  ⟨(S.solves.all_domains S.normalized.rapidX.div_freq S.normalized.rapidV ht _).1,
    (S.solves.all_domains S.normalized.rapidX.div_freq S.normalized.rapidV ht _).2⟩

theorem coefficients {t : ℝ} (ht : t ∈ Ico 0 S.time) (n : ℕ) :
    freq n * coeff (S.field t) n = S.displacement t n ∧
    coeff (velocity S.field t) n = S.speed t n := by
  obtain ⟨hu,hv⟩ := S.solves.coefficients S.normalized.rapidX.div_freq
    S.normalized.rapidV ht n
  exact ⟨(congrArg (freq n * ·) hu).trans (freq_mul_unweight S.displacement t n),hv⟩

/-- Quantitative lower bound at any physical time in a given generation,
with both endpoints included. -/
theorem moment_lower {t r q : ℝ} {j : ℕ} (hq : 0 ≤ q) (hr : 0 ≤ r)
    (hpacket : ∀ n ∈ P.packet j, r ≤ freq n)
    (ht : t ∈ Icc (√β * Duration.start S.d j) (√β * Duration.start S.d (j+1))) :
    ((E / 2) / β) * r ^ (4*q) ≤
      normSq (1/2 + q) (S.field t) + normSq q (velocity S.field t) := by
  have hb := Real.sqrt_pos_of_pos P.hβ.1
  have hs : t / √β ∈ Icc (Duration.start S.d j) (Duration.start S.d (j+1)) :=
    ⟨(le_div_iff₀' hb).mpr ht.1,(div_le_iff₀' hb).mpr ht.2⟩
  have ht' : t ∈ Ico 0 S.time :=
    ⟨(mul_nonneg hb.le (S.start_nonneg j)).trans ht.1,
      ht.2.trans_lt (mul_lt_mul_of_pos_left (S.start_lt _) hb)⟩
  have hdom := S.solves.all_domains S.normalized.rapidX.div_freq S.normalized.rapidV ht'
  have hd := (hdom (1/2 + q)).1
  have hv := (hdom q).2
  rw [weightedEnergy_eq hd hv]
  refine Escape.moment_lower (by positivity) hr hpacket ?_ (summable_weightedEnergy hd hv)
  apply (S.physical_packet hs).trans
  refine Finset.sum_le_sum fun n _ => ?_
  rw [(S.coefficients ht' n).1,(S.coefficients ht' n).2]

abbrev path := energyPath S.field S.time S.domains

theorem path_coordinates {t : ℝ} (ht : t ∈ Ico 0 S.time) (n : ℕ) :
    (S.path t).1 n = S.displacement t n ∧ (S.path t).2 n = S.speed t n := by
  rw [path,energyPath_fst S.domains ht,energyPath_snd S.domains ht]
  exact S.coefficients ht n

theorem path_energy {t : ℝ} (ht : t ∈ Ico 0 S.time) :
    Trace.energy (S.path t) = doubledEnergy S.field t := by
  rw [S.energy_physical ht,← S.modes.energy P.hβ.1 ht,
    Trace.energy_eq,Rescale.traceEnergy,modalEnergy,one_mul]
  unfold modalStrain
  have hx (n : ℕ) := (S.path_coordinates ht n).1
  have hv (n : ℕ) := (S.path_coordinates ht n).2
  simp only [hx,hv,displacement,speed]

theorem weak_trace :
    Tendsto (fun t => toWeakSpace ℝ _ (S.path t))
      (𝓝[<] S.time) (𝓝 (toWeakSpace ℝ _ S.trace)) := by
  have hevent : ∀ᶠ t in 𝓝[<] S.time, t ∈ Ico 0 S.time := Ico_mem_nhdsLT S.time_pos
  refine Trace.weak_pair (C := E / β^2 + 1) ?_ ?_ ?_
  · filter_upwards [hevent] with t ht
    have h := (S.retained ht).2
    rw [← S.path_energy ht,Trace.energy] at h
    constructor
    · nlinarith only [h,sq_nonneg (‖(S.path t).1‖ - 1 / 2),sq_nonneg ‖(S.path t).2‖,
        sq_nonneg (‖(S.path t).1‖ ^ 2)]
    · nlinarith only [h,sq_nonneg (‖(S.path t).2‖ - 1 / 2),sq_nonneg ‖(S.path t).1‖,
        sq_nonneg (‖(S.path t).1‖ ^ 2)]
  · intro n
    exact (S.trace_limits n).1.congr' (hevent.mono fun _ ht => (S.path_coordinates ht n).1.symm)
  · intro n
    exact (S.trace_limits n).2.congr' (hevent.mono fun _ ht => (S.path_coordinates ht n).2.symm)

theorem gap {t : ℝ} (ht : t ∈ Ico 0 S.time) :
    (E / β^2) / 2 ≤ doubledEnergy S.field t - Trace.energy S.trace := by
  linarith only [S.trace_energy_le,(S.retained ht).1]

/-- The term D is the nonlinear defect of the weak limit, after all
damping loss over the lifetime has been accounted for. -/
theorem defect (h : PhysicalSingularity γ φ S.time ((E/2)/β) S.field) :
    ∃ D ≥ (E / β^2) / 2,
      Tendsto (doubledEnergy S.field) (𝓝[<] S.time) (𝓝 (Trace.energy S.trace + D)) ∧
      Trace.energy S.trace + D + 4 * (∫ s in Ico 0 S.time, spatialPower γ S.field s) =
        E / β^2 := by
  obtain ⟨_,L,hL,ht,he,_⟩ := S.lifetime h
  refine ⟨L - Trace.energy S.trace, by linarith only [hL.1,S.trace_energy_le], ?_⟩
  rw [show Trace.energy S.trace + (L - Trace.energy S.trace) = L by ring]
  exact ⟨ht,he⟩

open Kirchhoff.Dirichlet

/-- The same weak limit in the displacement graph and velocity spaces. -/
theorem weak_graph :
    Tendsto (fun t => toWeakSpace ℝ _ (Trace.view (physicalPath S.field S.time S.domains t)))
      (𝓝[<] S.time)
      (𝓝 (toWeakSpace ℝ _ (Trace.view (coordinates.symm S.trace)))) := by
  have ht := (WeakSpace.map Trace.synthesize).continuous.continuousAt.tendsto.comp S.weak_trace
  change Tendsto (fun t => toWeakSpace ℝ _ (Trace.synthesize
      (energyPath S.field S.time S.domains t))) (𝓝[<] S.time)
    (𝓝 (toWeakSpace ℝ _ (Trace.view (coordinates.symm S.trace)))) at ht
  simpa only [Kirchhoff.Terminal.Approximation.view_path S.domains] using ht

end Damping.Terminal.Approximation.Trajectory
