module

public import Unified.ZeroData
public import Unified.ZeroRapid
public import Damping.SineLift

@[expose] public section

/-!
# The singular undamped trajectory as a spectral counterexample

The normalization changes only by the insertion of slot zero. We keep
the original two initial functions, terminal time, velocity and smooth
physical solution. In particular, the stronger no-trace conclusion is
retained separately from the spectral blow-up assertion.
-/

noncomputable section
namespace Kirchhoff.Threshold.Zero

open Weights Set Filter MeasureTheory
open Damping.String (AllWeights Solves SmoothRealization Blowup Counterexample
  solves_of_modes force basis basis_succ HigherEnergy higherTerm)
open scoped Topology

variable {φ f g : ℝ → ℝ} {u : ℝ → ℝ → ℝ} {T t : ℝ}

theorem spectral (hT : 0 < T) (hu : SmoothSolution u T f g)
    (hd : ∀ q : ℝ, 0 ≤ q → InDomain q (u 0) ∧ InDomain q (velocity u 0)) :
    Solves (fun _ => 0) (Ico 0 T) (data f) (data g) (lift u) (lift (velocity u)) := by
  obtain ⟨ha,hb⟩ := rapid hu hd
  rw [← data_eq (initial_ae hu).1,← data_eq (initial_ae hu).2]
  change Solves _ _ (lift u 0) (lift (velocity u) 0) _ _
  rw [lift_eq_slots,lift_eq_slots]
  refine solves_of_modes hT ha hb (fun r hr n => (ClassicalModes.derivatives hu hr n).1) ?_
  intro r hr n
  apply (ClassicalModes.derivatives hu hr n).2.congr_deriv
  rw [stiffness_eq hu hr,force]
  ring

theorem sine_expansion (hf : ContinuousOn f (Icc 0 Real.pi))
    (hd : ∀ q : ℝ, 0 ≤ q → InDomain q f) {x : ℝ} (hx : x ∈ Icc 0 Real.pi) :
    HasSum (fun n => data f n * basis n x) (f x) := by
  have hm := moments_of_domains hd
  rw [← dc_sineSeries_eqOn hf hm hx,← hasSum_nat_add_iff' 1,Finset.sum_range_one,
    data_zero,zero_mul,sub_zero]
  simpa only [data_succ,basis_succ,sineSeries] using (summable_sineSeries hm.summable x).hasSum

/-- The realization is literally the given field and its physical time
derivative, including the endpoints of the closed spatial interval. -/
theorem realization (hu : SmoothSolution u T f g)
    (hd : ∀ t ∈ Ico 0 T, ∀ q : ℝ, 0 ≤ q → InDomain q (u t) ∧ InDomain q (velocity u t)) :
    SmoothRealization T (lift u) (lift (velocity u)) := by
  refine ⟨Function.uncurry u,Function.uncurry (velocity u),hu.smooth,
    Strip.smooth_velocity hu.smooth,?_⟩
  intro t ht
  refine ⟨(hu.boundary t ht).1,(hu.boundary t ht).2,?_⟩
  intro x hx
  exact ⟨(hu.time t ht x hx).1.mono Ico_subset_Ici_self,
    sine_expansion (hu.spatial_C2 ht).continuousOn (fun q hq => (hd t ht q hq).1) hx,
    sine_expansion (continuousOn_spaceSlice hu.continuousOn_velocity ht)
      (fun q hq => (hd t ht q hq).2) hx⟩

theorem energy_eq {b : ℝ} (h₀ : InDomain (1/2 + b) f) (h₁ : InDomain b g) :
    Summable (higherTerm b (data f) (data g)) ∧
      normSq (1/2 + b) f + normSq b g = HigherEnergy b (data f) (data g) := by
  have hterm (n : ℕ) :
      freq n ^ (4*b) * ((freq n * coeff f n)^2 + coeff g n ^ 2) =
        higherTerm b (data f) (data g) (n+1) := by
    simp only [higherTerm,data_succ,Nat.cast_add,Nat.cast_one,freq]
  have hm : Summable (higherTerm b (data f) (data g)) :=
    (summable_nat_add_iff 1).mp ((summable_weightedEnergy h₀ h₁).congr hterm)
  have hz : higherTerm b (data f) (data g) 0 = 0 := by simp [higherTerm]
  refine ⟨hm,?_⟩
  rw [weightedEnergy_eq h₀ h₁,HigherEnergy,hm.tsum_eq_zero_add,hz,zero_add]
  exact tsum_congr hterm

theorem blowup (hT : 0 < T)
    (hd : ∀ t ∈ Ico 0 T, ∀ q : ℝ, 0 ≤ q → InDomain q (u t) ∧ InDomain q (velocity u t))
    (hb : ∀ b : ℝ, 0 < b → Tendsto
      (fun t => normSq (1/2+b) (u t) + normSq b (velocity u t)) (𝓝[<] T) atTop) :
    Blowup T (lift u) (lift (velocity u)) := by
  refine ⟨hT,?_⟩
  intro b hb'
  have he (s : ℝ) (hs : s ∈ Ico 0 T) := energy_eq
    (hd s hs (1/2+b) (by positivity)).1 (hd s hs b hb'.le).2
  refine ⟨fun s hs => (he s hs).1,(hb b hb').congr' ?_⟩
  filter_upwards [Ico_mem_nhdsLT hT] with s hs
  exact (he s hs).2

theorem of_breakdown (h : Breakdown φ) :
    ∃ (T : ℝ) (f g : ℝ → ℝ) (u : ℝ → ℝ → ℝ),
      0 < T ∧ AllWeights φ (data f) (data g) ∧ SmoothSolution u T f g ∧
      Solves (fun _ => 0) (Ico 0 T) (data f) (data g) (lift u) (lift (velocity u)) ∧
      SmoothRealization T (lift u) (lift (velocity u)) ∧ Blowup T (lift u) (lift (velocity u)) ∧
      NoStrongTrace u T ∧ ¬ GlobalString f g := by
  obtain ⟨T,f,g,u,hT,hw,hu,hd,_,hn,hb⟩ := h
  have h₀ := hd 0 ⟨le_rfl,hT⟩
  exact ⟨T,f,g,u,hT,allWeights_iff.mpr hw,hu,spectral hT hu h₀,realization hu hd,
    blowup hT hd hb,hn,no_global_of_noStrongTrace hT hu h₀ hn⟩

theorem counterexample (h : Breakdown φ) : Counterexample (fun _ => 0) φ := by
  obtain ⟨T,f,g,u,_,hw,_,hs,hr,hb,_⟩ := of_breakdown h
  exact ⟨data f,data g,T,lift u,lift (velocity u),hw,hs,hr,hb⟩

end Kirchhoff.Threshold.Zero

