module

public import Damping.TerminalFamilyTrace
public import Damping.FrictionDirichlet

@[expose] public section

/-!
# From a strong Dirichlet wave to the spectral solution

The displacement and velocity are read in the normalized real sine
basis. Continuity in the graph norm follows from the strong power paths.
All coefficients come from integrals of the given field, including
the two initial traces.
-/

noncomputable section
namespace Damping.String.StrongWave

open Kirchhoff Set MeasureTheory Filter
open Damping.Terminal
open Friction (sineCoord)
open scoped Topology

abbrev coordinates (P : OperatorPath) : ℝ → ℕ → ℝ :=
  Friction.coeff sineCoord (fun t => P t 0)

theorem coordinates_of_power {P : ℝ → Dirichlet.H} {f : ℝ → ℝ}
    (hp : Dirichlet.PowerFamily f P) :
    sineCoefficient f = ⇑(sineCoord (P 0)) := by
  funext n
  cases n with
  | zero => exact sineCoefficient_zero _
  | succ n =>
    have hf := (hp.inDomain (s := 0) le_rfl).1
    rw [sineCoefficient_succ,← hp.toLp_eq hf,Friction.sineCoord_integral]

variable {g : ℝ → ℝ} {u : ℝ → ℝ → ℝ} {U V W D : OperatorPath} {T t : ℝ}
    (h : StrongWave g u T U V W D)

include h

theorem fourier (ht : t ∈ Ico 0 T) :
    sineCoefficient (u t) = coordinates U t ∧
    sineCoefficient (velocity u t) = coordinates V t :=
  ⟨coordinates_of_power (h.powers _ ht).1,coordinates_of_power (h.powers _ ht).2.1⟩

theorem diagonal (ht : t ∈ Ico 0 T) :
    Friction.Diagonal sineCoord (U t 0) (V t 0) (U t (1/2)) (V t (1/2)) (U t 1) :=
  Friction.diagonal_iff.mpr ⟨(h.powers _ ht).1.2 _ (by norm_num),
    (h.powers _ ht).2.1.2 _ (by norm_num),(h.powers _ ht).1.2 _ zero_le_one⟩

theorem multiplier_slot (ht : t ∈ Ico 0 T) (n : ℕ) :
    sineCoord (D t 0) n = g n * sineCoord (V t 0) n := by
  cases n with
  | zero => simp
  | succ n =>
    rw [Friction.sineCoord_succ,Friction.sineCoord_succ,freq_cast]
    exact h.multiplier _ ht _ le_rfl n

theorem continuous_graph (ht : t ∈ Ico 0 T) :
    Tendsto (fun s => ∫ n, Friction.graph n (coordinates U s n - coordinates U t n)
      (coordinates V s n - coordinates V t n) ∂Measure.count) (𝓝[Ico 0 T] t) (𝓝 0) := by
  let Z (s : ℝ) := Friction.total (U s 0 - U t 0) (V s 0 - V t 0)
    (U s (1/2) - U t (1/2)) (V s (1/2) - V t (1/2)) (U s 1 - U t 1)
  have hc (P : ℝ → Dirichlet.H) (hP : ContinuousOn P (Ico 0 T)) :
      ContinuousWithinAt (fun s => ‖P s - P t‖^2) (Ico 0 T) t :=
    ((hP t ht).sub continuousWithinAt_const).norm.pow 2
  have h₀ := h.smooth 0 le_rfl
  have h₁ := h.smooth (1/2) (by norm_num)
  have h₂ := h.smooth 1 zero_le_one
  have hz : ContinuousWithinAt Z (Ico 0 T) t :=
    ((hc _ h₀.1.continuousOn).add (continuousWithinAt_const.mul
      ((hc _ h₁.1.continuousOn).add (hc _ h₀.2.1.continuousOn)))).add
      ((hc _ h₂.1.continuousOn).add (hc _ h₁.2.1.continuousOn))
  have hz' := hz.tendsto
  rw [show Z t = 0 by simp [Z,Friction.total]] at hz'
  apply squeeze_zero' _ _ hz'
  · exact Eventually.of_forall fun _ => integral_nonneg fun n => Friction.graph_nonneg n _ _
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hd := ((h.diagonal hs).sub (h.diagonal ht)).integral_bound
  rw [map_sub,map_sub] at hd
  exact hd

theorem solves (hT : 0 < T) :
    Solves g (Ico 0 T) (sineCoefficient (u 0)) (sineCoefficient (velocity u 0))
      (coordinates U) (coordinates V) := by
  have ht₀ := left_mem_Ico.mpr hT
  obtain ⟨hx,hy⟩ := h.fourier ht₀
  refine ⟨sineCoefficient_zero _,sineCoefficient_zero _,ht₀,fun _ ht => (h.diagonal ht).domain,
    fun _ ht => h.continuous_graph ht,Measure.ae_count_iff.mpr fun n => ?_⟩
  refine ⟨congrFun hx.symm n,congrFun hy.symm n,fun t ht =>
    Friction.coeff_deriv sineCoord n ((h.time t ht 0 le_rfl).1.mono Ico_subset_Ici_self),?_⟩
  intro t ht
  have hv : W t 0 + (2 : ℝ) • D t 0 + (1 + ‖U t (1/2)‖^2) • U t 1 = 0 := by
    simpa only [zero_add] using h.equation t ht 0 le_rfl
  have he := congrArg sineCoord hv
  rw [map_add,map_add,map_smul,map_smul,map_zero] at he
  have hq : sineCoord (W t 0) n + 2 * sineCoord (D t 0) n +
      (1 + ‖U t (1/2)‖^2) * sineCoord (U t 1) n = 0 :=
    congrArg (fun z : Friction.SeqSpace => z n) he
  have hm := h.diagonal ht
  rw [h.multiplier_slot ht,hm.fullU] at hq
  convert Friction.coeff_deriv sineCoord n
    ((h.time t ht 0 le_rfl).2.mono Ico_subset_Ici_self) using 1
  change (-(Friction.freq n * (1 + Local.strain Measure.count Friction.freq
    (sineCoord (U t 0))))) * (Friction.freq n * sineCoord (U t 0) n) -
    2 * g n * sineCoord (V t 0) n = sineCoord (W t 0) n
  rw [hm.strain_eq]
  unfold Friction.freq
  linarith only [hq]

end Damping.String.StrongWave
