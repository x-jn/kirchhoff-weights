module

public import Damping.FrictionPrefixes
public import Damping.FrictionOperator
public import Damping.FrictionBalance
public import Damping.EnergyImproper

@[expose] public section

/-!
# Physical lifetime for the positive mass equation

The same sequence of finite prefixes gives the terminal obstruction
and a quantitative loss bound. The positive endpoint energy is a scalar
limit only. It is compatible with the failure of a strong energy trace.
-/

noncomputable section
open Set Filter MeasureTheory Kirchhoff
open scoped Topology

namespace Damping.Friction

open Damping.String Damping.Terminal

variable {ε T β E : ℝ} {x y : StringSpace} {w : ℝ → ℝ → ℝ}

theorem Obstruction.loss_bound (h : Obstruction ε T x y w)
    (hlow : ∀ t ∈ Ico 0 T, 3 * massEnergy ε w 0 / 4 ≤ massEnergy ε w t) :
    IntegrableOn (kinetic w) (Ico 0 T) ∧
    2 * (∫ r in Ico 0 T, kinetic w r) ≤ massEnergy ε w 0 / 4 := by
  have hp (r : ℝ) : 0 ≤ kinetic w r := integral_nonneg fun _ => sq_nonneg _
  have hb (t : ℝ) (ht : t ∈ Ico 0 T) (_ : 0 ≤ t) :
      IntervalIntegrable (kinetic w) volume 0 t ∧
      (∫ r in (0:ℝ)..t, kinetic w r) ≤ massEnergy ε w 0 / 8 := by
    obtain ⟨hi,he⟩ := h.energy_balance ht
    exact ⟨hi,by linarith only [he,hlow t ht]⟩
  have hf := Energy.integral_forward_le ordConnected_Ico
    (show (0:ℝ) ∈ Ico 0 T from ⟨le_rfl,h.positive⟩) hp hb
  rw [inter_eq_self_of_subset_left Ico_subset_Ici_self] at hf
  exact ⟨hf.1,by linarith only [hf.2]⟩

theorem Obstruction.terminal_energy (h : Obstruction ε T x y w)
    (hlow : ∀ t ∈ Ico 0 T, 3 * massEnergy ε w 0 / 4 ≤ massEnergy ε w t) :
    ∃ L ≥ 3 * massEnergy ε w 0 / 4,
      Tendsto (massEnergy ε w) (𝓝[<] T) (𝓝 L) ∧
      L + 2 * (∫ r in Ico 0 T, kinetic w r) = massEnergy ε w 0 := by
  obtain ⟨hi,hle⟩ := h.loss_bound hlow
  have hI : IntegrableOn (kinetic w) (Icc 0 T) :=
    (integrableOn_Icc_iff_integrableOn_Ico (by finiteness)).2 hi
  have hsub : 𝓝[<] T ≤ 𝓝[Icc 0 T] T :=
    le_inf nhdsWithin_le_nhds (le_principal_iff.mpr
      (mem_of_superset (Ico_mem_nhdsLT h.positive) Ico_subset_Icc_self))
  have hl : Tendsto (fun t => ∫ r in Icc 0 t, kinetic w r) (𝓝[<] T)
      (𝓝 (∫ r in Ico 0 T, kinetic w r)) := by
    rw [← integral_Icc_eq_integral_Ico]
    exact ((intervalIntegral.continuousOn_primitive_Icc hI) T
      (right_mem_Icc.mpr h.positive.le)).tendsto.mono_left hsub
  refine ⟨massEnergy ε w 0 - 2 * (∫ r in Ico 0 T, kinetic w r),
    by linarith only [hle], (tendsto_const_nhds.sub (hl.const_mul 2)).congr' ?_,
    sub_add_cancel _ _⟩
  filter_upwards [Ico_mem_nhdsLT h.positive] with t ht
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ht.1]
  exact sub_eq_of_eq_add (h.energy_balance ht).2.symm

/-- The data still depend on the prescribed mass. The lifetime,
higher-norm divergence, energy defect, and integral loss all belong
to this single solution. -/
theorem retained_of_prefixes (he : 0 < ε)
    (P : Approximation β E (fun _ => delta ε)) (hm : P.Moments (LogWeights.weight 0)) :
    ∃ (x y : StringSpace) (T : ℝ) (w : ℝ → ℝ → ℝ),
      Obstruction ε T x y w ∧ NoStrongTrace w T ∧
      (¬ ∃ W, IsStrong ε (Ici 0) x y W) ∧
      massEnergy ε w 0 = E / β^2 ∧
      (∀ t ∈ Ico 0 T, massEnergy ε w t ∈ Icc (3 * (E / β^2) / 4) (E / β^2)) ∧
      IntegrableOn (kinetic w) (Ico 0 T) ∧
      2 * (∫ r in Ico 0 T, kinetic w r) ≤ (E / β^2) / 4 ∧
      ∃ L > 0, Tendsto (massEnergy ε w) (𝓝[<] T) (𝓝 L) ∧
        L + 2 * (∫ r in Ico 0 T, kinetic w r) = E / β^2 := by
  obtain ⟨S⟩ := P.extract
  obtain ⟨c,hc,hp⟩ := S.escape
  obtain ⟨x,y,_,_,hxy,hn,hg⟩ := of_weighted_modes he S.time_pos
    S.normalized.rapidX S.normalized.rapidV S.normalized.dx
    (S.modes.normalized_dv P.hβ.1) (S.allWeights hm) hc hp
  let τ := Real.sqrt ε * S.time
  let w := wave (posAt (speed ε) (unweight S.displacement))
  have hvel : RapidOn S.time (positiveModes (Damping.String.slots S.speed)) :=
    S.normalized.rapidV
  have heq (t : ℝ) (ht : t ∈ Ico 0 τ) :
      massEnergy ε w t = doubledEnergy S.field (speed ε * t) :=
    energy_change_time he S.solves S.normalized.rapidX.div_freq hvel ht
  have h₀ : massEnergy ε w 0 = E / β^2 := by
    rw [heq 0 ⟨le_rfl,hxy.positive⟩,mul_zero,S.energy_initial]
  have hret (t : ℝ) (ht : t ∈ Ico 0 τ) :
      massEnergy ε w t ∈ Icc (3 * (E / β^2) / 4) (E / β^2) := by
    rw [heq t ht]
    apply S.retained
    unfold τ at ht
    rw [← scale_interval] at ht
    exact maps_interval (speed_pos he) S.time ht
  have hlow (t : ℝ) (ht : t ∈ Ico 0 τ) :
      3 * massEnergy ε w 0 / 4 ≤ massEnergy ε w t := by
    rw [h₀]
    exact (hret t ht).1
  obtain ⟨hi,hlo⟩ := hxy.loss_bound hlow
  obtain ⟨L,hL,htend,hl⟩ := hxy.terminal_energy hlow
  change 2 * (∫ r in Ico 0 τ, kinetic w r) ≤ massEnergy ε w 0 / 4 at hlo
  change 3 * massEnergy ε w 0 / 4 ≤ L at hL
  rw [h₀] at hL hlo
  have hpos : 0 < E / β^2 := div_pos P.energy_pos (pow_pos P.hβ.1 _)
  exact ⟨x,y,τ,w,hxy,hn,hg,h₀,hret,hi,hlo,L,
    lt_of_lt_of_le (by positivity) hL,htend,hl.trans h₀⟩

/-- Exponential domains written directly using the eigenvalues of the
positive self-adjoint Dirichlet operator. -/
theorem exponential_eigenvalues {s r : ℝ} (hs : 1 < s) (x : StringSpace) :
    ExpDomain s r x ↔ ∃ y : StringSpace, ∀ n, sineBasis.repr y n =
      Real.exp (r * (Kirchhoff.freq n ^ 2 : ℝ) ^ (1/(2*s))) * sineBasis.repr x n := by
  have he (n : ℕ) : (Kirchhoff.freq n ^ 2 : ℝ) ^ (1/(2*s)) = Kirchhoff.freq n ^ (1/s) := by
    have hp := zero_lt_one.trans hs
    rw [← Real.rpow_two, ← Real.rpow_mul (Kirchhoff.freq_pos n).le,
      show (2:ℝ) * (1/(2*s)) = 1/s by field_simp]
  simp only [ExpDomain,he]

/-- Every admissible family of finite approximations with the sparse
initial envelope yields one strong obstruction for each positive ε. -/
theorem for_each_epsilon_with_loss
    (h : ∀ δ : ℝ, 0 < δ → ∃ β E : ℝ, ∃ P : Approximation β E (fun _ => δ),
      P.SparseBound (LogWeights.weight 0)) :
    ∀ ε : ℝ, 0 < ε → ∃ (x y : StringSpace) (T : ℝ) (w : ℝ → ℝ → ℝ),
      Obstruction ε T x y w ∧ NoStrongTrace w T ∧
      (¬ ∃ W, IsStrong ε (Ici 0) x y W) ∧
      IntegrableOn (kinetic w) (Ico 0 T) ∧
      2 * (∫ r in Ico 0 T, kinetic w r) ≤ massEnergy ε w 0 / 4 ∧
      ∃ L > 0, Tendsto (massEnergy ε w) (𝓝[<] T) (𝓝 L) ∧
        L + 2 * (∫ r in Ico 0 T, kinetic w r) = massEnergy ε w 0 := by
  intro ε he
  obtain ⟨β,E,P,hP⟩ := h (delta ε) (delta_pos he)
  obtain ⟨hγ,hφ,hfin⟩ := constant_criteria (delta_pos he)
  obtain ⟨x,y,T,w,hxy,hn,hg,h₀,_,hi,hl,L,hL,htend,hb⟩ :=
    retained_of_prefixes he P (hP.moments hγ hφ hfin)
  rw [← h₀] at hl hb
  exact ⟨x,y,T,w,hxy,hn,hg,hi,hl,L,hL,htend,hb⟩

end Damping.Friction
