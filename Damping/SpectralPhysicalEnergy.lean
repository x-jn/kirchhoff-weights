module

public import Damping.SpectralOutcome
public import Damping.EnergyLaw

@[expose] public section

/-!
# Physical energy of the common operator trajectory

The energy, its derivative and the damping budget are expressed in
the original real Hilbert space. The velocity pairing agrees at each
time with the square of the half-damping norm.
-/

noncomputable section
namespace Damping.Spectral

open MeasureTheory Set Filter
open scoped InnerProductSpace

variable {H Y : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [MeasurableSpace Y] {ν : Measure Y} {A : H →ₗ.[ℝ] H}
    {U : H ≃ₗᵢ[ℝ] Lp ℝ 2 ν} {ω : Y → ℝ} {γ : ℝ → ℝ} {T ε : ℝ}
    {P Q D L : ℝ → H}

def physicalEnergy (L Q : ℝ → H) (t : ℝ) :=
  ‖Q t‖^2 + (‖L t‖^2 + (‖L t‖^2)^2/2)

structure PhysicalBalance (L Q D : ℝ → H) (T ε : ℝ) : Prop where
  integrable : IntegrableOn (fun t => ⟪D t,Q t⟫_ℝ) (Ico 0 T)
  total : 4 * (∫ t in Ico 0 T, ⟪D t,Q t⟫_ℝ) ≤ ε
  rate : ∀ t ∈ Ico 0 T, 0 ≤ ⟪D t,Q t⟫_ℝ
  derivative : ∀ t ∈ Ico 0 T,
    HasDerivWithinAt (physicalEnergy L Q) (-4 * ⟪D t,Q t⟫_ℝ) (Ico 0 T) t
  balance : ∀ t ∈ Ico 0 T,
    physicalEnergy L Q t + 4 * (∫ r in (0:ℝ)..t, ⟪D r,Q r⟫_ℝ) = physicalEnergy L Q 0

theorem SmoothEvolution.physical_balance (h : SmoothEvolution A U ω (γ ∘ ω) T P Q)
    (hγ : RegularDamping γ)
    (hL : ∀ t ∈ Ico 0 T, Multiplies U ω (P t) (L t))
    (hD : ∀ t ∈ Ico 0 T, Multiplies U (γ ∘ ω) (Q t) (D t))
    (hi : IntegrableOn (fun t => ⟪D t,Q t⟫_ℝ) (Ico 0 T))
    (hb : 4 * (∫ t in Ico 0 T, ⟪D t,Q t⟫_ℝ) ≤ ε) :
    PhysicalBalance L Q D T ε := by
  obtain ⟨X,W,_,_,hm,hb',_,_⟩ := h.solution.energy_law h.representation hγ
    Powers.string_law ordConnected_Ico (fun _ ht => ht.1)
  have he (t : ℝ) (ht : t ∈ Ico 0 T) : physicalEnergy L Q t =
      ‖Q t‖^2 + Energy.potential (fun s => 1+s) (‖X t‖^2) := by
    rw [physicalEnergy,(hL t ht).unique (hm t ht).1,Energy.potential_affine,one_mul]
  have hd (t : ℝ) (ht : t ∈ Ico 0 T) : ‖W t‖^2 = ⟪D t,Q t⟫_ℝ :=
    (Energy.norm_sq_sqrt_loss (g := γ ∘ ω) (p := U (Q t)) U.norm_map
      (fun y => hγ.2.1 _ (h.representation.2.1 y)) (hm t ht).2).trans
      ((hD t ht).rate EventuallyEq.rfl).2
  refine ⟨hi,hb,fun t ht => (sq_nonneg _).trans_eq (hd t ht),?_,?_⟩
  · intro t ht
    rw [← hd t ht]
    exact (hb' t ht).1.congr_of_mem he ht
  intro t ht
  have h₀ : 0 ∈ Ico (0:ℝ) T := ⟨le_rfl,ht.1.trans_lt ht.2⟩
  have hh : EqOn (fun r => ‖W r‖ ^ 2) (fun r => ⟪D r,Q r⟫_ℝ) (uIcc 0 t) := by
    rw [uIcc_of_le ht.1]
    exact fun _ hr => hd _ (Icc_subset_Ico_right ht.2 hr)
  rw [he t ht,he 0 h₀,← intervalIntegral.integral_congr hh]
  exact (hb' t ht).2

theorem PhysicalBalance.bounds (h : PhysicalBalance L Q D T ε)
    {t : ℝ} (ht : t ∈ Ico 0 T) :
    physicalEnergy L Q 0 - ε ≤ physicalEnergy L Q t ∧
      physicalEnergy L Q t ≤ physicalEnergy L Q 0 := by
  have he := h.balance t ht
  rw [intervalIntegral.integral_of_le ht.1] at he
  have hs : Ioc (0:ℝ) t ⊆ Ico 0 T :=
    fun _ hr => ⟨hr.1.le,hr.2.trans_lt ht.2⟩
  have hh : ∀ᵐ r ∂volume.restrict (Ico 0 T), 0 ≤ ⟪D r,Q r⟫_ℝ :=
    ae_restrict_of_forall_mem measurableSet_Ico h.rate
  have h₀ : 0 ≤ ∫ r in Ioc (0:ℝ) t, ⟪D r,Q r⟫_ℝ :=
    integral_nonneg_of_ae (ae_restrict_of_forall_mem measurableSet_Ioc fun r hr => h.rate r (hs hr))
  have h₁ := setIntegral_mono_set h.integrable hh (Eventually.of_forall (fun _ h' => hs h'))
  constructor <;> linarith only [he,h₀,h₁,h.total]

theorem PhysicalBalance.conserved (h : PhysicalBalance L Q D T ε)
    (hD : ∀ t ∈ Ico 0 T, D t = 0) {t : ℝ} (ht : t ∈ Ico 0 T) :
    physicalEnergy L Q t = physicalEnergy L Q 0 := by
  have hh : EqOn (fun r => ⟪D r,Q r⟫_ℝ) (fun _ => (0:ℝ)) (uIcc 0 t) := by
    rw [uIcc_of_le ht.1]
    intro r hr
    change ⟪D r,Q r⟫_ℝ = 0
    rw [hD _ (Icc_subset_Ico_right ht.2 hr),inner_zero_left]
  have he := h.balance t ht
  rw [intervalIntegral.integral_congr hh] at he
  simpa using he

end Damping.Spectral
