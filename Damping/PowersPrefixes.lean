module

public import Damping.PowersDirichlet
public import Damping.PowersTerminal

@[expose] public section

/-!
# The smooth threshold imposes a restriction on finite prefixes

Even with no decay assumption on the prepared initial coefficients,
the packet and passive-mode bounds of a finite approximation force the
smooth branch of the integral test to be finite. This gives a separate
reduction of the smooth-data threshold. Weighted Gevrey conclusions
still need a quantitative bound on the prepared coefficients.
-/

noncomputable section

open Set Real MeasureTheory Kirchhoff Filter

namespace Damping.String

variable {γ : ℝ → ℝ} {a b : ℕ → ℝ} {u v : ℝ → ℕ → ℝ} {T : ℝ}

/-- The summability clauses in the blow-up condition already give
every polynomial moment at time zero. -/
theorem Solves.zero_weight_of_blowup (hs : Solves γ (Ico 0 T) a b u v)
    (hb : Blowup T u v) : AllWeights (fun _ => 0) a b := by
  intro Θ _ q hq
  have ht := (hb.2 (q/4) (by positivity)).1 0 (left_mem_Ico.mpr hb.1)
  apply ht.of_norm_bounded_eventually_nat
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  rw [Real.norm_of_nonneg (by positivity), higherTerm, (hs.mode n).initialU,
    (hs.mode n).initialV, show 4 * (q/4) = q by ring, mul_zero, exp_zero, one_mul, mul_pow]
  exact mul_le_mul_of_nonneg_left
    (add_le_add_left (le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ hn')) _)
    (Real.rpow_nonneg (Nat.cast_nonneg _) _)

theorem Solves.square_finite_of_blowup (hs : Solves γ (Ico 0 T) a b u v)
    (hb : Blowup T u v) (hγ : RegularDamping γ) :
    IntegrableOn (fun x => γ x^2 / x^2) (Ioi 1) :=
  (Powers.zeroWeight_iff (hγ.1.mono (Ici_subset_Ici.mpr zero_le_one))
    (fun x hx => hγ.2.1 x (zero_le_one.trans hx))).mp
      (hs.converges_of_positive hb hγ ⟨monotoneOn_const,fun _ _ => le_rfl⟩
        (hs.zero_weight_of_blowup hb) dichotomy_positive)

theorem Solves.not_smooth_global_of_blowup (hs : Solves γ (Ico 0 T) a b u v)
    (hb : Blowup T u v) (hγ : ∀ n : ℕ, 0 ≤ γ n) :
    ¬ Powers.EverySmoothGlobal γ := by
  have h := Sparse.smooth_of_data (fun _ _ => le_rfl) (hs.zero_weight_of_blowup hb)
  exact Powers.not_every_smooth_global hγ (fun q hq => (h q hq.le).1)
    (fun q hq => (h q hq.le).2) hs hb

end Damping.String

namespace Damping.Terminal.Approximation

open Damping.String

variable {β E δ σ p : ℝ} {γ : ℝ → ℝ} {P : Approximation β E γ}

/-- Neither a weighted estimate nor an assumption on a limiting
trajectory is needed to rule out a strong trace. -/
theorem Trajectory.escape_consequences (S : P.Trajectory) :
    NoStrongTrace S.field S.time ∧
      Blowup S.time (unweight S.displacement) (slots S.speed) := by
  have ha : RapidOn S.time (positiveModes (unweight S.displacement)) :=
    S.normalized.rapidX.div_freq
  have hb : RapidOn S.time (positiveModes (slots S.speed)) := S.normalized.rapidV
  exact S.solves.terminal_of_escape ha hb (div_pos (half_pos P.energy_pos) P.hβ.1)
    (S.physical_escape.congr (Eventually.of_forall (freq_mul_unweight S.displacement))
      (Eventually.of_forall fun _ _ => rfl))

theorem Trajectory.smooth_singularity (S : P.Trajectory) (hγ : RegularDamping γ) :
    PhysicalSingularity γ (fun _ => 0) S.time ((E/2)/β) S.field := by
  obtain ⟨G,hG,hg⟩ := damping_bound_of_regular hγ
  have hw := S.solves.zero_weight_of_blowup S.escape_consequences.2
  exact (singularity_of_weighted_modes S.time_pos S.normalized.rapidX S.normalized.rapidV
    S.normalized.dx (S.modes.normalized_dv P.hβ.1) hG hg
    (fun n => hγ.2.1 _ (freq_pos n).le) hw (div_pos (half_pos P.energy_pos) P.hβ.1)
    S.physical_escape).2.2.2.2

theorem not_smooth_global (P : Approximation β E γ) (hγ : ∀ n : ℕ, 0 ≤ γ n) :
    ¬ Powers.EverySmoothGlobal γ := by
  obtain ⟨S⟩ := P.extract
  exact S.solves.not_smooth_global_of_blowup S.escape_consequences.2 hγ

theorem square_finite (P : Approximation β E γ) (hγ : RegularDamping γ) :
    IntegrableOn (fun x => γ x^2 / x^2) (Ioi 1) := by
  obtain ⟨S⟩ := P.extract
  exact S.solves.square_finite_of_blowup S.escape_consequences.2 hγ

theorem strict_power (P : Approximation β E (Powers.power δ σ))
    (hδ : 0 < δ) (hle : σ ≤ 1/2) : σ < 1/4 :=
  lt_of_not_ge fun h => P.not_smooth_global
    (fun n => Powers.power_nonneg hδ.le σ (Nat.cast_nonneg n)) (Powers.smooth_global hδ h hle)

theorem strict_log_damping (P : Approximation β E (LogWeights.damping p)) : 1/2 < p :=
  lt_of_not_ge fun h => P.not_smooth_global (fun n => (LogWeights.damping_pos p n).le)
    (Powers.log_smooth_global h)

end Damping.Terminal.Approximation

namespace Damping.Powers

open Damping.Terminal

variable {δ σ p : ℝ}

/-- This needs only the unweighted finite family below the threshold.
The exponent one half is covered by the minorant theorem. -/
theorem smooth_dirichlet_iff_of_prefixes (hδ : 0 < δ) (hσ : 0 ≤ σ) (hle : σ ≤ 1/2)
    (hp : σ < 1/4 → ∃ β E, Nonempty (Approximation β E (power δ σ))) :
    EverySmoothDirichlet (power δ σ) ↔ 1/4 ≤ σ := by
  refine ⟨fun h => ?_,fun hs => smooth_dirichlet hδ hs hle⟩
  by_contra! hlt
  obtain ⟨β,E,⟨P⟩⟩ := hp hlt
  exact P.not_smooth_global (fun n => power_nonneg hδ.le σ (Nat.cast_nonneg n))
    ((power_wave_iff_global hδ hσ hle).mp (smooth_dirichlet_iff_wave.mp h))

theorem log_dirichlet_iff_of_prefixes
    (hp : 1/2 < p → ∃ β E, Nonempty (Approximation β E (LogWeights.damping p))) :
    EverySmoothDirichlet (LogWeights.damping p) ↔ p ≤ 1/2 := by
  rw [smooth_dirichlet_iff_wave,regular_wave_iff_global (LogWeights.regular_damping p)]
  refine ⟨fun h => ?_,log_smooth_global⟩
  by_contra! hlt
  obtain ⟨β,E,⟨P⟩⟩ := hp hlt
  exact P.not_smooth_global (fun n => (LogWeights.damping_pos p n).le) h

end Damping.Powers
