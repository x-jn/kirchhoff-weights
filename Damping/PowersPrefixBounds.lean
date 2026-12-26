module

public import Damping.PowersPrefixes

@[expose] public section

/-!
# Compactness for initial moments of the finite strings

Any unbounded selection of truncation lengths can be trimmed to the
required number of generations. A common bound attained arbitrarily
late for each finite projection of a single initial moment yields a singular trajectory with that moment.
No summability assumption on the envelope of the initial data is used.
-/

noncomputable section

open Kirchhoff Kirchhoff.Duration Set Filter Real
open scoped Topology

namespace Damping.Terminal.Approximation

open Damping.String

variable {β E : ℝ} {γ w : ℝ → ℝ} {P : Approximation β E γ}

/-- Select the longer prefix indexed by k(N), retaining its first N
generations. The data at zero are exactly those at k(N). -/
theorem trim (P : Approximation β E γ) (k : ℕ → ℕ) (hk : ∀ N, N ≤ k N) :
    ∃ Q : Approximation β E γ, Q.X = P.X ∘ k ∧ Q.V = P.V ∘ k := by
  let d := fun N j : ℕ => if j < N then P.d (k N) j else 0
  have he (N j : ℕ) (hj : j ≤ N) : start (d N) j = start (P.d (k N)) j := by
    refine Finset.sum_congr rfl (fun i hi => ?_)
    exact ite_eq_left ((Finset.mem_range.mp hi).trans_le hj)
  have hsub (N : ℕ) : Icc 0 (start (d N) N) ⊆ Icc (0 : ℝ) (P.finish (k N)) :=
    Icc_subset_Icc le_rfl ((he N N le_rfl).le.trans (P.mono_start (k N) (hk N)))
  have ht : Tendsto k atTop atTop :=
    tendsto_atTop_mono hk tendsto_id
  refine ⟨{ P with
    X := P.X ∘ k
    V := P.V ∘ k
    d := d
    duration := fun N j hj => ?_
    stopped := fun N j hj => ite_eq_right (not_lt.mpr hj)
    support := fun N => ?_
    dx := fun N t h n => (P.dx (k N) t (hsub N h) n).mono (hsub N)
    dv := fun N t h n => (P.dv (k N) t (hsub N h) n).mono (hsub N)
    upper := fun N t h => P.upper (k N) t (hsub N h)
    lower := fun N hN t h => P.lower (k N) (hN.trans_le (hk N)) t (hsub N h)
    initial := fun N hN => P.initial (k N) (hN.trans_le (hk N))
    passive := fun N j hj t h n hn => ?_
    prepared := fun n => ht.eventually (P.prepared n) }, rfl,rfl⟩
  · simpa only [d, ite_eq_left hj] using P.duration (k N) j (hj.trans_le (hk N))
  · obtain ⟨F,hF⟩ := P.support (k N)
    exact ⟨F,fun t h => hF t (hsub N h)⟩
  · rw [he N j hj.le,he N (j+1) hj] at h
    exact P.passive (k N) j (hj.trans_le (hk N)) t h n hn

/-- In the rescaled finite equation X already contains the frequency.
This moment is always a finite sum by the support property. -/
def initialMoment (P : Approximation β E γ) (w : ℝ → ℝ) (N : ℕ) : ℝ :=
  ∑' n, w (freq n) * (P.X N 0 n ^ 2 + P.V N 0 n ^ 2)

theorem initialMoment_summable (P : Approximation β E γ) (w : ℝ → ℝ) (N : ℕ) :
    Summable (fun n => w (freq n) * (P.X N 0 n ^ 2 + P.V N 0 n ^ 2)) := by
  obtain ⟨F,hF⟩ := P.support N
  apply summable_of_ne_finset_zero (s := F)
  intro n hn
  obtain ⟨hx,hv⟩ := hF 0 ⟨le_rfl,P.finish_nonneg N⟩ n hn
  simp [hx,hv]

def projectedMoment (P : Approximation β E γ) (w : ℝ → ℝ) (N m : ℕ) : ℝ :=
  ∑ n ∈ Finset.range m, w (freq n) * (P.X N 0 n ^ 2 + P.V N 0 n ^ 2)

/-- Different projections may attain the bound on different sequences
of finite strings. No uniformity in the discarded high modes is needed. -/
def ProjectionBound (P : Approximation β E γ) (w : ℝ → ℝ) : Prop :=
  ∃ C : ℝ, ∀ m : ℕ, ∃ᶠ N in atTop, P.projectedMoment w N m ≤ C

theorem projectedMoment_le (P : Approximation β E γ) (hw : ∀ x ≥ 1, 0 ≤ w x) (N m : ℕ) :
    P.projectedMoment w N m ≤ P.initialMoment w N :=
  (P.initialMoment_summable w N).sum_le_tsum _ fun n _ =>
    mul_nonneg (hw _ (le_add_of_nonneg_left (Nat.cast_nonneg n))) (by positivity)

theorem projectionBound_of_not_tendsto (P : Approximation β E γ)
    (hw : ∀ x ≥ 1, 0 ≤ w x) (h : ¬ Tendsto (P.initialMoment w) atTop atTop) :
    P.ProjectionBound w := by
  rw [tendsto_atTop] at h
  push Not at h
  obtain ⟨C,hC⟩ := h
  exact ⟨C,fun m => hC.mono fun N hN => (P.projectedMoment_le hw N m).trans hN.le⟩

theorem projectionBound_of_envelope (P : Approximation β E γ)
    (hw : ∀ x ≥ 1, 0 ≤ w x) (h : Summable (fun n => w (freq n) * P.B n ^ 2)) :
    P.ProjectionBound w := by
  have hn (n : ℕ) : 0 ≤ w (freq n) := hw _ (le_add_of_nonneg_left (Nat.cast_nonneg n))
  refine ⟨∑' n, w (freq n) * P.B n ^ 2,fun m => ?_⟩
  have hp := (eventually_all_finite (Finset.range m).finite_toSet).mpr
    (fun n _ => P.prepared n)
  apply Eventually.frequently
  filter_upwards [hp] with N hN
  exact (Finset.sum_le_sum fun n hmem => mul_le_mul_of_nonneg_left (hN n hmem)
    (hn n)).trans (h.sum_le_tsum _ (fun n _ => mul_nonneg (hn n) (sq_nonneg _)))

theorem Trajectory.initial_moment (S : P.Trajectory) (hw : ∀ x ≥ 1, 0 ≤ w x)
    {C : ℝ} (h : ∀ m : ℕ, ∀ᶠ N in atTop, P.projectedMoment w (S.φ N) m ≤ C) :
    Summable (fun n => w (freq n) * (S.x 0 n ^ 2 + S.v 0 n ^ 2)) := by
  have h₀ : (0 : ℝ) ∈ Ico 0 S.T := ⟨le_rfl,S.pos⟩
  have hn (n : ℕ) : 0 ≤ w (freq n) := hw _ (le_add_of_nonneg_left (Nat.cast_nonneg n))
  refine summable_of_sum_range_le (fun n => mul_nonneg (hn n) (by positivity)) (c := C) fun m =>
    le_of_tendsto (tendsto_finsetSum (Finset.range m) (fun n _ => Tendsto.const_mul (w (freq n))
      (((S.convX.coord h₀ n).pow 2).add ((S.convV.coord h₀ n).pow 2)))) ?_
  filter_upwards [h m] with N hN
  have hz : (0 : ℝ) ∈ Icc 0 (P.finish (S.φ N)) := ⟨le_rfl,P.finish_nonneg _⟩
  simpa only [projectedMoment,Function.comp_apply,P.Xc_eq hz,P.Vc_eq hz] using! hN

/-- Passing to physical time and amplitudes costs only a fixed constant.
The output is indexed by the real sine modes with a zero slot. -/
theorem Trajectory.scaled_initial_moment (S : P.Trajectory) (hw : ∀ x ≥ 1, 0 ≤ w x)
    (h : Summable (fun n => w (freq n) * (S.x 0 n ^ 2 + S.v 0 n ^ 2))) :
    Summable (fun n : ℕ => w n * ((unweight S.displacement 0 n)^2 +
      (slots S.speed 0 n)^2)) := by
  apply (summable_nat_add_iff 1).mp
  refine Summable.of_nonneg_of_le ?_ ?_ (h.mul_left (β⁻¹ + (β^2)⁻¹))
  · intro n
    rw [freq_cast]
    exact mul_nonneg (hw _ (le_add_of_nonneg_left (Nat.cast_nonneg n))) (by positivity)
  · intro n
    have hf : 1 ≤ freq n := le_add_of_nonneg_left (Nat.cast_nonneg _)
    rw [freq_cast, mul_left_comm (β⁻¹ + (β^2)⁻¹)]
    apply mul_le_mul_of_nonneg_left _ (hw _ hf)
    simp only [unweight,slots,displacement,speed,Rescale.X,Rescale.V,zero_div,div_div]
    exact Sparse.scaled_initial_pair_le P.hβ.1 hf _ _

/-- A bound for arbitrarily large prefixes suffices. In particular no
convergence of the initial coefficients of the whole family is assumed. -/
theorem extract_initial_moment (P : Approximation β E γ)
    (hw : ∀ x ≥ 1, 0 ≤ w x) (h : P.ProjectionBound w) :
    ∃ (k : ℕ → ℕ) (Q : Approximation β E γ) (S : Q.Trajectory),
      (∀ N, N ≤ k N) ∧ Q.X = P.X ∘ k ∧ Q.V = P.V ∘ k ∧
      Summable (fun n : ℕ => w n * ((unweight S.displacement 0 n)^2 +
        (slots S.speed 0 n)^2)) := by
  obtain ⟨C,hC⟩ := h
  have hk : ∀ m : ℕ, ∃ N ≥ m, P.projectedMoment w N m ≤ C := fun m =>
    frequently_atTop.mp (hC m) m
  choose k hmono hle using hk
  obtain ⟨Q,hx,hv⟩ := P.trim k hmono
  obtain ⟨S⟩ := Q.extract
  refine ⟨k,Q,S,hmono,hx,hv,S.scaled_initial_moment hw (S.initial_moment hw (C := C) ?_)⟩
  intro m
  filter_upwards [S.strict.tendsto_atTop.eventually (eventually_ge_atTop m)] with N hN
  unfold projectedMoment
  rw [hx,hv]
  refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hN) ?_).trans (hle (S.φ N))
  exact fun n _ _ => mul_nonneg (hw _ (le_add_of_nonneg_left (Nat.cast_nonneg n))) (by positivity)

end Damping.Terminal.Approximation
