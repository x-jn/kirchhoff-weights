module

public import Damping.LogWeightsString
public import Damping.PowersApply
public import Damping.SineEnergy
public import Damping.SineTrace
public import Weights.Statement

@[expose] public section

/-!
# The common supercritical data in physical coordinates

The functions in the Gevrey estimates are precisely the initial traces
of the displacement and its time derivative in the equation. The same
solution appears in every convergence and divergence statement.
-/

noncomputable section

open Set Real Filter MeasureTheory Kirchhoff
open scoped Topology

namespace Damping.LogWeights

variable {δ σ s r : ℝ} {a b : ℕ → ℝ} {f g : ℝ → ℝ}

/-- A squared exponential norm of the two actual Dirichlet data at the
same radius. -/
def Moment (f g : ℝ → ℝ) (s r : ℝ) : Prop :=
  Summable (fun n => exp (2*r*freq n^(1/s)) * (coeff f n ^ 2 + coeff g n ^ 2))

theorem moment_iff
    (h : ∀ n, coeff f n = a (n+1) ∧ coeff g n = b (n+1)) :
    Moment f g s r ↔
      Summable (fun n : ℕ => exp (2*r*(n : ℝ)^(1/s)) * ((a n)^2 + (b n)^2)) := by
  rw [← summable_nat_add_iff 1]
  unfold Moment
  have he :
      (fun n => exp (2*r*freq n^(1/s)) * (coeff f n ^ 2 + coeff g n ^ 2)) =
      (fun n : ℕ => exp (2*r*((n+1 : ℕ) : ℝ)^(1/s)) *
        ((a (n+1))^2 + (b (n+1))^2)) := by
    funext n
    rw [(h n).1,(h n).2,String.freq_cast]
  rw [he]

theorem Moment.gevrey (h : Moment f g s r) (hr : 0 < r)
    (hc : ∀ n, coeff f n = a (n+1) ∧ coeff g n = b (n+1)) :
    String.Gevrey s a ∧ String.Gevrey s b := by
  have hm := (moment_iff hc).mp h
  exact ⟨⟨r,hr,Summable.of_nonneg_of_le (fun n => by positivity)
      (fun n => mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg _))
        (exp_pos _).le) hm⟩,
    ⟨r,hr,Summable.of_nonneg_of_le (fun n => by positivity)
      (fun n => mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (sq_nonneg _))
        (exp_pos _).le) hm⟩⟩

/-- The time derivative in all physical assertions is taken from the
displacement. The conditions on the infinite sums precede their limits. -/
def SupercriticalString (δ σ : ℝ) (a b : ℕ → ℝ) (T : ℝ) (u v : ℝ → ℕ → ℝ) : Prop :=
  0 < T ∧ String.Solves (Powers.power δ σ) (Ico 0 T) a b u v ∧ String.Blowup T u v ∧
  String.AllWeights (weight σ) a b ∧
  (∀ n, coeff (String.wave u 0) n = a (n+1) ∧
    coeff (velocity (String.wave u) 0) n = b (n+1)) ∧
  Weights.AllData (weight σ) (String.wave u 0) (velocity (String.wave u) 0) ∧
  (∀ s : ℝ, Powers.critical σ < s → ∀ r : ℝ, 0 < r →
    Moment (String.wave u 0) (velocity (String.wave u) 0) s r) ∧
  String.Classical (Powers.power δ σ) (String.wave u) T (String.wave u 0)
    (velocity (String.wave u) 0) ∧
  (∀ t ∈ Ico 0 T, ∀ q : ℝ, InDomain q (String.wave u t) ∧
    InDomain q (velocity (String.wave u) t)) ∧
  (∀ t ∈ Ico 0 T, Summable (fun n => Powers.power δ σ (freq n) *
      coeff (velocity (String.wave u) t) n ^ 2) ∧
    IntervalIntegrable (String.power (Powers.power δ σ) (String.wave u)) volume 0 t ∧
    doubledEnergy (String.wave u) t +
      4 * (∫ z in (0 : ℝ)..t, String.power (Powers.power δ σ) (String.wave u) z) =
      doubledEnergy (String.wave u) 0) ∧
  ∀ q : ℝ, 0 < q →
    Tendsto (fun t => normSq (1/2 + q) (String.wave u t) +
      normSq q (velocity (String.wave u) t)) (𝓝[<] T) atTop

theorem physical_of_solution {T : ℝ} {u v : ℝ → ℕ → ℝ}
    (hδ : 0 < δ) (hσ : 0 ≤ σ) (hlt : σ < 1/4)
    (hw : String.AllWeights (weight σ) a b)
    (hs : String.Solves (Powers.power δ σ) (Ico 0 T) a b u v)
    (hb : String.Blowup T u v) :
    SupercriticalString δ σ a b T u v := by
  obtain ⟨ha,hb',_⟩ := common_string_data hlt hw
  have hn (n : ℕ) : 0 ≤ Powers.power δ σ n := Powers.power_nonneg hδ.le σ (Nat.cast_nonneg n)
  have hg (n : ℕ) : Powers.power δ σ n ≤ δ * (1 + (n : ℝ)) :=
    Powers.power_growth hδ.le hσ (by linarith) (Nat.cast_nonneg _)
  obtain ⟨hu,hv⟩ := hs.rapid hn ha hb' hs.stiffness_control
  have hG : 0 ≤ 2*δ := by positivity
  have hg' := String.damping_bound hn hδ.le hg
  have hc (n : ℕ) : coeff (String.wave u 0) n = a (n+1) ∧
      coeff (velocity (String.wave u) 0) n = b (n+1) := by
    have h0 := hs.coefficients hu hv hs.2.2.start n
    exact ⟨h0.1.trans (hs.mode (n+1)).initialU, h0.2.trans (hs.mode (n+1)).initialV⟩
  refine ⟨hb.1,hs,hb,hw,hc,hs.initial_estimates hu hv hw,?_,?_,
    fun _ ht => hs.all_domains hu hv ht,
    fun _ ht => ⟨hs.power_summable hu hv hG hg' ht,hs.energy_balance hu hv hG hg' ht⟩,
    (hs.blowup_iff hu hv).mp hb⟩
  · have hw₁ := hw 1 one_pos 1 one_pos
    simp only [one_mul, rpow_one] at hw₁
    exact fun s hs r hr => (moment_iff hc).mpr (supercritical_summable hlt.le hw₁ s hs r hr)
  · rw [hs.velocity_eq hu hv hs.2.2.start,hs.wave_initial.1,hs.wave_initial.2]
    exact hs.classical_of_rapid hu hv hG hg'

theorem physical_of_counterexample (hδ : 0 < δ) (hσ : 0 ≤ σ) (hlt : σ < 1/4)
    (h : String.Counterexample (Powers.power δ σ) (weight σ)) :
    ∃ a b T u v, SupercriticalString δ σ a b T u v := by
  obtain ⟨a,b,T,u,v,hw,hs,_,hb⟩ := h
  exact ⟨a,b,T,u,v,physical_of_solution hδ hσ hlt hw hs hb⟩

theorem physical_supercritical (hδ : 0 < δ) (hσ : 0 ≤ σ) (hlt : σ < 1/4)
    (hneg : NegativeCase (Powers.power δ σ) (weight σ)) :
    ∃ a b T u v, SupercriticalString δ σ a b T u v :=
  physical_of_counterexample hδ hσ hlt (hneg
    ((Powers.regular_iff hδ hσ).mpr (by linarith))
    ⟨weight_mono hlt.le,fun _ hx => weight_nonneg hx⟩ (weight_dini hδ hσ hlt))

end Damping.LogWeights
