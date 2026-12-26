module

public import Damping.SparseVisits
public import Damping.SparseAligned
public import Damping.SparseDeviation
public import Unified.SelectSigned

@[expose] public section

/-!
# Comparison of the physical last edge with its displaced proposal

The parameter error is measured in the trial weight. The rate
displacement and the local deviation have the smaller pure weight.
-/

noncomputable section
namespace Damping.Sparse

open Kirchhoff.Cascade Kirchhoff.Cascade.Factors Kirchhoff.Cascade.MarkTemplates
open Kirchhoff.Weights.CutReference (MovingMarks Four rates)
open Kirchhoff.Weights.Old (Period inputs)
open Kirchhoff.Unified.Select (physicalRates actualQuad connectionPeriod)
open Kirchhoff.Unified.Stage Kirchhoff.Unified.Stage.Restore
open Kirchhoff.Gevrey.Averaging (Admissible)
open Damping.Transfer.Modal (Sample Trial Calibrated)
open Damping.Arcs (Control stiffness ceiling)
open Metric

variable {p M K : ℕ} [NeZero p] {c : Clock Bool p (M+1)}
    {a f g β E δ D J R A F G T m N ε κ Y L α E₁ : ℝ}
    {V : Set Key} {B : Fin 4 → Return} {v : Key → MarkTemplates.Pair} {d₀ : Key → ℝ}
    {n : MovingMarks β E B V v d₀} {P : CutAssembly.System a f g β E v d₀}
    {X : Four n P} {b : Values p} {Q : Set (ℝ × ℝ)}
    {ω : Label → ℝ} {γ : ℝ → ℝ} {U : ℕ → ℝ}
    {s : Sample c X b Q} {y : Run} {u : ℝ × ℝ}

def periodCost (J Y D E₁ : ℝ) := J * max E₁ J + Y * (D + 1)

theorem connection_at_last (h : Trial (runTrace c β ω γ y) (s.model δ) a R A F G T m J N ε κ
      U c.short c.long c.out c.N)
    (hc : Transfer.Constants G T m J Y N) (hcal : Calibrated X δ L G T J)
    (hcap : VisitCap X δ N) (hQ : Q ⊆ closedBall (β,E) δ)
    (hz : ∀ j, Profile.factors b j ∈ closedBall 1 δ)
    (hw : Schedule a R U c.short c.long) (hf : 0 < f) (hfg : f < g)
    (ho : ∀ j, |ω j - R * Ω a f g b j| ≤ J)
    (hquad : actualQuad a f g ω R M ∈ closedBall 1 δ)
    (hD : 0 ≤ D) (ha : 0 ≤ α)
    (hb : Bootstrap.bound c a R α β U 1 s.z (signedTable c.m b X s.frame) D)
    (hy : y.T = fun _ => T) {i k : c.Time (Fin.last M)} (hi : k.val = i.val+1)
    (hu : u ∈ closedBall (β,E) δ)
    (hshift : dist u (c.parameters β 1 s.z (Fin.last M) i) ≤
      c.trialWeight a R α U K (c.stamp (Fin.last M) i) * E₁) :
    let j := c.stamp (Fin.last M) i
    let p₀ := connectionPeriod X ω R M u i.val
    Control (ceiling G) (y.T j) (stiffness (support (M+1)) β (y.x j)) ∧
    Admissible N (y.D j) ∧ Period.Valid N p₀ ∧
    Period.Close p₀ (Transfer.physical (stiffness (support (M+1)) β (y.x j)) (y.D j))
      (periodCost J Y D E₁ * c.trialWeight a R α U K j) := by
  intro j p₀
  have hj : j < c.N := c.stamp_lt hi
  have hu' := displaced_input hw hf hfg hquad hu
  refine ⟨?_,(h.actual hc hj).1,hcap _ _ hu' i.val,?_⟩
  · rw [hy]
    exact (h.valid.full hj).control
  let q := c.parameters β 1 s.z (Fin.last M) i
  let w := c.trialWeight a R α U K j
  let d := Fin.ofNat 4 M
  have hnom : (q,rates a f g d (Profile.factors b (M/4))) ∈ inputs a f g β E d δ :=
    ⟨(q,_),⟨hQ (s.area _ _),hz (M/4)⟩,rfl⟩
  have hba := hcal.time d _ hu' _ hnom i.val
  have hrad := last_weight a R α U K hi
  have hJ := zero_le_one.trans hcal.one
  have hw₀ : 0 ≤ w := (hw.radius_pos _ _).le.trans hrad.2
  have hdist : dist (u,physicalRates ω R a M)
      (q,rates a f g d (Profile.factors b (M/4))) ≤ max E₁ J * w := by
    rw [Prod.dist_eq]
    refine max_le ?_ ?_
    · rw [mul_comm] at hshift
      exact hshift.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hw₀)
    · have hr := displaced_rates hw hJ ho M
      rw [← hrad.1] at hr
      exact hr.trans ((mul_le_mul_of_nonneg_left hrad.2 hJ).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) hw₀))
  have ht := visit_at_last h hc hcal.room hQ hz hi
  have hdev := sample_deviation (δ := δ) hw ha hD (s := s) rfl hb _ hi
  have hm : (s.model δ).deviation j + radius a R U c.short c.long c.out j ≤
      (D+1) * w := by
    refine (add_le_add (hdev.trans (mul_le_mul_of_nonneg_right hrad.2 hD)) hrad.2).trans_eq ?_
    change w * D + w = _
    ring
  exact (hba.trans ht.symm).mono ((add_le_add (mul_le_mul_of_nonneg_left hdist hJ)
    (mul_le_mul_of_nonneg_left hm (zero_le_one.trans hc.valid))).trans_eq (by
      change J * (max E₁ J * w) + Y * ((D+1) * w) = periodCost J Y D E₁ * w
      unfold periodCost
      ring))

end Damping.Sparse

