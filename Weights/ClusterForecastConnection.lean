module

public import Damping.SparseConnection
public import Unified.PacketFutureRead

@[expose] public section

/-!
# Comparing the signed physical proposal with the actual packet period

The comparison passes through the signed visit at the actual reading.
The last-edge weight pays for the change in both the reading and
the physical frequency vector.
-/

noncomputable section
namespace Damping.Sparse

open Kirchhoff.Cascade Kirchhoff.Cascade.Factors Kirchhoff.Cascade.MarkTemplates
open Kirchhoff.Weights.CutReference (MovingMarks Four rates)
open Kirchhoff.Weights.Old (Period inputs)
open Kirchhoff.Unified.Select (physicalRates actualQuad connectionPeriod)
open Kirchhoff.Unified.Stage Kirchhoff.Unified.Stage.Restore
open Kirchhoff.Gevrey.Averaging (Admissible)
open Damping.Transfer.Modal (PacketSample Calibrated)
open Damping.Arcs (Control stiffness ceiling)
open Metric

variable {p M K : ℕ} [NeZero p] {c : Clock Bool p (M+1)}
    {a f g β E δ D J R A F G T m N ε κ Y L α E₁ : ℝ}
    {V : Set Key} {B : Fin 4 → Return} {v : Key → MarkTemplates.Pair} {d₀ : Key → ℝ}
    {n : MovingMarks β E B V v d₀} {P : CutAssembly.System a f g β E v d₀}
    {X : Four n P} {b : Values p} {Q : Set (ℝ × ℝ)}
    {ω : Label → ℝ} {γ : ℝ → ℝ} {U : ℕ → ℝ}
    {s : PacketSample c X b Q} {Z : ℕ → Period} {u : ℝ × ℝ}

theorem packet_connection_at_last
    (hc : s.PacketClose R Y U Z) (hY : 0 ≤ Y) (hcal : Calibrated X δ L G T J)
    (hcap : VisitCap X δ N) (hQ : Q ⊆ closedBall (β,E) δ)
    (hz : ∀ j, Profile.factors b j ∈ closedBall 1 δ)
    (hw : Schedule a R U c.short c.long) (hf : 0 < f) (hfg : f < g)
    (ho : ∀ j, |ω j - R * Ω a f g b j| ≤ J)
    (hquad : actualQuad a f g ω R M ∈ closedBall 1 δ)
    (hD : 0 ≤ D)
    {i k : c.Time (Fin.last M)} (hi : k.val = i.val+1)
    (hdev : s.gap (Fin.last M) i ≤ radius a R U c.short c.long c.out
      (c.stamp (Fin.last M) i) * D)
    (hu : u ∈ closedBall (β,E) δ)
    (hshift : dist u (s.params (Fin.last M) i) ≤
      c.trialWeight a R α U K (c.stamp (Fin.last M) i) * E₁) :
    let j := c.stamp (Fin.last M) i
    let p₀ := connectionPeriod X ω R M u i.val
    Period.Valid N p₀ ∧ Period.Close p₀ (Z j)
      (periodCost J Y D E₁ * c.trialWeight a R α U K j) := by
  intro j p₀
  have hu' := displaced_input hw hf hfg hquad hu
  refine ⟨hcap _ _ hu' i.val,?_⟩
  let q := s.params (Fin.last M) i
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
  have ht := hc _ i k hi
  have hm : s.gap (Fin.last M) i + radius a R U c.short c.long c.out j ≤
      (D+1) * w := by
    refine (add_le_add (hdev.trans (mul_le_mul_of_nonneg_right hrad.2 hD)) hrad.2).trans_eq ?_
    change w * D + w = _
    ring
  exact (hba.trans ht.symm).mono ((add_le_add (mul_le_mul_of_nonneg_left hdist hJ)
    (mul_le_mul_of_nonneg_left hm hY)).trans_eq (by
      change J * (max E₁ J * w) + Y * ((D+1) * w) = periodCost J Y D E₁ * w
      unfold periodCost
      ring))

end Damping.Sparse
