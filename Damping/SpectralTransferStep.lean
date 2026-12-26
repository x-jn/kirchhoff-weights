module

public import Damping.SpectralTransfer
public import Damping.SpectralCommonStep
public import Damping.SpectralTesting

@[expose] public section

/-!
# One simultaneous comparison for the selected directions

Each pair of periods is compared before introducing the test label.
On an old edge both periods have the same shear. On the appended
edge the model is undamped, and the full physical shear is charged
once to the weight of that edge.
-/

noncomputable section
namespace Damping.Clusters.Transfer
open Kirchhoff.Cascade Kirchhoff.Cascade.Directions
open Kirchhoff.Weights Kirchhoff.Weights.Phase Kirchhoff.Unified.Stage
open Damping.Waits (freq nodeGen_of_edge)

variable {a R β α A L C G F J D : ℝ} {S W V : ℕ → ℝ} {e : ℕ → ℕ}
    {γ : ℝ → ℝ} {d : Label → ℝ} {K M : ℕ}
    {P : ℕ → Old.Period} {T : Label → ℕ → Op}

def price (a F G D J : ℝ) (K : ℕ) :=
  stepCost a F G (commonCost F (G*a^(K+1)) * D) J K

theorem price_nonneg (J : ℝ) (K : ℕ) (hF : 0 ≤ F) (hD : 0 ≤ D)
    (hG : 0 ≤ G) (ha : 0 ≤ a) : 0 ≤ price a F G D J K :=
  stepCost_nonneg _ _ _ _ _ (mul_nonneg (commonCost_nonneg hF (by positivity)) hD)

local notation "wt" => weight a R α V S W (outgoing S W e) K M

/-- The same period in a hypothesis is used simultaneously for all
tested frequencies, including external labels. -/
theorem step_close_of_periods
    (h : Sparse.FrequencyBox a R β A L C d γ V S W)
    (hG : max A L ≤ G) (hs : (G * total a R V W)^2 ≤ (2*1)⁻¹)
    (hF : 1 ≤ F)
    (hv : ∀ s < middle S W e (M+1), Old.Period.Valid F (P s))
    (hold : ∀ m < M, ∀ s, middle S W e m ≤ s → s < middle S W e (m+1) →
      ∃ p : Old.Period, Old.Period.Valid F p ∧ Old.Period.Close p (P s) (D * wt s) ∧
        ∀ i, T i s = ofPairOp (Damping.Transfer.reduced
          (Real.sqrt β * γ (d i) / d i) p (d i / freq R a (m/4))))
    (hnew : ∀ s, middle S W e M ≤ s → s < middle S W e (M+1) →
      ∃ p : Old.Period, Old.Period.Valid F p ∧ Old.Period.Close p (P s) (J * wt s) ∧
        ∀ i, T i s = ofPairOp (p.U (d i / freq R a (M/4)))) :
    StepClose a R α V S W e K M T
      (table a R β γ d S W (outgoing S W e) (middle S W e (M+1)) P)
      (price a F G D J K) := by
  have hw := (h.boxes 0 0).schedule
  have ht := tests_of_box h hG hs
  have hg : 0 ≤ G := zero_le_one.trans (((h.boxes 0 0).box.trans (le_max_left _ _)).trans hG)
  refine step_close (γ := fun i => γ (d i)) (ω := d) hw hF hg (h.boxes 0 0).upper
    (fun i _ => (ht i).2.1) (fun i _ => (ht i).2.2.1) (fun i _ => (ht i).2.2.2) ?_ ?_
  · intro i m hm s hl hr
    obtain ⟨hband,hm'⟩ := mem_retained.mp hm
    have hu := hr.trans_le ((middle_strict S W e).monotone (Nat.succ_le_succ hm'.le))
    obtain ⟨p,hp,hpq,he⟩ := hold m hm' s hl hr
    have hi := ((mem_bands_iff ..).mp hband).1.1
    have hρ := (ht i).1.ratio (K := K) hw hg (hi.trans (Nat.le_succ _))
    rw [he i,table_eq hu,nodeGen_of_edge S W (outgoing S W e) (m := m) hl hr,mul_assoc]
    exact common_difference hF (mul_nonneg hg (pow_nonneg hw.apos.le _)) hp (hv s hu) hpq hρ (ht i).1.shear
  intro i _ s hl hr
  obtain ⟨p,hp,hpq,he⟩ := hnew s hl hr
  refine ⟨(ht i).1,p,P s,hp,hv s hr,hpq,he i,?_⟩
  rw [table_eq hr,nodeGen_of_edge S W (outgoing S W e) (m := M) hl hr]

end Damping.Clusters.Transfer
