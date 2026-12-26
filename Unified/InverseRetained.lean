module

public import Unified.InverseAxis
public import Weights.PhaseEndpoint
public import Weights.PhaseRecent

@[expose] public section

/-!
# Angle changes at the old chronological switches

For a recent removal the two products may have different lengths.
Only the first short wait after the removal must coincide. At the
last old switch the trial weight already dominates the pure radius.
-/

noncomputable section
namespace Kirchhoff.Unified.Stage

open Cascade Cascade.Directions Cascade.Products Cascade.PassiveRoute Cascade.BandLimit
open Cascade.HalfStay (Endpoint)
open Weights.Phase
open Damping.Waits (nodeGen nodeGen_middle)

variable {r : HalfStay.Route} {i : Label} {a R α μ B c A θ : ℝ} {K M W : ℕ}
    {T U : Label → ℕ → Op} {V S H : ℕ → ℝ} {e : ℕ → ℕ} {v : Plane}

def pastProduct (S H : ℕ → ℝ) (e : ℕ → ℕ) (K : ℕ) (T : Label → ℕ → Op) (i : Label) :=
  travel (T i) (pastStart S H e K i) (pastStop S H e i)

def futureProduct (S H : ℕ → ℝ) (e : ℕ → ℕ) (K M : ℕ) (T : Label → ℕ → Op) (i : Label) :=
  adjugate (travel (T i) (futureStart S H e i) (futureStop S H e K M i))

theorem past_axis (S H : ℕ → ℝ) (e : ℕ → ℕ) (hK : 1 ≤ K)
    (T : Label → ℕ → Op) (i : Label) (v : Plane) :
    pastValue (T i) (pastStart S H e K i) (pastStop S H e i) v (pastStop S H e i) =
      axis (pastProduct S H e K T i) v := by
  rw [past_inside (past_order S H e hK i),prepared_end,segment_shift,Nat.add_zero]
  rfl

theorem future_axis (S H : ℕ → ℝ) (e : ℕ → ℕ) (K : ℕ) (hi : removeEdge i+1 ≤ M)
    (T : Label → ℕ → Op) (v : Plane) :
    futureValue (T i) (futureStart S H e i) (futureStop S H e K M i) v (futureStart S H e i) =
      axis (futureProduct S H e K M T i) v := by
  have hst := future_order S H e K hi
  rw [future_inside hst,prepared_end,segment_reverse _ (by omega),Nat.zero_add,Nat.sub_sub_self hst]
  rfl

variable (hw : AngleReady a R α V S H K W A B c (boundaryCost B c μ α A) 1)
    (he : ∀ m, e m ≤ W) (hK : 2 ≤ K)
    (hr : Prepared r K) (hB : 0 < B) (hc : 0 < c) (hA : 0 ≤ A)
    (ht : PreparedBands r S H e K M T B c θ μ)
    (hu : PreparedBands r S H e K (M+1) U B c θ μ)

include hw he hK hr hB hc hA ht hu

theorem retained_intro (hi : introEdge i ≤ M)
    (hv : ‖v‖ = 1) (hv' : Endpoint (r.U i (introEdge i)) .past v)
    (herr : ∀ j, pastStart S H e K i ≤ j → j < pastStop S H e i →
      ‖T i j - U i j‖ ≤ A * weight a R α V S H (outgoing S H e) K M j) :
    radius a R V S H (outgoing S H e) (pastStop S H e i) *
      ‖axis (pastProduct S H e K T i) v - axis (pastProduct S H e K U i) v‖ ≤
      weight a R α V S H (outgoing S H e) K M (pastStop S H e i) := by

  have hi' := hi.trans (Nat.le_succ M)
  have hK' : 1 ≤ K := by omega
  obtain ⟨hg,h₁,h₂,_⟩ := ht.past_control hr hK hi hv hv'
  obtain ⟨hh,h₃,h₄,_⟩ := hu.past_control hr hK hi' hv hv'
  have hstop : pastStop S H e i ≤ Damping.Waits.middle S H (outgoing S H e) (M+1) :=
    (middle_strict S H e).monotone hi'
  have h := hw.introduction (common_allowed S H he) hv hg hh hB hc hA
    h₁ h₃ h₂ h₄ (past_order S H e hK' i) hstop herr
  rw [past_axis S H e hK',past_axis S H e hK',one_mul] at h
  exact h

omit hw he hK hr hB hc hA ht hu in
private theorem strict_end (hK : 2 ≤ K) (hi : removeEdge i+1 < M) :
    removeEdge i+1 < endMark K M i := by
  unfold endMark
  refine lt_min ?_ hi
  obtain ⟨l,d⟩ := i
  cases d <;> simp only [removeEdge] <;> omega

theorem retained_remove (hi : removeEdge i+1 < M)
    (hv : ‖v‖ = 1) (hv' : Endpoint (r.U i (removeEdge i+1)) .future v)
    (hα : 0 < α) (hμ : α < 4*μ) (hrate : PreparationRate r μ)
    (hT : ∀ j, (T i j).det = 1) (hU : ∀ j, (U i j).det = 1)
    (herr : ∀ j, futureStart S H e i ≤ j → j < futureStop S H e K M i →
      ‖T i j - U i j‖ ≤ A * weight a R α V S H (outgoing S H e) K M j) :

    radius a R V S H (outgoing S H e) (futureStart S H e i) *
      ‖axis (futureProduct S H e K M T i) v - axis (futureProduct S H e K (M+1) U i) v‖ ≤
      weight a R α V S H (outgoing S H e) K M (futureStart S H e i) := by
  have hi' := hi.trans_le (Nat.le_succ M)
  obtain ⟨hg,h₁,h₂,_⟩ := ht.future_control hr hi.le hv hv'
  obtain ⟨hh,h₃,h₄,_⟩ := hu.future_control hr hi'.le hv hv'
  rw [← future_axis S H e K hi.le,← future_axis S H e K hi'.le]
  by_cases hl : i.1+K+3 ≤ M/4
  · have hu' : futureStop S H e K (M+1) i = futureStop S H e K M i := by
      unfold futureStop endMark
      rw [min_eq_left (by omega),min_eq_left (by omega)]
    rw [hu'] at hh h₃ h₄ ⊢
    have ht' : futureStop S H e K M i ≤
        Damping.Waits.middle S H (outgoing S H e) (4*(i.1+K+1)) :=
      (middle_strict S H e).monotone (min_le_left ..)
    have hs : i.1 ≤ nodeGen S H (outgoing S H e) (futureStart S H e i) := by
      rw [futureStart,common_middle,nodeGen_middle,removal_gen]
    have h := hw.old_removal (common_allowed S H he) hv hg hh hB hc hA h₁ h₃ h₂ h₄
      (future_order S H e K hi.le) hl hs ht' herr
    rwa [one_mul] at h

  · have hn := strict_end hK hi
    have hn' := strict_end hK hi'
    have hi₀ : minimum S H (removeEdge i+1) ≤ outgoing S H e (removeEdge i+1) :=
      Nat.le_add_right ..
    have hst := future_order S H e K hi.le
    have hlen : minimum S H (removeEdge i+1) ≤
        futureStop S H e K M i - futureStart S H e i :=
      (last_outgoing S H e hn hi₀).1
    have hcost : 0 ≤ boundaryCost B c μ α A := by
      have hr' := returnCost_pos hμ
      unfold boundaryCost
      positivity
    have h := recent_boundary hw.toSchedule hα hμ hrate (by omega : M/4 ≤ i.1+K+2)
      hn hn' hv hB hc hA (divisors_one r S H e T i) (divisors_one r S H e U i)
      hT hU (ht i).2.2 (hu i).2.2 h₁ h₃ h₂ h₄
      (fun j hj hj' => herr j hj (by
        change j < futureStart S H e i + minimum S H (removeEdge i+1) at hj'
        omega))
    have h' := hw.recent_removal hcost h
    rw [one_mul] at h'
    exact h'

end Kirchhoff.Unified.Stage
