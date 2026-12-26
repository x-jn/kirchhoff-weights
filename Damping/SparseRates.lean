module

public import Unified.StageZetaPast
public import Weights.PhaseObservation

@[expose] public section

/-!
# The long incoming interval on the observed return path

The phase estimates use the excess number of outgoing returns. The
damped clock uses the full count. Their centers agree, so the divisor
on the long interval and the damping exponent use the very same nodes.
-/

noncomputable section
namespace Damping.Sparse

open Kirchhoff.Cascade Kirchhoff.Cascade.Directions Kirchhoff.Cascade.PassiveRoute
open Kirchhoff.Weights.Phase Kirchhoff.Unified.Stage Kirchhoff.Unified.Stage.Passive
open Real

variable {r : HalfStay.Route} {K M W : ℕ} {S H D : ℕ → ℝ} {p : ℕ → ℕ}
    {A B c d ε μ η θ A₀ : ℝ} {T : Label → ℕ → Op} {i : Label} {v : Plane}

def excess (S H : ℕ → ℝ) (p : ℕ → ℕ) (m : ℕ) := p m - Damping.Waits.incoming S H m

theorem excess_le (hp : Allowed S H W p) (m : ℕ) : excess S H p m ≤ W :=
  Nat.sub_le_iff_le_add'.mpr (hp m).2

theorem center_eq (hp : Allowed S H W p) (m : ℕ) :
    middle S H (excess S H p) m = Damping.Waits.middle S H p m := by
  unfold middle Kirchhoff.Weights.StageWeight.mark Damping.Waits.middle Damping.Waits.nodeStart
  apply Finset.sum_congr rfl
  intro j _
  change Damping.Waits.incoming S H j + (p j - Damping.Waits.incoming S H j) + 1 +
    Damping.Waits.incoming S H (j+1) = p j + 1 + Damping.Waits.incoming S H (j+1)
  rw [Nat.add_sub_of_le (hp j).1]

theorem pastStop_eq (hp : Allowed S H W p) (i : Label) :
    pastStop S H (excess S H p) i = Damping.Waits.middle S H p (introEdge i) :=
  center_eq hp _

/-- The bound includes the case when the band reaches the first node.
Only the first F escapes the long-interval argument. -/
theorem past_of_observations
    (hK : 2 ≤ K) (hr : PreparationRate r μ) (hμ : 0 ≤ μ)
    (ho : Observations r S H (excess S H p) K M T A₀ ε μ)
    (hb : BothEnds r S H (excess S H p) K M i (T i)
      (divisors r S H (excess S H p) T i) B c θ)
    (hi : 1 ≤ i.1) (hne : i ≠ (1,.F)) (hm : introEdge i ≤ M)
    (hv : ‖v‖ = 1) (hin : introEdge i ≠ 0 → r.model.Inner i .past v)
    (hd : ∀ j < pastStop S H (excess S H p) i, D j ≤ d)
    (hf : ProductBound (T i) 0 (pastStart S H (excess S H p) K i)
      (A * exp (μ/4/64 * H (i.1-1)))) :
    let s := pastStart S H (excess S H p) K i
    let t := pastStop S H (excess S H p) i
    let G := magnitude (shift (divisors r S H (excess S H p) T i) s)
    s ≤ t ∧ PastData (T i) D G v s t A B c d μ (μ/4) (H (i.1-1)) ∧
      exp (2*μ*H (i.1-1)) ≤ divisor G 0 (t-s) := by
  obtain ⟨_,_,h₁,h₂,h₃,_,_⟩ := long_interval S H (excess S H p) hK hi hne
  have he := (ho.past hr hμ hm).past hr hμ (fun _ => divisors_one ..) hK hi hne
  obtain ⟨hband,hpull,_⟩ := hb.1 hm v hv hin
  exact ⟨h₁.trans (h₂.trans h₃),
    ⟨ho.1 i,hd,fun _ => divisors_one ..,hband,hpull,hf,fun _ => he⟩,he⟩

end Damping.Sparse
