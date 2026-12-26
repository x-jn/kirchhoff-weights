module

public import Kirchhoff.Gevrey.ShortFixedFlight

@[expose] public section

/-!
# Reusing the single-step comparison with both offsets zero

A comparison examines the table only at its source and in the terminal
offset sums. The source of a step has stamp strictly below the terminal
stamp. Erasing the terminal row in an auxiliary copy leaves both section
inputs, the physical flow and the ideal flow at the source unchanged
when the old offset rule is used on the copy. In particular no constraint
at the true terminal row is changed. The auxiliary box below is used
solely to pass the omitted-zero condition to the legacy comparison lemma.

Based on the trial table and one-step estimates of Jianuo Xu,
4b330a2d82b80b1d2d35148af923ff28271aed96 (CC BY 4.0).
-/

noncomputable section
namespace Kirchhoff.Gevrey.FixedResidual

open Cascade Cascade.Trial Cascade.Trial.ArcTable
open Cascade.Gluing (Pair)

variable {N : ℕ} {w : ℕ → ℕ} {D : Data N w Pair} {x : Table N w Pair}
  {s t : Node N w}

def eraseEnd (x : Table N w Pair) : Table N w Pair :=
  fun s => if stamp s = offset w (4*N) then 0 else x s

theorem eraseEnd_step (x : Table N w Pair) (h : Step s t) :
    eraseEnd x s = x s := ite_eq_right h.stamp_lt.ne

theorem eraseEnd_terminal (x : Table N w Pair) (P : Pair →L[ℝ] ℝ) :
    Data.terminal P (eraseEnd x) = 0 := by
  have hz : descend (eraseEnd x) (offset w (4*N)) = 0 := by
    unfold descend
    split
    · rename_i h
      exact ite_eq_left h.choose_spec
    · rfl
  simp [Data.terminal, Freeze.terminal, Data.component, array, hz]

/-- Each auxiliary row has its own exact active center. The passive
bounds on the original table suffice with slack 2 in the slow constraint. -/
def erasedData (D : Data N w Pair) (x : Table N w Pair) : Data N w Pair :=
  { D with ref := eraseEnd x, δ := 0, C := 2, ρ := fun _ _ => 1 }

theorem eraseEnd_mem (hx : x ∈ D.box) : eraseEnd x ∈ (erasedData D x).box := by
  have he (s : Node N w) (i : Mode N) : ‖eraseEnd x s i‖ ≤ ‖x s i‖ := by
    unfold eraseEnd
    split
    · simp
    · exact le_rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro s i
    by_cases ho : i.val = omitted s
    · have hz : ‖eraseEnd x s i‖ ≤ 0 := by
        simpa only [D.omitted_zero hx s i ho, norm_zero] using he s i
      simpa only [Data.center, Data.radius, ite_eq_left ho, sub_zero] using hz
    by_cases ha : i.val ∈ activeAt (edge s)
    · simp [Data.center, Data.radius, ho, ha, erasedData, Data.scale]
    · simpa only [Data.center, Data.radius, ite_eq_right ho, ite_eq_right ha,
        erasedData, sub_zero] using (he s i).trans (D.passive hx s i ha)
  · intro s hs i hi
    exact (he s i).trans (hx.2.1 s hs i hi)
  · intro s t h i hi
    have hs := slow_inactive (s := s) (i := i.val) hi
    have ht : i.val ∉ activeAt (edge t) := h.1 ▸ hs
    refine (norm_sub_le _ _).trans ?_
    rw [Data.slow, erasedData]
    simp only [mul_one, two_mul]
    exact add_le_add ((he t i).trans (D.passive hx t i ht))
      ((he s i).trans (D.passive hx s i hs))
  · intro s t h
    rw [eraseEnd, eraseEnd, h.stamp_eq, hx.2.2.2 s t h]

variable {β E H m T ν ε v r l u τ d : ℝ} {ω : Mode N → ℝ} {σ : ℕ → ℝ}
  {η : ↥(activeModes s) → ℝ}

theorem eraseEnd_localArc (x : Table N w Pair) (h : Step s t) :
    localArc β E ω σ (eraseEnd x) s = fixedArc β E ω σ x s := by
  simp only [localArc, inputState, eraseEnd_terminal, sub_zero, eraseEnd_step x h,
    fixedArc, fixedInput]

theorem eraseEnd_ideal (x : Table N w Pair) (h : Step s t) :
    TrialArc.ideal β E (eraseEnd x) s η = TrialArc.ideal β E x s η := by
  simp only [TrialArc.ideal, eraseEnd_step x h]

theorem eraseEnd_estimates (h : Step s t)
    (he : ShortFixed.Estimates β E H m T ν ε ω σ x s η) :
    TrialArc.Estimates β E H m T ν ε ω σ (eraseEnd x) s η := by
  cases he
  constructor <;> try assumption
  all_goals
    simp only [TrialArc.B, TrialArc.G, eraseEnd_terminal, eraseEnd_step x h,
      eraseEnd_localArc x h]
    assumption

theorem eraseEnd_flight (h : Step s t)
    (hf : ShortFixed.Flight β E H T m ν v r ε l u ω σ x s t η τ d) :
    TrialArc.Flight β E H T m ν v r ε l u ω σ (eraseEnd x) s t η τ d := by
  cases hf
  constructor <;> try assumption
  all_goals
    simp only [TrialArc.B, TrialArc.G, eraseEnd_terminal, sub_zero,
      eraseEnd_step x h, eraseEnd_localArc x h, eraseEnd_ideal x h]
    assumption

#print axioms eraseEnd_mem
#print axioms eraseEnd_estimates
#print axioms eraseEnd_flight

end Kirchhoff.Gevrey.FixedResidual
