module

public import Damping.ArcsFrozenStop
public import Damping.ArcsMarked

@[expose] public section

/-!
# Comparison with the passive transfer at the moving mark

The damping contribution is additive. The factor multiplying the
frequency gains both the chart displacement and the inverse clock.
-/

noncomputable section

namespace Damping.Arcs

open Set Kirchhoff

def markCost (H T m ν : ℝ) :=
  passiveShift (ceiling H) T ν * (freezeFactor H T + markedLip H (m/2))

variable {ι : Type*} [DecidableEq ι] {B A : Finset ι}
  {β H T r E E' σ m ε τ u κ ν t s S D k R : ℝ}
  {W L ρ d η : ι → ℝ} {P Q x v y w Y U f g : ι → ℝ → ℝ}
  {i l : A} {a b : Modal.Mark.Chart ↥A}

theorem FrozenAt.marked_input
    (h : FrozenAt B A β H T r W ρ d η x v Y U l.val τ u κ ν t s)
    (z : StartAt B A β H T r E E' σ W ρ d η P Q x v y w i a)
    (p : Band B A β H T r W L ρ d η)
    (v₀ : Slice B W β H T r E E' σ m ε P Q)
    (ha : m^2 ≤ Modal.Mark.margin β E 0 0 i a)
    (hf : sample A f g 0 = start i σ (stiffness B β x 0)
      (activeEnergy (B ∪ A) B β x v 0) b)
    (hd : ∀ j, j ≠ i → ‖a j - b j‖ ≤ D) :
    Y i.val 0 = 0 ∧ f i.val 0 = 0 ∧ m/2 ≤ |U i.val 0 + g i.val 0| ∧
      ∀ j ∈ A.erase i.val, deviation Y U f g j ≤ D := by
  have hx := (h.initial _ i.property).1
  have hv := (h.initial _ i.property).2
  have hh := congrArg (fun p : Modal.State ↥A => (p.1 i, p.2 i)) hf
  have hc := start_low i σ (stiffness B β x 0) (activeEnergy (B ∪ A) B β x v 0) b

  have hgl : g i.val 0 = σ * Real.sqrt (Modal.Mark.margin (stiffness B β x 0)
      (activeEnergy (B ∪ A) B β x v 0) 0 0 i b) := (congrArg Prod.snd hh).trans hc.2
  refine ⟨hx.trans z.low.1, (congrArg Prod.fst hh).trans hc.1, ?_, ?_⟩
  · rw [hv,z.low.2,hgl,← mul_add,abs_mul,v₀.sign,one_mul]
    exact ((v₀.root p ha).trans (le_add_of_nonneg_right (Real.sqrt_nonneg _))).trans
      (le_abs_self _)
  · intro j hj
    obtain ⟨hne,hj⟩ := Finset.mem_erase.mp hj
    let k : A := ⟨j,hj⟩
    have hn : k ≠ i := fun he => hne (congrArg Subtype.val he)
    have hY : (Y j 0, U j 0) = a k :=
      (Prod.ext (h.initial _ hj).1 (h.initial _ hj).2).trans (z.other hn).1
    have hB := congrArg (fun p : Modal.State ↥A => (p.1 k, p.2 k)) hf
    have hfg : (f j 0, g j 0) = b k := hB.trans (start_other _ _ _ _ hn)
    change ‖(Y j 0,U j 0) - (f j 0,g j 0)‖ ≤ D
    rw [hY,hfg]
    exact hd k hn

private theorem mark_cost_bound (hH : 0 ≤ H) (hT : 0 ≤ T) (hν : 0 < ν)
    (hm : 0 < m) (hr : 0 ≤ r) (hD : 0 ≤ D) (R d : ℝ) :
    passiveShift (ceiling H) T ν * |R| * (freezeFactor H T * r) + d +
    passiveShift (ceiling H) T ν * |R| * (markedLip H (m/2) * D) ≤
    markCost H T m ν * |R| * (D+r) + d := by

  have hf := zero_le_one.trans (freezeFactor_ge H hT)
  have hl := zero_le_one.trans (markedLip_ge hH (half_pos hm))
  have hs := passiveShift_nonneg (hH.trans (ceiling_ge hH)) hT hν
  have hh := mul_nonneg (mul_nonneg hs (abs_nonneg R))
    (add_nonneg (mul_nonneg hf hD) (mul_nonneg hl hr))
  unfold markCost
  linarith only [hh]

theorem FrozenAt.passive_mark
    (h : FrozenAt B A β H T r W ρ d η x v Y U l.val τ u κ ν t s)
    (z : StartAt B A β H T r E E' σ W ρ d η P Q x v y w i a)
    (p : Band B A β H T r W L ρ d η)
    (v₀ : Slice B W β H T r E E' σ m ε P Q)
    (ha : m^2 ≤ Modal.Mark.margin β E 0 0 i a)
    (hf : sample A f g 0 = start i σ (stiffness B β x 0)
      (activeEnergy (B ∪ A) B β x v 0) b)
    (hB : Bounded A (stiffness B β x 0) H T 0 0 η 0 f g)
    (hE : Arcs.energy A (stiffness B β x 0) f g 0 = activeEnergy (B ∪ A) B β x v 0)
    (hS : Hit T τ u κ ν (η l.val) (f l.val) (g l.val) S)
    (hD : 0 ≤ D) (hd : ∀ j, j ≠ i → ‖a j - b j‖ ≤ D)
    (hk : |k| ≤ 1) (hk₂ : 2*k^2 ≤ β) (R : ℝ) :
    ‖Rop k (curve (B ∪ A) β T x) R t - Rop 0 (curve A (stiffness B β x 0) T f) R S‖ ≤
      markCost H T m ν * |R| * (D+r) + passiveDrag (ceiling H) T * |R*k| := by

  obtain ⟨hx,hf',hv,hg⟩ := h.marked_input z p v₀ ha hf hd
  have hb := meet_marked h.ideal hB p.card i.property l.property hx hf'
    (half_pos v₀.margin) hv (by simpa using hD)
    (by simpa only [h.energy,hE,sub_self,abs_zero] using hD) hg h.refHit hS
  refine (norm_sub_le_norm_sub_add_norm_sub _
    (Rop 0 (curve A (stiffness B β x 0) T Y) R s) _).trans ?_
  exact (add_le_add (h.toMeeting.passive hk hk₂ R) (hb.passive_ideal R)).trans
    (mark_cost_bound p.window.pos.le p.window.time h.hit.margin v₀.margin
      p.window.scale hD R _)

end Damping.Arcs
