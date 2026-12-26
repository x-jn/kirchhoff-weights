module

public import Weights.PhaseDamped

@[expose] public section

/-!
# The retained trial transfers

The old transfer estimates compare two damped shots. The new edge
compares a damped physical shot with an undamped model. The retained
bands supply both inequalities for the generation indices.
-/

noncomputable section
namespace Kirchhoff.Unified.Stage.Bootstrap

open Cascade Cascade.Directions Weights.Phase

variable {a R β L L₀ B C J α F J₀ E : ℝ} {K M : ℕ}
    {V S H : ℕ → ℝ} {e : ℕ → ℕ}
    {T U : Label → ℕ → Op} {ω γ : Label → ℝ} {D D' : ℕ → ℝ}

def OldTransfers (a R α β L₀ J₀ E : ℝ) (V S H : ℕ → ℝ) (e : ℕ → ℕ) (K M : ℕ)
    (ω γ : Label → ℝ) (D D' : ℕ → ℝ) (T U : Label → ℕ → Op) : Prop :=
  ∀ i m, m ∈ retained K M i → ∀ s, middle S H e m ≤ s → s < middle S H e (m+1) →
    Passive.OldStep a R α β (γ i) (ω i) L₀ J₀ E
      (weight a R α V S H (Weights.Phase.outgoing S H e) K M s) S i.1 (m/4) (D s) (D' s) (U i s) (T i s)

theorem OldTransfers.zero :
    OldTransfers a R α β L₀ J₀ E V S H e K 0 ω γ D D' T U :=
  fun _ _ hi => (Nat.not_lt_zero _ (mem_retained.mp hi).2).elim

theorem OldTransfers.close
    (ho : OldTransfers a R α β L₀ J₀ E V S H e K M ω γ D D' T U)
    (hw : Schedule a R V S H) (hm : Loss.Moments a R α L₀ S)
    (hG : Passive.Gains a L₀ F C J₀ E K) (hF : 0 ≤ F)
    (hL : 1 ≤ L) (hB : 0 ≤ B) (hβ : β ≤ 1)
    (hlow : ∀ i : Label, M ∈ bands K i → Damping.Waits.freq R a i.1 ≤ B * ω i)
    (hg : ∀ i : Label, M ∈ bands K i → 0 ≤ γ i)
    (hv : ∀ i : Label, M ∈ bands K i → 1+γ i ≤ V i.1)
    (hnew : ∀ i, M ∈ bands K i → ∀ s, middle S H e M ≤ s → s < middle S H e (M+1) →
      NewStep a R β (γ i) (ω i) L B J (weight a R α V S H (Weights.Phase.outgoing S H e) K M s)
        i.1 (M/4) (T i s) (U i s)) :
    StepClose a R α V S H e K M T U (stepCost a L B (C*F) J K) := by
  refine step_close (C := C*F) (J := J) (T := T) (U := U) (e := e) hw hL hB hβ hlow hg hv ?_ hnew
  intro i m hi s hs ht
  have h₁ := ((mem_bands_iff ..).mp (mem_retained.mp hi).1).1.1
  rw [norm_sub_rev,mul_assoc]
  exact (ho i m hi s hs ht).near hw hm hG (hw.weight_pos ..).le hF (h₁.trans (Nat.le_succ _))

end Kirchhoff.Unified.Stage.Bootstrap
