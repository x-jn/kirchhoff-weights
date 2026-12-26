module

public import Unified.StagePassiveOld
public import Unified.StagePassiveAppend
public import Unified.StageAnchor

@[expose] public section

/-!
# One threshold for the passive estimates

Choose the box radii and the resulting comparison constants first.
Then the convergence in H3 supplies a single threshold working across
all labels, times and choices of outgoing waits.
-/

noncomputable section
namespace Kirchhoff.Unified.Stage

open Damping.Waits Real Filter

namespace Passive

/-- Constants for the finite-arc estimates, independent of the stage.
The parameters A,B,c,C are those of the normalized transfer estimates.
E bounds the model endpoint and J is the active box radius. F controls
the input discrepancy. P bounds the appended model after division by
the cube of the cutoff. L controls the transfer error there. -/
structure Constants where
  A : ℝ
  B : ℝ
  c : ℝ
  C : ℝ
  d : ℝ
  E : ℝ
  J : ℝ
  F : ℝ
  P : ℝ
  L : ℝ
  envelopeA : ℝ
  envelopeB : ℝ
  tail : ℝ
  hA : 1 ≤ A
  hB : 0 < B
  hc : 0 < c
  hC : 0 ≤ C
  hd : 0 ≤ d
  hE : 0 ≤ E
  hJ : 0 ≤ J
  hF : 0 ≤ F
  hP : 0 ≤ P
  hL : 0 ≤ L
  hbase : 0 ≤ envelopeA
  hweight : 0 ≤ envelopeB
  htail : 0 ≤ tail

structure Uniform (q : Constants) (a R α μ : ℝ) (V S H : ℕ → ℝ) (K W : ℕ) : Prop where
  positive : 0 < μ
  decay : α = μ/4
  damping : DampingReady a R α V S H K W q.d
  energy : EnergyReady a R α V S H K W q.envelopeB q.tail
  anchor : q.J * (2 * total a R V H) ≤ 1
  past : q.A*(q.B/q.c) ≤ exp (μ/2*S 0)
  future : q.B/q.c ≤ exp (α/16*S 0)
  displacement : ∀ l, Scale q.A q.B q.c q.C (Damping.Waits.freq R a l)
  small : ∀ l, Small (Damping.Waits.freq R a l) (cutoff α S l) (q.E+1) q.J
    (max 1 (pastCap q.A q.B q.c)) (changeCost a q.F K W)
  quarter : ∀ l, 2 * cutoff α S l ^ ((1:ℝ)/4) ≤ 1
  last : ∀ l, a * (2 + q.L * q.P * edgeCost q.envelopeA μ) *
    (Damping.Waits.freq R a l * cutoff α S l) ≤ 1

end Passive

theorem Family.passive_ready {a α μ : ℝ} {𝒱 𝒮 ℋ : ℝ → ℕ → ℝ} (h : Family a 𝒱 𝒮 ℋ)
    (hμ : 0 < μ) (hα : α = μ/4) (q : Passive.Constants) (K W : ℕ) :
    ∀ᶠ R : ℝ in atTop, Passive.Uniform q a R α μ (𝒱 R) (𝒮 R) (ℋ R) K W := by
  have ha : 0 < α := hα.symm ▸ (show 0 < μ/4 by positivity)
  have hcost := edgeCost_nonneg q.hbase hμ
  have hu := Passive.scale_of_large q.hA q.hB q.hc q.hC
  have hv := h.passive_small ha (add_nonneg q.hE zero_le_one) q.hJ
    (le_max_left 1 (Passive.pastCap q.A q.B q.c)) (changeCost_nonneg h.growth q.hF K W)
  have hw := h.append_small ha (mul_nonneg (mul_nonneg q.hL q.hP) hcost)
  have h₀ := Weights.Phase.common_absorb h (half_pos hμ) (q.A*(q.B/q.c))
  have h₁ := Weights.Phase.common_absorb h (show 0 < α/16 by positivity) (q.B/q.c)
  filter_upwards [h.damping_ready ha K W q.hd,h.energy_ready ha K W q.hweight q.htail,
    h.anchor_small q.J,h₀,h₁,hu,hv,h.recent_small ha,hw] with R t e u v x d s y z
  exact ⟨hμ,hα,t,e,u,v,x,fun l => d _ (le_freq t.rpos.le h.growth.le l),s,y,z⟩

namespace Passive.Uniform

variable {q : Constants} {a R α μ β γ : ℝ} {V S H : ℕ → ℝ}
  {p : ℕ → ℕ} {K W l : ℕ}

theorem clock (u : Uniform q a R α μ V S H K W)
    (hp : Allowed S H W p) (hβ : β ≤ 1) (hγ : 0 ≤ γ) (hl : 1+γ ≤ V l) :
    LabelClock a R α β γ V S H p K W l q.d :=
  ⟨u.damping,hp,hβ,hγ,hl⟩

theorem previous (u : Uniform q a R α μ V S H K W) (hS : ∀ i, S (i+1) ≤ 2*S i) (l : ℕ) :
    S l ≤ 2*H (l-1) := by
  cases l with
  | zero =>
    have h := u.damping.upper 0
    rw [Nat.zero_sub]
    exact h.trans (le_mul_of_one_le_left (u.damping.Hnonneg _) (by norm_num))
  | succ i => exact (hS i).trans (mul_le_mul_of_nonneg_left (u.damping.upper i) (by norm_num))

end Passive.Uniform
end Kirchhoff.Unified.Stage
