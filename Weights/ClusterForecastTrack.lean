module

public import Unified.PacketForecastPeriodic
public import Unified.PacketSampleTrack
public import Unified.PacketSampleState
public import Unified.PacketLossInputs

@[expose] public section

/-!
# Comparing a genuine stopped packet with a periodic mark

The inputs carry their own corrected coefficients. Only their
distance at the start and the subsequent drift of the first reading
appear in the estimate. The common interval is obtained after the
comparison on the full window.
-/

noncomputable section
namespace Kirchhoff.Unified.Stage.Restore.Clock.PacketPeriodic

open Cascade Set Weights.Cluster
open Damping.Arcs (amp deviation le_amp_snd ceiling)
open Damping.Transfer (sample_aligned sample_compare sampleTrack)
open Damping.Transfer.Modal (relative)
open Arc (PacketFace)

variable {σ : Type} {p M f s : ℕ} [NeZero p] {c : Clock σ p (M+1)}
    {q : Forecast.Parameter} {o : Forecast.Orbit Label}
    {φ : ∀ e : Fin (M+1), ℤ → Forecast.Parameter → c.Axis e → ℝ × ℝ}
    {a R μ H T m ν w P J E : ℝ} {ω : Label → ℝ} {ε τ : ℕ → ℝ}
    {D : Label → Param} {r : Label → ℝ}
    {b : Forecast.Packet.Scale D r}
    {Z : ℝ → PacketLoss.Field D r (support (M+1))}
    {p₀ : PacketLoss.Field D r (support (M+1))}
    {l : activeAt M} {t : ℝ}

local notation "A" => activeAt M
local notation "read₀" => reading (PacketLoss.law b (support (M+1))) (retained (M+1) A) b.β
local notation "x₀" => byLabel (Weights.Cluster.position Z)
local notation "v₀" => byLabel (Weights.Cluster.velocity Z)

theorem align
    (h : c.PacketPeriodic q o φ a R μ H T m ν w P ω ε τ f s)
    (u : PacketFace A (ceiling H) T (τ s) w (ε (s+1)) ν l
      (PacketLoss.law b (support (M+1))) b.β p₀ Z t)
    (h₁ : c.omitted s ∈ A) (h₂ : l.val = c.omitted (s+1))
    (hm : 0 < m) (hε : |ε s| = 1)
    (hx : x₀ (c.omitted s) 0 = 0) (hv : 0 ≤ ε s * v₀ (c.omitted s) 0)
    (hq : dist q (read₀ (Z 0)) ≤ J)
    (hr : ∀ j ∈ A, |byLabel (rate p₀) j - relative a R (M/4) ω j| ≤ J)
    (hd : ∀ j ∈ A, byLabel (Weights.Cluster.drag p₀) j ≤ J)
    (hz : ∀ j ∈ A, j ≠ c.omitted s → deviation x₀ v₀ h.y h.u j ≤ J)
    (ht : ∀ d ∈ Icc 0 T, |(read₀ (Z d)).1 - (read₀ (Z 0)).1| ≤ J)
    (he : sampleTrack (ceiling H) T m ν * J ≤ E) :
    PacketLoss.Alignment b o Z A t E := by
  have hs : m ≤ |v₀ (c.omitted s) 0 + h.u (c.omitted s) 0| := by
    rw [← one_mul |v₀ (c.omitted s) 0 + h.u (c.omitted s) 0|,← hε,← abs_mul]
    refine le_trans ?_ (le_abs_self _)
    rw [mul_add]
    exact h.speed.trans (le_add_of_nonneg_left hv)
  have ha := h.bound.ideal_active u.active.card
  have hal := sample_aligned u.active ha h.bound.beta.le
    (h.bound.upper.trans (Damping.Arcs.ceiling_ge (zero_le_one.trans h.bound.one)))
    (u.energy_reading 0) h.level h₁ hx h.position hm hs
    ((dist_comm ..).trans_le hq) hr hd hz (fun d hd' => by
      have hb := ht d hd'
      rw [← u.offset_reading d] at hb
      exact hb)
  have hy := h.crossing
  rw [← h₂] at hy
  obtain ⟨hstop,hfield,hpair⟩ := sample_compare u.active ha hal l.property u.hit hy
  refine ⟨hstop.trans he,?_,?_⟩
  · intro d hd hd'
    rw [← h.coeff d hd']
    exact (hfield d (Icc_subset_Icc_right u.hit.mem.2 hd)).trans he
  intro d hd hd' j hj
  have hb := hpair d (Icc_subset_Icc_right u.hit.mem.2 hd) j.val hj
  rw [byLabel_apply,byLabel_apply] at hb
  have hc := h.velocity d hd' j.val hj
  change |h.u j.val d| = |PacketLoss.padded o j.val d| at hc
  rw [← hc]
  exact (abs_abs_sub_abs_le_abs_sub _ _).trans ((le_amp_snd _ _).trans (hb.trans he))

end Kirchhoff.Unified.Stage.Restore.Clock.PacketPeriodic
