module

public import Kirchhoff.Gevrey.Joint
public import Kirchhoff.Gevrey.JointTerminalLinear
public import Kirchhoff.Gevrey.StationaryOrbitData

@[expose] public section

/-!
# The artificial terminal condition in the common prefix

One extra return exists beyond the last common node in both original
tables. The active increments there are bounded by stationarity. Combining
the mismatch estimate for that return with the uniform inverse bound for
its displacement controls the terminal difference in the full chart.
-/
noncomputable section

namespace Kirchhoff.Gevrey.Joint

open Cascade Trial Filter
open EdgeTypes (S I kind kind_card)
open OrbitTaylor (read Near)
open Stationary (activeCost activeCost_bound)

variable {B : Box} {K : ℕ} {p : Pattern B K} {d : ℝ}

private theorem read_move (o : Orbit p) {s t : Node o.N o.w}
    (h : Step s t) (hc : chart s = chart t)
    (k : EdgeTypes.K p.p Bool) (hs : Fintype.card (S k) = slotCount (edge s))
    (ht : Fintype.card (S k) = slotCount (edge t)) :
    ‖read o t k ht - read o s k hs‖ ≤ activeCost o s t := by
  refine (pi_norm_le_iff_of_nonneg (Stationary.activeCost_nonneg o s t)).mpr ?_
  intro j
  change ‖o.x t (profileSlot t (I k) ht j) - o.x s (profileSlot s (I k) hs j)‖ ≤ _
  rw [← h.profileSlot_eq hc (I k) hs ht]
  exact activeCost_bound o s t _ (profileSlot_active (I k) hs j)

private theorem read_core (o : Orbit p) (s : Node o.N o.w)
    (k : EdgeTypes.K p.p Bool) (hs : Fintype.card (S k) = slotCount (edge s)) :
    read o s k hs (I k) = o.x s (Active.core s) := by
  change o.x s (profileSlot s (I k) hs (I k)) = _
  exact congrArg (o.x s) (Subtype.ext (profileSlot_internal (I k) hs))

private theorem final_time {m b L N : ℕ} {v w : ℕ → ℕ} (P : Aligned.Plan m b L N w v)
    {s : Node L w} (h : Aligned.Final s) :
    (Wiring.time (P.embed s)).val = (w (4 * L) : ℤ) + 1 := by
  rw [Wiring.index_time, P.final_pos h, P.edge_embed]
  omega

private theorem final_gen (z : Joint p) {s : Node z.L z.w} (hs : Aligned.Final s) :
    gen s = z.m / 4 := by
  have h := hs.1
  have h' : z.L = z.m / 4 + 1 := z.P.size
  unfold gen
  omega

private theorem large_final (p : Pattern B K) :
    Tendsto (fun z : Joint p => (z.w (4 * z.L) : ℤ) + 1) (large p) atTop := by
  apply tendsto_atTop.mpr
  intro n
  filter_upwards [(tendsto_J p).eventually (eventually_ge_atTop (2 * n.natAbs))]
    with z hz
  have hl : z.J ^ 2 ≤ B.base z.J (4 * z.L) := by
    have h := Scale.H_sq_le B.ha B.hshift B.hratio z.J (4 * z.L / 4)
    rw [← Scale.cast_base] at h
    exact_mod_cast h
  have hw := z.hw (4*z.L)
  have hh := (Nat.le_self_pow (by decide : 2 ≠ 0) z.J).trans hl
  omega

/-- The comparison cost at the artificial final node is bounded by a
fixed multiple of the scale in the tested generation, plus an arbitrarily
small multiple of the norm of the common difference. -/
theorem eventually_final (p : Pattern B K) (hC : Stationary.Central p)
    (ht : ∃ C : ℝ, 0 < C ∧ ∀ δ : ℝ, 0 < δ → ∃ n : ℕ, 0 < n ∧
      ∀ᶠ J : ℕ in atTop, OrbitTaylor.Control p C δ n J)
    (hd : 0 < d) :
    ∃ M : ℝ, 0 < M ∧ ∀ᶠ z in large p, ∀ D : ℝ, z.Bound D →
      ∀ s, Aligned.Final s →
        ‖z.left s (Active.core s) - z.right s (Active.core s)‖ ≤
          M * B.tol z.J (z.m / 4) + d * D := by
  obtain ⟨C,hc,hdisp⟩ := eventually_displacement p
  obtain ⟨M,hM,hm⟩ := hC
  obtain ⟨A,_,ha⟩ := ht
  obtain ⟨n,_,hn⟩ := ha (d/C) (div_pos hd hc)
  refine ⟨2*C*M+1, by positivity, ?_⟩
  filter_upwards [(large_final p).eventually hdisp, (tendsto_x p).eventually hm,
    (tendsto_y p).eventually hm, (tendsto_J p).eventually hn]
    with z hlin hx hy hh D hD s hs
  obtain ⟨u,hu,hcu,_,_⟩ := z.P.final_next hs
  obtain ⟨v,hv,hcv,_,_⟩ := z.Q.final_next hs
  have hcx := (z.P.final_chart hs).trans hcu.symm
  have hcy := (z.Q.final_chart hs).trans hcv.symm
  have h₁ := hx _ _ hu hcx (z.P.final_central hs)
  have h₂ := hy _ _ hv hcy (z.Q.final_central hs)
  rw [z.hx, z.P.gen_embed, final_gen z hs] at h₁
  rw [z.hy, z.Q.gen_embed, final_gen z hs] at h₂
  let k := kind p.p p.tag (z.P.embed s).1
  let i := (z.w (4 * z.L) : ℤ) + 1
  have h₃ : Fintype.card (S k) = slotCount (edge (z.P.embed s)) :=
    kind_card p.p p.tag (z.P.embed s).1
  have h₄ : Fintype.card (S k) = slotCount (edge u) :=
    h₃.trans (congrArg slotCount hu.1)
  have h₅ : Fintype.card (S k) = slotCount (edge (z.Q.embed s)) := h₃
  have h₆ : Fintype.card (S k) = slotCount (edge v) :=
    h₅.trans (congrArg slotCount hv.1)
  have hstep := hh z.x z.y z.hx z.hy z.hR _ _ _ _ hu hv rfl
    ((z.P.final_chart hs).trans (z.Q.final_chart hs).symm) (hcu.trans hcv.symm)
    k i rfl (Or.inl (final_time z.P hs)) (Or.inl (final_time z.Q hs))
    h₃ h₄ h₅ h₆ D hD.nonneg (hD.active s) (hD.passive s)
  have hdiff := terminal_displacement hc (hlin k)
    ((read_move z.x hu hcx k h₃ h₄).trans h₁)
    ((read_move z.y hv hcy k h₅ h₆).trans h₂) hstep.step
  have hpair := (norm_le_pi_norm
    (read z.x (z.P.embed s) k h₃ - read z.y (z.Q.embed s) k h₅) (I k)).trans hdiff
  rw [Pi.sub_apply, read_core, read_core] at hpair
  rw [left, right, ActiveInverse.pull, ActiveInverse.pull, ActiveInverse.pull_core,
    ActiveInverse.pull_core]
  exact hpair.trans (add_le_add
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
      (Scale.tol_pos B.ha₀ _ _).le) le_rfl)

end Kirchhoff.Gevrey.Joint

#print axioms Kirchhoff.Gevrey.Joint.eventually_final
#print axioms Kirchhoff.Gevrey.Joint.eventually_displacement
