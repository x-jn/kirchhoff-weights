module

public import Weights.ClusterForecastInitial
public import Unified.PacketArcTrial
public import Unified.PacketLossInputs

@[expose] public section

/-!
# The flight and its neighboring steps

No proximity of marks is needed on this short part. We use the
two uniform compact bounds and the length of the common window.
-/

noncomputable section
namespace Kirchhoff.Unified.Stage

open Cascade Set Weights.Cluster
open Damping.Arcs (factor le_amp_snd)
open Arc (PacketFace)
open Restore (support)

variable {M : ℕ} {w H T U V F E τ σ m : ℝ}
    {D : Label → Param} {r : Label → ℝ} {b : Forecast.Packet.Scale D r}
    {Z : ℝ → PacketLoss.Field D r (support (M+1))}
    {p : PacketLoss.Field D r (support (M+1))}
    {A : Finset Label} {l : A} {t : ℝ} {o : Forecast.Orbit Label}

theorem PacketLoss.Alignment.uniform
    (u : PacketFace A H T τ w σ m l (PacketLoss.law b (support (M+1))) b.β p Z t)
    (h : o.Regular F) (hT : T ≤ V) (hF : F ≤ V)
    (hH : H ≤ U) (hU : F ≤ U) (hvel : factor H T * H ≤ U) (hv : F ≤ U^2)
    (ht : 2*V ≤ E) (he : 2*U ≤ E) :
    PacketLoss.Alignment b o Z A t E := by
  have h₁ : 0 ≤ U := u.active.control.pos.le.trans hH
  have h₂ := u.hit.mem
  refine ⟨(abs_sub _ _).trans ?_,?_,?_⟩
  · rw [abs_of_nonneg h₂.1,abs_of_nonneg h.control.time]
    exact (add_le_add (h₂.2.trans hT) (h.time.2.trans hF)).trans
      ((two_mul V).symm.trans_le ht)
  · intro d hd hd'
    refine (abs_sub _ _).trans ((add_le_add ?_ ?_).trans ((two_mul U).symm.trans_le he))
    · exact (u.active.control.abs (Icc_subset_Icc_right h₂.2 hd)).trans hH
    exact (h.control.abs hd').trans hU
  intro d hd hd' j hj
  have hb := u.active.amp_le hj (Icc_subset_Icc_right h₂.2 hd)
  rw [byLabel_apply,byLabel_apply] at hb
  refine (abs_sub _ _).trans ?_
  rw [abs_abs,abs_abs]
  exact (add_le_add ((le_amp_snd _ _).trans (hb.trans hvel))
    (PacketLoss.padded_le o h h₁ hv hd' j.val)).trans ((two_mul U).symm.trans_le he)

namespace Restore.Clock.PacketSystem

variable {S : Type} {n : ℕ} [NeZero n] {c : Clock S n (M+1)}
    {g : c.PacketSystem (fun j => D j.val) (fun j => r j.val) (fun j => b.ν j.val)}
    {z : c.Path} {k : ℕ → Forecast.Packet.Slice D r (support (M+1)) → ℝ} {i : ℕ}

theorem field_alignment (hb : g.β = b.β)
    (h : PacketLoss.Alignment b o (g.arc z k i) A (g.phaseTime z k i) E) :
    |g.phaseTime z k i - o.duration| ≤ E ∧
      ∀ d ∈ Icc 0 (g.phaseTime z k i), d ∈ Icc 0 o.duration →
        |g.phaseField z k i d - o.coeff d| ≤ E := by
  refine ⟨h.length,?_⟩
  intro d hd hd'
  have ht := Icc_subset_Icc_right (g.phaseTime_mem z k i).2 hd
  have hf := h.field d hd hd'
  rw [← hb] at hf
  rw [phaseField,Candidate.extended,Damping.Arcs.extend_eq _ ht]
  exact hf

end Restore.Clock.PacketSystem
end Kirchhoff.Unified.Stage
