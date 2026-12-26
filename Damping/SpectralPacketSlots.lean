module

public import Damping.SpectralPacketPrefix
public import Unified.RetimingCapsPrefix
public import Unified.TrialModel

@[expose] public section

/-!
# Passive centres on both sides of the junction

At an old mark the slot is read through its own old occurrence,
even when its label is active there. A newly created backward slot
is passive up to the middle or lies outside the old support.
-/

noncomputable section
namespace Damping.Clusters.Certified

open Kirchhoff Kirchhoff.Cascade Kirchhoff.Cascade.Factors
open Kirchhoff.Weights.Coupled (Param factors)
open Kirchhoff.Unified Kirchhoff.Unified.Stage Kirchhoff.Unified.Stage.Restore
open Kirchhoff.Unified.Forecast.Packet (retainedPoint initial_point)
open MeasureTheory

variable {γ φ : ℝ → ℝ} {s : Certified γ φ} {p M K : ℕ} [NeZero p]
    {Ω V : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {U : V ≃ₗᵢ[ℝ] Lp ℝ 2 ν} {w : Ω → ℝ} {d : PacketScale s U w}

open Kirchhoff.Weights.Phase (width)
open Kirchhoff.Weights.Cluster (stage_parameter_scale)
open Filter Finset

variable {c : ClockBounds s} {b : BandBounds c} {μ B C : ℝ} {z : Param p}
    {u : Plan b μ K z} {e : ℕ → ℕ} {cl : Clock Bool p (M+1)}
    {x : PacketShot d c p M} {g : PacketScale.PastData d K M}

open Waits (cutoff)
open Cascade.EdgeTypes
open Weights.Inverse (Joined)
open Bootstrap (old prior)

namespace PacketShot

theorem Valid.prior_slot (h : x.Valid u B C e) (ht : Clock.Retiming x.cl cl.previous)
    (l : cl.Slot) (j : l.Local cl.N) (hs : l.index j < cl.center M) :
    ‖x.point (cl.slotLabel l) (l.index j)‖ ≤ cutoff (μ/4) cl.short (cl.slotLabel l).1 := by
  have hr : Clock.RetainedClock x.cl cl := ⟨Nat.le_succ M,ht.short,ht.long,ht.out⟩
  rw [x.slot_read hr l j hs.le]
  by_cases hi : l.markIndex < M
  · let l₀ : cl.previous.Slot := l.predecessor hi
    have hinner : l₀.inner = l.inner :=
      (cl.previous.slot_inner l₀).trans (cl.slot_inner l).symm
    obtain ⟨v,hv⟩ := l₀.index_surjective (show l.index j ≤ cl.previous.N from hs.le)
      (by rw [hinner]; exact l.index_mem j)
    have hread := cl.previous.read_passive (ht.preserves_matches h.matches_path) l₀ v
    rw [hv] at hread
    have hx : x.cl.Small (μ/4) x.path :=
      fun a i => (x.t.property.2.2.1.1 a i).trans (h.radius a i)
    rw [← ht.read h.matches_path]
    exact (congrArg norm hread).le.trans (ht.small hx l₀ v)
  cases hb : l.future with
  | true =>
    have hm : M ≤ l.edge.val+1 := by
      simp only [Passive.Slot.markIndex,hb,ite_true,not_lt] at hi
      exact hi
    have hinner : cl.center M ≤ l.inner := by
      rw [cl.slot_inner,hb]
      exact cl.strict.monotone hm
    exact False.elim (hs.not_ge (hinner.trans (cl.index_future l hb j)))
  | false =>
    have ha : cl.slotLabel l ∉ activeAt (cl.owner (l.index j)) := by
      intro hmem
      have h₀ := (mem_active_iff ..).mp hmem
      rw [(cl.slotLabel_intro l hb).2] at h₀
      have h₁ := cl.strict.lt_iff_lt.mp ((cl.owner_mem _).1.trans_lt hs)
      simp only [Passive.Slot.markIndex,hb,Bool.false_eq_true,ite_false] at hi
      exact hi (h₀.1.trans_lt h₁)
    by_cases hm : cl.slotLabel l ∈ support M
    · have hN : l.index j < x.cl.N := hs.trans_eq (hr.center le_rfl).symm
      rw [← hr.owner hN] at ha
      rw [← hr.short]
      exact h.passive _ hN ⟨_,hm⟩ ha
    rw [x.cl.read_off _ hm]
    simpa using (cutoff_pos (μ/4) cl.short (cl.slotLabel l).1).le

end PacketShot

namespace PacketScale.PastData

theorem predicted_slot (h : d.Model u M g.state)
    (hs : cl.short = s.trialS d.R) (hl : cl.long = s.trialH d.R)
    (ho : Allowed cl.short cl.long (width K) cl.out)
    (l : cl.Slot) (j : l.Local cl.N) (hj : cl.center M ≤ l.index j) :
    ‖g.Z cl l j‖ ≤ cutoff (μ/4) cl.short (cl.slotLabel l).1 ^ 3 := by
  rw [g.Z_new cl l j hj,retainedPoint]
  by_cases hi : cl.slotLabel l ∈ (d.forecast K M).old
  · have ht := Forecast.Start.index_after cl l j
    rw [hs,hl] at ho ht
    rw [ite_eq_left hi,hs]
    exact ((g.path cl (l.index j - cl.center M)).z (cl.slotLabel l) |>.norm_coe_le_norm
      (Weights.Cluster.centre d.points d.radius (cl.slotLabel l))).trans
      (h.prediction.sup (mem_Icc.mpr (ho M)) ht hi)
  rw [ite_eq_right hi,norm_zero]
  exact pow_nonneg (cutoff_pos ..).le _

theorem slot_size (h : d.Model u M g.state) (hw : d.AtPlan u B C)
    (hs : cl.short = s.trialS d.R) (hl : cl.long = s.trialH d.R)
    (ho : Allowed cl.short cl.long (width K) cl.out)
    (hp : ∀ l : cl.Slot, ∀ j : l.Local cl.N, l.index j < cl.center M →
      ‖g.X (cl.slotLabel l) (l.index j)‖ ≤ cutoff (μ/4) cl.short (cl.slotLabel l).1)
    (l : cl.Slot) (j : l.Local cl.N) :
    ‖g.Z cl l j‖ ≤ cutoff (μ/4) cl.short (cl.slotLabel l).1 := by
  rcases lt_or_ge (l.index j) (cl.center M) with hj|hj
  · rw [g.Z_old cl l j hj]
    exact hp l j hj
  refine (predicted_slot h hs hl ho l j hj).trans ?_
  have hε := (cutoff_pos (μ/4) cl.short (cl.slotLabel l).1).le
  have h1 := cutoff_le_one hw.budget.ready.toSchedule hw.budget.ready.alpha (cl.slotLabel l).1
  rw [hs] at hε ⊢
  rw [pow_succ,sq]
  exact (mul_le_of_le_one_right (mul_nonneg hε hε) h1).trans (mul_le_of_le_one_right hε h1)

theorem center_anchor (g : PastData d K M) (cl : Clock Bool p (M+1)) (z : Param p)
    (l : cl.Slot) (hl : (cl.slotLabel l).1 + K + 3 ≤ M/4) :
    l.active (g.Y cl z) = g.Z cl l (l.bound cl.N) := by
  obtain ⟨he,hi⟩ := Forecast.Start.old_anchor cl l hl
  change g.Y cl z l.edge l.time l.pair = _
  rw [g.Y_old cl z l.edge (by omega),g.Z_old cl l _ (by rw [l.index_bound]; exact hi),
    l.index_bound]
  exact cl.prefix_anchor g.X l

theorem prior_joined (g : PastData d K M) (cl : Clock Bool p (M+1)) (z : Param p) :
    Joined (prior cl.kindAt cl.short cl.long cl.out) I
      (old (kind := cl.kindAt) (S₀ := cl.short) (H₀ := cl.long) (p := cl.out)
        (g.Y cl z)) := by
  intro j k hj
  have he (i : Fin M) : g.Y cl z i.castSucc = cl.prefixValues g.X i.castSucc := by
    funext u a
    exact g.Y_old cl z i.castSucc i.isLt u a
  simp only [old,he]
  exact cl.prefix_joined g.X j.castSucc k.castSucc hj

end PacketScale.PastData
end Damping.Clusters.Certified
