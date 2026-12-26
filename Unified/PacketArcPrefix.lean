module

public import Unified.PacketArcTrial
public import Damping.SpectralOldReading

@[expose] public section

/-!
# Old physical observations in the enlarged clock

The absolute time stamp on a retained edge does not change. In
particular, the two active observations can be read on the old
solution using the labels and axes of the enlarged clock itself.
-/

noncomputable section
namespace Kirchhoff.Unified.Stage.Restore.Clock.PacketSystem

open MeasureTheory Set Cascade Weights.Cluster Arc
open scoped Classical

variable {σ σ₀ : Type} {p p₀ M N : ℕ} [NeZero p] [NeZero p₀]
    {c : Clock σ p N} {c₀ : Clock σ₀ p₀ M}
    {D : support M → Param} {r : support M → ℝ}
    {ν : ∀ j, Measure (Band (D j) (r j))} [∀ j, IsProbabilityMeasure (ν j)]
    (g : c₀.PacketSystem D r ν) (z : c₀.Path) (κ : ℕ → Packets D r → ℝ)
    {e : Fin N} {i j : c.Time e} {X : c.State} {H τ u m σ' ρ : ℝ}

local notation "n₀" => c.stamp e i

theorem prefix_chart
    (hi : n₀ < c₀.N)
    (hx : (c.inputAxis e i).val = (c₀.marked g.start n₀).val)
    (hX : ∀ k, X e i k = g.pointAt z κ (c.label e i k) n₀)
    (hA : activeAt e.val ⊆ support M) :
    ChartAt (c₀.marked g.start n₀) (c.inputAxis e i) (labelIndex hA)
      ((c₀.packetPath z κ).base n₀) (ActiveSlots.pad (c.retainActive e i) (X e i)) := by
  refine ⟨c₀.packetPath_zero g.start z κ hi.le,?_⟩
  intro k hk
  obtain ⟨l,rfl⟩ := c.retain_active_onto e i hk
  rw [ActiveSlots.pad_apply,hX]
  have hn : c.label e i l ≠ c₀.omitted n₀ := by
    rw [← c₀.marked_val g.start hi.le,← hx]
    exact c.label_ne_low e i l
  rw [g.pointAt_other _ _ hi.le hn]
  rfl

theorem prefix_reads
    (ha : (c₀.packetPath z κ).Agreement g.elastic g.damping g.time (c₀.marked g.start) g.θ c₀.N)
    (hi : n₀ < c₀.N)
    (hj : j.val = i.val + 1)
    (hX : ∀ k, X e j k = g.pointAt z κ (c.label e j k) (c.stamp e j))
    (b : PacketFace (activeAt e.val) H g.T τ u σ' m (c.inputAxis e j)
      ν g.β (Weights.Cluster.phase D r ρ) (g.arc z κ n₀) (g.phaseTime z κ n₀)) :
    X e j = b.signal.reads (c.retainActive e j) := by
  have ht : g.arc z κ n₀ (g.phaseTime z κ n₀) = g.arc z κ (n₀+1) 0 := ha.joins _ hi
  funext k
  rw [hX,c.stamp_succ e hj,b.reads,ht,g.initialPoint]
  exact g.pointAt_mem z κ (labelIndex b.included (c.retainActive e j k)) _

theorem active_at_stamp (e : Fin N) {i j : c.Time e} (hj : j.val = i.val + 1) :
    c.owner (c.stamp e i) = e.val :=
  c.owner_eq (c.stamp_mem e i).1 ((c.stamp_succ e hj).symm.trans_le (c.stamp_mem e j).2)

theorem active_set_at_stamp (e : Fin N) {i j : c.Time e} (hj : j.val = i.val + 1) :
    activeSet c (c.stamp e i) = retained N (activeAt e.val) := by
  ext k
  rw [mem_activeSet,mem_retained,active_at_stamp e hj]

variable {g} {J : Type*} [TopologicalSpace J] {z : J → c₀.Path}
    {κ : J → ℕ → Packets D r → ℝ} {B C : ℝ}
    {L : ℕ → support M → ℝ} {τ₀ u₀ m₀ : ℕ → ℝ}

theorem Trials.prefix_face
    (q : g.Trials z κ L H B C) (stop : g.Stops z τ₀ u₀ m₀ κ)
    (x : J) (hi : n₀ < c₀.N)
    (hx : (c.inputAxis e i).val = (c₀.marked g.start n₀).val)
    (hy : (c.inputAxis e j).val = (c₀.marked g.start (n₀+1)).val)
    (hs : τ₀ n₀ = τ) (ho : g.θ (n₀+1) = σ') (hr : g.ρ n₀ = ρ)
    (hA : activeAt e.val ⊆ support M)
    (hH : 2 ≤ H) (hρ : |ρ| ≤ 1)
    (hp : ∀ k ∈ activeAt e.val, |g.labelRate n₀ k| ≤ H)
    (hd : ∀ k ∈ activeAt e.val, g.labelDrag n₀ k ∈ Icc 0 H) :
    PacketFace (activeAt e.val) (Damping.Arcs.ceiling H) g.T τ (u₀ n₀) σ' (m₀ n₀)
      (c.inputAxis e j) ν g.β (Weights.Cluster.phase D r ρ) (g.arc (z x) (κ x) n₀)
      (g.phaseTime (z x) (κ x) n₀) := by
  rw [← hr] at hρ ⊢
  have hl := (c.inputAxis e i).property
  rw [hx] at hl
  have hc : (activeAt e.val).card ≤ 3 := by rw [active_card]; split <;> decide
  have hm := q.reserve x _ hi
  have ha := (g.envelope (q.window x) hi (q.sign _ hi.le) (δ := 0)
    (by simpa using hm) (q.inside x _ hi.le) hH hA hc hl hρ hp hd
    (ε := fun k => tolerance (r k) + ‖c₀.read n₀ k.val (z x)‖)
    (fun k _ => le_add_of_nonneg_left (tolerance_pos _).le)
    (fun _ => le_add_of_nonneg_right (norm_nonneg _))).1
  refine ⟨hA,g.curve_solves (z x) n₀ (g.error (z x) (κ x) n₀),ha,?_,?_⟩
  · rw [hy,← hs,← ho,byLabel_apply,byLabel_apply,byLabel_apply]
    exact q.hit stop x hi
  intro j hj
  let k : support M := ⟨j,hA hj⟩
  change 0 < byLabel (rate (Weights.Cluster.phase D r (g.ρ n₀))) k.val
  rw [byLabel_apply]
  exact mul_pos (q.frequency k) ((q.scale x).unit _ hi)

end Kirchhoff.Unified.Stage.Restore.Clock.PacketSystem
