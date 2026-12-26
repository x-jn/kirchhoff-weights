module

public import Unified.PacketInverseCaps
public import Unified.PacketInverseEnds
public import Unified.PacketInverseRetiming
public import Unified.RetimingLines
public import Unified.RetimingSlot

@[expose] public section

/-!
# Information inherited from the previous packet fixed point

All quantities are defined on the preceding finite set of coordinates.
A different number of returns starting at the final mark leaves every
equation in this record unchanged.
-/

noncomputable section
namespace Kirchhoff.Unified.Stage.Restore.Clock.PacketSystem

open MeasureTheory Cascade Cascade.Directions Cascade.EdgeTypes Weights.Phase
open Cascade.PassiveRoute
open Cascade.Trial.Active (Periods)
open Weights.Cluster (Band Param Packets)
open Weights.Inverse
open Damping.Transfer.Modal (Trace)

variable {σ : Type} {p M K : ℕ} [NeZero p] {c c' : Clock σ p M}
    {q : Passive.Constants} {a R α μ β θ : ℝ}
    {e e' : ℕ → ℕ} {route : HalfStay.Route}
    {P Q : Periods (S (p := p) (σ := σ))}
    {D : support M → Param} {r : support M → ℝ}
    {ν : ∀ j, Measure (Band (D j) (r j))} [∀ j, IsProbabilityMeasure (ν j)]
    {g : c.PacketSystem D r ν} {ω : Label → ℝ} {γ : ℝ → ℝ}
    {A : Label → ℕ → Op} {G : Trace Label} {z : c.Path} {X : c.State}

/-- Uniformly prepared products and the centre recurrence on every
passive interval of the preceding path. -/
structure Record (c : Clock σ p M) (q : Passive.Constants) (a R α μ : ℝ)
    (e : ℕ → ℕ) (K : ℕ) (route : HalfStay.Route) (θ : ℝ)
    (P Q : Periods (S (p := p) (σ := σ))) (X : c.State) (z : c.Path)
    (G : Trace Label) (A : Label → ℕ → Op) : Prop where
  bands : PreparedBands route c.short c.long e K M A q.B q.c θ μ
  data : Passive.PacketData q α μ c.short c.long e K M A G.duration route
  det : ∀ i ∈ support M, ∀ j, (A i j).det = 1
  matches_path : c.Matches z
  lines : OnLines c.m I P Q (c.bandProducts e K A) X z.1
  recurrence : ∀ i : c.Slot, ∀ j < c.N,
    (if i.future then i.inner ≤ j else j < i.inner) →
    asPair.symm (c.read (j+1) (c.slotLabel i) z) =
      Passive.physical (A (c.slotLabel i))
        (Stage.exponent a R G.base (G.friction (G.frequency (c.slotLabel i)))
          c.short c.long c.out G.duration) j
        (asPair.symm (c.read j (c.slotLabel i) z))

theorem record_of_solves {b : c.Box} {Y : b.box → c.State}
    {stop : b.box → ℕ → Packets D r → ℝ} {t : b.box}
    (hcentre : g.Centre β γ ω t.val (stop t) a R)
    (hband : PreparedBands route c.short c.long e K M
      (g.external a R β γ ω t.val (stop t)) q.B q.c θ μ)
    (ht : Passive.PacketData q α μ c.short c.long e K M
      (g.external a R β γ ω t.val (stop t)) (g.phaseTime t.val (stop t)) route)
    (hs : b.Solves P Q (fun y => c.report (g.response y.val (stop y))) Y
      (fun y => c.bandProducts e K (g.matrix y.val (stop y)))
      (fun y => g.transfer y.val (stop y)) (fun y => g.exponent y.val (stop y))
      (fun y => g.cost y.val (stop y)) t) :
    Record c q a R α μ e K route θ P Q (Y t) t.val
      (g.phaseTrace β γ ω t.val (stop t)) (g.external a R β γ ω t.val (stop t)) := by
  obtain ⟨_,hj,hl,ha,_,hp,_⟩ := hs
  have hm : c.Matches t.val := ⟨hj,ha⟩
  refine ⟨hband,ht,fun i _ => g.external_det a R β γ ω _ _ i,hm,?_,?_⟩
  · rw [bandProducts_matrix hcentre.table]
    exact hl
  · intro i j hj' hj₂
    obtain ⟨u,hu⟩ := i.index_surjective hj'.le
      (by cases hf : i.future <;> simp [hf] at hj₂ ⊢ <;> omega)
    obtain ⟨v,hv⟩ := i.index_surjective (show j+1 ≤ c.N from hj')
      (by cases hf : i.future <;> simp [hf] at hj₂ ⊢ <;> omega)
    have h₀ := c.read_passive hm i u
    have h₁ := c.read_passive hm i v
    have h₂ := hp i u v (by omega)
    rw [hu] at h₀
    rw [hv] at h₁
    dsimp only at h₂
    rw [hu, hcentre.loss] at h₂
    rw [h₀,h₁,h₂,ContinuousLinearEquiv.symm_apply_apply,
      hcentre.table _ (c.slotLabel_mem i),g.matrix_slot]
    rfl

omit [NeZero p] in
private theorem move_lines {L L' : Cascade.UniformInverse.Layout (EdgeTypes.K p σ) (Fin M)}
    {A : Bands L S} {A' : Bands L' S} {Y Z : L.States S} {Y' Z' : L'.States S}
    (hm : L' = L) (ha : HEq A' A) (hy : HEq Y' Y) (hz : HEq Z' Z)
    (hl : OnLines L I P Q A Y Z) :
    OnLines L' I P Q A' Y' Z' := by
  subst L'
  obtain rfl := eq_of_heq ha
  obtain rfl := eq_of_heq hy
  obtain rfl := eq_of_heq hz
  exact hl

theorem Record.retime (u : Record c q a R α μ e K route θ P Q X z G A)
    (h : Retiming c c') (he : ∀ j < M, e j = e' j) (hK : 2 ≤ K)
    (hr : PassiveRoute.Prepared route K) (hrate : PreparationRate route μ) (hμ : 0 ≤ μ) :
    Record c' q a R α μ e' K route θ P Q (h.reindexState X) (h.path z) G A := by
  refine ⟨?_,?_,u.det,h.preserves_matches u.matches_path,?_,?_⟩
  · rw [← h.short,← h.long]
    exact Retiming.preparedBands he (by omega) u.bands
  · rw [← h.short,← h.long]
    exact u.data.retime u.bands he hK hr hrate hμ
  · exact move_lines h.m (heq_of_eq (h.bandProducts he K A))
      (h.reindexState_heq X) (h.active z) u.lines
  · intro i j hj hi
    obtain ⟨b,rfl⟩ := h.slot_surjective i
    rw [h.slot_future,h.slot_inner] at hi
    rw [h.N] at hj
    rw [h.slotLabel,h.read u.matches_path,h.read u.matches_path,Passive.physical,
      Stage.exponent,Stage.damping,h.generation hj.le]
    exact u.recurrence b j hj hi

end Kirchhoff.Unified.Stage.Restore.Clock.PacketSystem
