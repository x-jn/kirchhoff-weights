module

public import Unified.PacketInverseRecord
public import Unified.ForecastCenterBounds

@[expose] public section

/-!
# Reading both old line conditions on the appended packet box

All common passive nodes are read from the preceding solution through
its terminal section. The appended model need not agree with that
solution at any later node.
-/

noncomputable section
namespace Kirchhoff.Unified.Stage.Restore.Clock.PacketSystem

open Cascade Cascade.Directions Cascade.EdgeTypes Cascade.PassiveRoute
open Cascade.Trial.Active (Periods)
open Weights.Inverse Weights.Phase
open Damping.Transfer.Modal (Trace)
open Finset

variable {σ : Type} {p M K : ℕ} [NeZero p] {c : Clock σ p (M+1)}
    {q : Passive.Constants} {a R α μ θ : ℝ} {V : ℕ → ℝ}
    {e e' : ℕ → ℕ} {route : HalfStay.Route}
    {P Q : Periods (S (p := p) (σ := σ))}
    {A U : Label → ℕ → Op} {F G : Trace Label}
    {X Y : c.State} {Z : c.SideValues}

section Previous

variable {z : c.previous.Path} {X₀ : c.previous.State}

theorem Record.equations
    (u : Record c.previous q a R α μ e K route θ P Q X₀ z G U)
    (he : c.out = Weights.Phase.outgoing c.short c.long e)
    (hβ : F.base = G.base) (hγ : F.friction = G.friction) (hω : F.frequency = G.frequency)
    (hy : (fun j : Fin M => Y j.castSucc) = z.1)
    (i : c.Slot) (hi : (c.slotLabel i).1+K+3 ≤ M/4)
    (hz : ∀ v : i.Local c.N, i.index v ≤ c.center M →
      Z i v = c.previous.read (i.index v) (c.slotLabel i) z) :
    c.OldEquations a R e K F G U i (i.vector P Q) (i.active Y) (Z i) := by
  obtain ⟨ha,hj⟩ := Forecast.Start.old_anchor c i hi
  have hm : i.markIndex < M := by
    unfold Passive.Slot.markIndex
    split <;> omega
  let d : c.previous.Slot := i.predecessor hm
  have hs : d.inner = i.inner := (c.previous.slot_inner d).trans (c.slot_inner i).symm
  have hact : i.active Y = d.active z.1 := by
    rw [← hy]
    rfl
  have hread : c.previous.read i.inner (c.slotLabel i) z = i.active Y := by
    have h' := c.previous.read_passive u.matches_path d (d.bound c.previous.N)
    rw [d.index_bound,hs,← u.matches_path.2 d,← hact] at h'
    exact h'
  have hmodel (j : ℕ) (hj' : j ≤ c.center M)
      (hj₁ : if i.future then i.inner ≤ j else j ≤ i.inner) :
      i.model (Z i) j = asPair.symm (c.previous.read j (c.slotLabel i) z) := by
    obtain ⟨v,rfl⟩ := i.index_surjective (hj'.trans (c.strict.monotone (Nat.le_succ M))) hj₁
    rw [Passive.Slot.model,i.localTime_index,hz v hj']
  have hx := d.line_mem u.lines
  unfold OldEquations
  dsimp only
  rw [hβ,hγ,hω]
  refine ⟨(hmodel _ hj.le (by split <;> exact le_rfl)).trans (congrArg asPair.symm hread),?_⟩
  cases hb : i.future with
  | false =>
    have hd : d.future = false := hb
    have hstop : d.inner = pastStop c.previous.short c.previous.long e
         (c.previous.slotLabel d) := hs.trans (c.past_inner_eq he i hb)
    rw [c.previous.bandProducts_past e K _ d hd,pastProduct,← hstop,hs,← hact] at hx
    simp only [hb, Bool.false_eq_true,ite_false] at hmodel ⊢
    refine ⟨hx, fun j hj' => ?_⟩
    rw [hmodel _ (Nat.le_trans hj' hj.le) hj', hmodel _ (hj'.trans hj).le hj'.le]
    exact u.recurrence d j (hj'.trans hj) (by simp [hd,hs,hj'])
  | true =>
    have hd : d.future = true := hb
    have hstart : d.inner = futureStart c.previous.short c.previous.long e
         (c.previous.slotLabel d) := hs.trans (c.future_inner_eq he i hb)
    rw [c.previous.bandProducts_future e K _ d hd,futureProduct,← hstart,hs,← hact] at hx
    simp only [hb,ite_true] at hmodel ⊢
    refine ⟨hx, fun j hj' => ?_⟩
    obtain ⟨hj₀,hj₁⟩ := mem_Ico.mp hj'
    rw [hmodel _ hj₁ (Nat.le_succ_of_le hj₀), hmodel _ hj₁.le hj₀]
    exact u.recurrence d j hj₁ (by simp [hd,hs,hj₀])

end Previous

variable {c₀ : Clock σ p M} {z₀ : c₀.Path} {X₀ : c₀.State}

theorem Record.prefixes (u : Record c₀ q a R α μ e' K route θ P Q X₀ z₀ G U)
    (h : Retiming c₀ c.previous) (he' : ∀ j < M, e' j = e j) (hK : 2 ≤ K)
    (hr : PassiveRoute.Prepared route K) (hrate : PreparationRate route μ) (hμ : 0 ≤ μ)
    (he : c.out = Weights.Phase.outgoing c.short c.long e)
    (hβ : F.base = G.base) (hγ : F.friction = G.friction) (hω : F.frequency = G.frequency)
    (hy : (fun j : Fin M => Y j.castSucc) = (h.path z₀).1)
    (hx : (fun j : Fin M => X j.castSucc) = h.reindexState X₀)
    (hz : ∀ i : c.Slot, (c.slotLabel i).1+K+3 ≤ M/4 → ∀ v : i.Local c.N, i.index v ≤ c.center M →
      Z i v = c₀.read (i.index v) (c.slotLabel i) z₀)
    (ht : c.PacketChanges q a R α V K F G A U) :
    PassivePrefix c q a R α μ V e K route P Q Y Z F A ∧
    PrefixLines c q a R α μ V e K route θ P Q Y X A := by
  have w := u.retime h he' hK hr hrate hμ
  constructor
  · intro _
    refine ⟨G,U,w.data,ht,?_⟩
    intro i hi
    apply w.equations (c := c) he hβ hγ hω hy i hi
    intro v hv
    rw [h.read u.matches_path]
    exact hz i hi v hv
  · intro _
    refine ⟨U,w.bands,w.det,?_,ht.common e⟩
    rw [hx,hy]
    exact w.lines

theorem initial_prefixes (hm : M = 0) :
    PassivePrefix c q a R α μ V e K route P Q Y Z F A ∧
    PrefixLines c q a R α μ V e K route θ P Q Y X A := by
  constructor <;> intro h <;> omega

end Kirchhoff.Unified.Stage.Restore.Clock.PacketSystem
