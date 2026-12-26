module

public import Unified.RestoreChain
public import Unified.RestoreRoles
public import Unified.StagePassiveBox
public import Weights.PhaseRates

@[expose] public section

/-!
# Initial data of the recovered chain

The long expanding block is used on every nonempty past. The first
G label uses the outgoing half at mark zero. The first positive F
label has no past and is deliberately excluded from this estimate.
-/

noncomputable section
namespace Kirchhoff.Unified.Stage.Restore.Clock

open Cascade Cascade.EdgeTypes Cascade.Directions
open Cascade.Trial.Active (Periods)
open Weights.Phase (pastStart pastStop pastLength magnitude shift travel)
open Real

variable {σ : Type} {p M K W : ℕ} [NeZero p] (c : Clock σ p M)
    {q : Passive.Constants} {a R α μ : ℝ} {U : ℕ → ℝ}

def Prepared (μ : ℝ) (z : c.Path) : Prop :=
  ∀ b : c.Slot, b.future = false → c.slotLabel b ≠ (1,Letter.F) →
    ∀ u : b.Local c.N, b.index u = 0 →
      ‖z.2.1 b u‖ ≤ 2 * exp (-μ * c.long ((c.slotLabel b).1-1))

/-- This records the data on the actual oriented band. In particular
the scalar divisor sequence is the magnitude of the signed roots in
chronological order. No estimate on the initial data is assumed. -/
def TrackedPast (q : Passive.Constants) (a R α μ : ℝ) (U : ℕ → ℝ) (K W : ℕ)
    (route : HalfStay.Route) (P Q : Periods (S (p := p) (σ := σ)))
    (T : Weights.Inverse.Bands c.m S) (F : c.Slot → ℕ → Op) (d : c.Slot → ℕ → ℝ) : Prop :=
  ∀ b : c.Slot, b.future = false → c.slotLabel b ≠ (1,Letter.F) →
    let l := c.slotLabel b
    ∃ (e : ℕ → ℕ) (D g : ℕ → ℝ) (β γ : ℝ),
      let s := pastStart c.short c.long e K l
      Weights.Phase.outgoing c.short c.long e = c.out ∧
      Passive.LabelClock a R α β γ U c.short c.long c.out K W l.1 q.d ∧
      d b = Stage.exponent a R β γ c.short c.long c.out D ∧
      b.product T = travel (F b) s b.inner ∧
      Passive.PastData (F b) D (magnitude (shift g s)) (b.vector P Q)
        s b.inner q.A q.B q.c q.d μ α (c.long (l.1-1)) ∧
      (∀ j, 1 ≤ |g j|) ∧ Weights.Phase.Tracks route l μ c.short c.long e g s b.inner

variable {c} {P Q : Periods (S (p := p) (σ := σ))}
    {route : HalfStay.Route} {B : c.Box} {G X : B.box → c.State}
    {T : B.box → Weights.Inverse.Bands c.m S}
    {F : B.box → c.Slot → ℕ → Op} {d : B.box → c.Slot → ℕ → ℝ}
    {loss : B.box → ℕ → ℝ} {t : B.box}

theorem prepared_of_solves (hf : B.Solves P Q G X T F d loss t)
    (u : Passive.Uniform q a R α μ U c.short c.long K W)
    (hK : 2 ≤ K) (hS : ∀ i, c.short (i+1) ≤ 2*c.short i)
    (hl : ∀ k j, Cascade.MarkedFrames.Block (P k j))
    (hr : ∀ k j, Cascade.MarkedFrames.Block (Q k j))
    (hsmall : c.Small α t.val) (hroute : Weights.Phase.PreparationRate route μ)
    (ht : c.TrackedPast q a R α μ U K W route P Q (T t) (F t) (d t)) :
    c.Prepared μ t.val := by
  obtain ⟨_,_,_,ha,hout,_⟩ := hf
  intro b hb hn j hj
  obtain ⟨e,D,g,β,γ,he,hc,hd,hT,hp,hg,htrack⟩ := ht b hb hn
  let l := c.slotLabel b
  have hi : 1 ≤ l.1 := by rw [show l = c.slotLabel b from rfl,(c.slotLabel_intro b hb).1]; omega
  have hinner : pastStop c.short c.long e l = b.inner := by
    rw [pastStop,Weights.Phase.common_middle, he, c.past_inner b hb]
  have hle : pastStart c.short c.long e K l ≤ b.inner := by
    rw [← hinner]
    apply (Weights.Phase.middle_strict ..).monotone
    unfold introEdge
    split <;> omega
  have htr : Weights.Phase.Tracks route l μ c.short c.long e g
      (pastStart c.short c.long e K l) (pastStop c.short c.long e l) := by
    rw [hinner]
    exact htrack
  have hexp := htr.past hroute u.positive.le hg hK hi hn
  rw [pastLength,hinner] at hexp
  have hz := hp.initial hc (u.displacement l.1) u.positive u.decay
    (u.previous hS l.1) u.past hexp hle (Nat.zero_le _)
  have hy : ‖b.active t.val.1‖ ≤ 1 := by
    rw [ha b]
    refine (hsmall b _).trans ?_
    rw [Damping.Waits.cutoff,Real.exp_le_one_iff]
    exact div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr u.damping.alpha.le)
        (zero_le_one.trans (u.damping.Sle _))) (by norm_num)
  rw [hout b j,Passive.Slot.output,hd,hT,hj]
  exact (asPair_bound _).trans ((Passive.update_norm_le (b.vector_unit hl hr) hy hz).trans_eq
    (by rw [mul_one]))

variable {β : ℝ} {ω δ : Label → ℝ} {ε : ℕ → ℝ} {z : c.Path} {r : Run}

theorem Prepared.initial (hp : c.Prepared μ z) (h : c.Launched a R β ω δ ε z r)
    (hz : c.Matches z) {l : Label} (hl : l ∈ support M) (hi : 1 ≤ l.1)
    (hne : l ≠ (1,Letter.F)) :
    r.x 0 l 0 ^ 2 + r.v 0 l 0 ^ 2 ≤ (4 * exp (-μ * c.long (l.1-1)))^2 := by
  have hM : 0 < M := (Nat.zero_le _).trans_lt (mem_support.mp hl)
  have hc : 0 < c.N := (c.center_zero.symm.trans_lt (c.strict hM))
  obtain ⟨b,hb,hbl⟩ := c.past_slot hl hi
  obtain ⟨u,hu⟩ := b.index_surjective (Nat.zero_le c.N) (by simp [hb])
  have hj := hp b hb (hbl.symm ▸ hne) u hu
  have he := c.state_passive β ε hz b u
  rw [hu,hbl] at he
  rw [hbl] at hj
  have hnorm : Damping.Arcs.amp (r.x 0 l 0) (r.v 0 l 0) ≤
      2 * exp (-μ * c.long (l.1-1)) := by
    rw [Damping.Arcs.amp,(h 0 hc).2 l hl,he]
    exact hj
  have hx := sq_le_sq.mpr (((Damping.Arcs.le_amp_fst ..).trans hnorm).trans (le_abs_self _))
  have hv := sq_le_sq.mpr (((Damping.Arcs.le_amp_snd ..).trans hnorm).trans (le_abs_self _))
  nlinarith only [hx,hv,sq_nonneg (exp (-μ * c.long (l.1-1)))]

end Kirchhoff.Unified.Stage.Restore.Clock
