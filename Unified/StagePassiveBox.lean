module

public import Unified.StagePassiveFuture
public import Unified.RestoreClock

@[expose] public section

/-!
# The passive part of the simultaneous finite-dimensional box

Every external slot has an actual label and appears on exactly one
passive side. The conditions on a trial path consist of the two local
arc comparisons, bounds on the reduced products, and equations for
the model. They do not involve the output of the active inversion.
-/

noncomputable section
namespace Kirchhoff.Unified.Stage

open Cascade.Directions Damping.Waits Real Finset
open Weights.Phase (travel)
open Weights.Inverse (NodeBound)
open Cascade.UniformInverse (Layout)
open Cascade.EdgeTypes (I S)

namespace Passive.Slot

variable {ι : Type} {X : ι → Type} {ι₀ N : ℕ} {m : Layout ι (Fin ι₀)}
    {I : ∀ k, X k} (b : Slot m I)

/-- A total reading of a finite model, clipped outside the slot.
Only the inverse identity on slot times will be used. -/
def localTime (N j : ℕ) : b.Local N :=
  ⟨min (if b.future then j-b.inner else b.inner-j) (if b.future then N-b.inner else b.inner),
    Nat.lt_succ_of_le (min_le_right ..)⟩

@[simp] theorem localTime_index (u : b.Local N) : b.localTime N (b.index u) = u := by
  apply Fin.ext
  have hu := u.isLt
  change min (if b.future then b.index u - b.inner else b.inner - b.index u)
    (if b.future then N-b.inner else b.inner) = u.val
  unfold index
  by_cases h : b.future = true
  · simp only [ite_eq_left h] at hu ⊢
    omega
  · simp only [ite_eq_right h] at hu ⊢
    omega

def model (z : b.Local N → Pair) (j : ℕ) : Plane :=
  asPair.symm (z (b.localTime N j))

@[simp] theorem model_index (z : b.Local N → Pair) (u : b.Local N) :
    asPair (b.model z (b.index u)) = z u := by
  rw [model,localTime_index,ContinuousLinearEquiv.apply_symm_apply]

end Passive.Slot

namespace Restore.Clock

variable {σ : Type} {p K W M : ℕ} [NeZero p] (c : Clock σ p (M+1))
    {q : Passive.Constants} {V : ℕ → ℝ} {a R α μ : ℝ}
    {P Q : Cascade.Trial.Active.Periods (S (p := p) (σ := σ))}
    {Y Y₀ : c.State} {A : Weights.Inverse.Bands c.m S}

theorem label_generation (b : c.Slot) : b.generation = (c.slotLabel b).1 := by
  unfold Passive.Slot.generation
  cases hb : b.future with
  | false => simpa using (c.slotLabel_intro b hb).1.symm
  | true =>
    have he := Weights.Phase.removal_gen (c.slotLabel b)
    rw [(c.slotLabel_remove b hb).2] at he
    simpa using he

def trialWeight (a R α : ℝ) (V : ℕ → ℝ) (K : ℕ) :=
  weight a R α V c.short c.long c.out K M

def trialScale (a R α : ℝ) (V : ℕ → ℝ) (K : ℕ) :=
  fun e : Fin (M+1) => fun i => c.trialWeight a R α V K (Weights.Inverse.node c.m e i)

/-- Local hypotheses for the slot. The comparison path is exactly
the relevant part of the model in the trial box. -/
def Prepares (q : Passive.Constants) (a R α μ : ℝ) (V : ℕ → ℝ) (K W : ℕ)
    (b : c.Slot) (T : ℕ → Op) (d : ℕ → ℝ) (B : Op) (v : Plane)
    (y₀ : Pair) (z : b.Local c.N → Pair) : Prop :=
  let l := (c.slotLabel b).1
  let x := b.model z
  ∃ (β γ : ℝ) (D g : ℕ → ℝ) (o : ℕ),
    Passive.LabelClock a R α β γ V c.short c.long c.out K W l q.d ∧
    d = exponent a R β γ c.short c.long c.out D ∧
    if b.future then
      b.inner ≤ o ∧ B = adjugate (travel T b.inner o) ∧
      Passive.FutureData T D g v b.inner o c.N q.B q.c α (c.short l) ∧
      (l+K+3 ≤ M/4 → Passive.FutureComparison q a R α β γ V c.short c.long c.out K M l
        b.inner o T D v y₀ x) ∧
      (l+K+3 ≤ M/4 → Passive.NewComparison q a R α μ V c.short c.long c.out K M l c.N T d x)
    else
      o ≤ b.inner ∧ B = travel T o b.inner ∧
      Passive.PastData T D g v o b.inner q.A q.B q.c q.d μ α (c.long (l-1)) ∧
      (∀ i ∈ Ico o b.inner, l ≤ nodeGen c.short c.long c.out i + K + 1) ∧
      (l+K+3 ≤ M/4 → Passive.PastComparison q a R α μ β γ V c.short c.long c.out K M l
        o b.inner T D v y₀ x)

theorem slot_bounds (u : Passive.Uniform q a R α μ V c.short c.long K W)
    (hS : ∀ i, c.short (i+1) ≤ 2*c.short i)
    (hy : NodeBound c.m I α (c.trialScale a R α V K) (Y-Y₀) q.J)
    (b : c.Slot) (hmodel : ‖b.active Y₀‖ ≤ q.E*b.factor α)
    {T : ℕ → Op} {d : ℕ → ℝ} {z : b.Local c.N → Pair}
    (hv : ‖b.vector P Q‖ = 1)
    (ht : c.Prepares q a R α μ V K W b T d (b.product A) (b.vector P Q) (b.active Y₀) z)
    (j : b.Local c.N) (hz : ‖z j‖ ≤ cutoff α c.short (c.slotLabel b).1) :
    ‖b.output P Q A Y T d j‖ ≤ cutoff α c.short (c.slotLabel b).1 ∧
    ‖b.output P Q A Y T d j-z j‖ ≤
      √(cutoff α c.short (c.slotLabel b).1) * c.trialWeight a R α V K (b.index j) := by
  obtain ⟨β,γ,D,g,o,r,hd,hside⟩ := ht
  subst d
  have hf := b.factor_le u.damping.toReady.toSchedule u.damping.alpha hS
    (r.allowed b.edge.val).1 le_rfl
  rw [c.label_generation] at hf
  have hsize := b.active_size u.damping.toReady (c.inner_le b) q.hE q.hJ u.anchor hmodel hf hy
  have hΔ := fun hl hb i => b.active_old u.damping.toReady r.allowed q.hJ hl hb hf hy i
  have hm : ‖asPair (b.model z (b.index j))‖ ≤ cutoff α c.short (c.slotLabel b).1 := by
    rw [b.model_index]
    exact hz
  unfold Passive.Slot.output
  rw [← b.model_index z j]
  change Passive.PairBounds (Passive.update T (exponent a R β γ c.short c.long c.out D)
    b.inner (b.product A) (b.vector P Q) (b.active Y) (b.index j)) (b.model z (b.index j))
    (cutoff α c.short (c.slotLabel b).1) (c.trialWeight a R α V K (b.index j))
  cases hs : b.future with
  | false =>
    simp only [Passive.Slot.order,hs,Bool.false_eq_true,↓reduceIte] at hside hsize hΔ
    obtain ⟨ho,hB,hT,hb,hcomp⟩ := hside
    rw [hB]
    exact u.past_bounds r hS hT hb ho (c.index_past b hs j) hv hsize hm hcomp
      (fun hl hi => hΔ hl hi (b.index j))
  | true =>
    simp only [Passive.Slot.order,hs,↓reduceIte] at hside hsize hΔ
    obtain ⟨ho,hB,hT,hcomp,hnew⟩ := hside
    rw [hB]
    exact u.future_bounds r hT ho (middle_mono _ _ _ (Nat.le_succ M)) le_rfl
      (c.index_future b hs j) (b.index_le (c.inner_le b) j) hv hsize hm hcomp hnew hΔ

/-- Concrete radii and one motion for each signed slot imply the
passive hypotheses of the coupled fixed point theorem. -/
theorem passive_caps (b : c.Box)
    (u : Passive.Uniform q a R α μ V c.short c.long K W)
    (hS : ∀ i, c.short (i+1) ≤ 2*c.short i)
    (hα : b.α = α) (hw : b.w = c.trialScale a R α V K) (hJ : b.radius = q.J)
    (hy : ∀ i : c.Slot, ‖i.active b.Y₀‖ ≤ q.E*i.factor α)
    (hz : ∀ i : c.Slot, ∀ j : i.Local c.N, ‖b.Z₀ i j‖ ≤ cutoff α c.short (c.slotLabel i).1)
    (hr : ∀ i : c.Slot, ∀ j : i.Local c.N, b.rad i j = cutoff α c.short (c.slotLabel i).1)
    (hs : ∀ i : c.Slot, ∀ j : i.Local c.N, b.step i j =
      √(cutoff α c.short (c.slotLabel i).1) * c.trialWeight a R α V K (i.index j))
    (hl : ∀ k j, Cascade.MarkedFrames.Block (P k j))
    (hq : ∀ k j, Cascade.MarkedFrames.Block (Q k j))
    {T : b.box → Weights.Inverse.Bands c.m S} {X : b.box → c.State}
    {F : b.box → c.Slot → ℕ → Op} {d : b.box → c.Slot → ℕ → ℝ}
    (ht : ∀ t (i : c.Slot), c.Prepares q a R α μ V K W i (F t i) (d t i)
      (i.product (T t)) (i.vector P Q) (i.active b.Y₀) (b.Z₀ i)) :
    SwitchBox.Caps b P Q T X F d := by
  intro t Y _ hc i j
  rw [hα,hw,hJ] at hc
  rw [hr,hs]
  exact c.slot_bounds u hS hc i (hy i) (i.vector_unit hl hq) (ht t i) j (hz i j)

end Restore.Clock
end Kirchhoff.Unified.Stage
