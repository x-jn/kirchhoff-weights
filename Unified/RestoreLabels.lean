module

public import Kirchhoff.Cascade.EdgeLabels

@[expose] public section

/-!
# Physical labels on a signed stage

Only the edge number and the chart side enter the labels. A two-node
copy of the edge lets us reuse the exact chart ordering, cut
permutation and frequency identities independently of the wait counts.
-/

noncomputable section
namespace Kirchhoff.Unified.Stage.Restore

open Cascade Cascade.Letter Cascade.EdgeTypes

def support (M : ℕ) : Finset Label := (Finset.range M).biUnion activeAt

theorem mem_support {M : ℕ} {l : Label} : l ∈ support M ↔ introEdge l < M := by
  simp only [support, Finset.mem_biUnion, Finset.mem_range, mem_active_iff]
  exact ⟨fun ⟨_, h, h', _⟩ => h'.trans_lt h, fun h =>
    ⟨introEdge l, h, le_rfl, intro_le_remove _⟩⟩

theorem support_complete {N : ℕ} (hN : 0 < N) : support (4*N) = allLabels N := by
  ext l
  rw [mem_support, mem_allLabels]
  obtain ⟨j, d⟩ := l
  cases d <;> simp only [introEdge] <;> omega

theorem active_subset {m M : ℕ} (hm : m < M) : activeAt m ⊆ support M :=
  fun _ hl => mem_support.mpr (((mem_active_iff ..).mp hl).1.trans_lt hm)

def side (i : ℤ) : Bool := decide (0 < i)

def low (n : ℕ) : Label := ((n+3)/4, F)
def high (n : ℕ) : Label := ((n+1)/4, G)

theorem low_mem (m : ℕ) (d : Bool) : low (m + d.toNat) ∈ activeAt m := by
  cases d <;> simp [activeAt, supportAt, low]

theorem low_support (m : ℕ) : low m ∈ supportAt m := by simp [low, supportAt]
theorem high_support (m : ℕ) : high m ∈ supportAt m := by simp [high, supportAt]

def model (m : ℕ) (d : Bool) : Trial.Node (m+1) (fun _ => 0) :=
  ⟨⟨m, by omega⟩, ⟨d.toNat, by cases d <;> simp [Trial.length]⟩⟩

theorem model_chart (m : ℕ) (d : Bool) : Trial.chart (model m d) = m + d.toNat := by
  cases d <;> rfl

variable {σ : Type} (p : ℕ) [NeZero p] (tag : ℕ → σ)

def kept (m : ℕ) (d : Bool) (j : S (atIndex p tag m)) : Label :=
  (Trial.profileSlot (model m d) (I _) (kind_card p tag (model m d).1) j).val

theorem kept_internal (m : ℕ) (d : Bool) :
    kept p tag m d (I _) = high (m + d.toNat) := by
  refine (Trial.profileSlot_internal (s := model m d) (I _)
    (kind_card p tag (model m d).1)).trans ?_
  rw [Trial.internal, model_chart]
  rfl

theorem kept_external (m : ℕ) (d : Bool) {j : S (atIndex p tag m)} (hj : j ≠ I _) :
    kept p tag m d j = (m/4 + (!d).toNat, Trial.changingLetter m) := by
  refine (Trial.profileSlot_switchedLabel (s := model m d) (I _)
    (kind_card p tag (model m d).1) hj).trans ?_
  rw [Trial.switchedLabel, model_chart]
  cases d <;> simp [Trial.gen, Trial.edge, model]

theorem kept_active (m : ℕ) (d : Bool) (j : S (atIndex p tag m)) :
    kept p tag m d j ∈ activeAt m :=
  Trial.profileSlot_active (s := model m d) (I _) (kind_card p tag (model m d).1) j

theorem kept_ne_low (m : ℕ) (d : Bool) (j : S (atIndex p tag m)) :
    kept p tag m d j ≠ low (m + d.toNat) := by
  have h := Trial.profileSlot_ne_omitted (s := model m d) (I _)
    (kind_card p tag (model m d).1) j
  rw [Trial.omitted, model_chart] at h
  exact h

theorem kept_injective (m : ℕ) (d : Bool) : Function.Injective (kept p tag m d) :=
  fun _ _ h => (Trial.profileSlot (model m d) (I _)
    (kind_card p tag (model m d).1)).injective (Subtype.ext h)

theorem kept_covers (m : ℕ) (d : Bool) {l : Label}
    (ha : l ∈ activeAt m) (hn : l ≠ low (m + d.toNat)) :
    ∃ j, kept p tag m d j = l := by
  let l' := Trial.mode l (active_retained ha (show m < 4*(m+1) by omega))
  have h₁ : l' ∈ Trial.activeModes (model m d) :=
    (Trial.mem_activeModes _ _).mpr ha
  have h₂ : l' ≠ Trial.markMode (model m d) := by
    intro he
    have h := congrArg Subtype.val he
    rw [Trial.markMode_val, Trial.omitted, model_chart] at h
    exact hn h
  obtain ⟨j,hj⟩ := (Trial.profileSlot_covers (s := model m d) (I _)
    (kind_card p tag (model m d).1) l').mpr ⟨h₁,h₂⟩
  exact ⟨j, congrArg Subtype.val hj⟩

theorem kept_intro (m : ℕ) {j : S (atIndex p tag m)} (hj : j ≠ I _) :
    (kept p tag m false j).1 = m/4+1 ∧ introEdge (kept p tag m false j) = m :=
  Trial.external_intro (s := model m false) (kept_active p tag m false j)
    (Trial.profileSlot_external (s := model m false) (I _)
      (kind_card p tag (model m false).1) hj) rfl

theorem kept_remove (m : ℕ) {j : S (atIndex p tag m)} (hj : j ≠ I _) :
    (kept p tag m true j).1 = m/4 ∧ removeEdge (kept p tag m true j) = m :=
  Trial.external_remove (s := model m true) (kept_active p tag m true j)
    (Trial.profileSlot_external (s := model m true) (I _)
      (kind_card p tag (model m true).1) hj) rfl

theorem kept_frequency {a : ℝ} (ha : 0 < a) (f g : ℝ) (b : Factors.Values p)
    (m : ℕ) (d : Bool) (j : S (atIndex p tag m)) :
    EdgeTypes.freq a f g b (atIndex p tag m) (axes (atIndex p tag m) d j).val =
      Factors.localFreq a f g b m (kept p tag m d j) := by
  have h := profile_frequency ha f g b tag (model m d) d (model_chart m d)
    (axes (atIndex p tag m) d j).val
  exact h.trans (congrArg (fun y : Trial.Mode (m+1) => Factors.localFreq a f g b m y.val)
    (profile_equiv_kept (model m d) d (kind_card p tag (model m d).1)
      (profile_card p tag (model m d) d) j))

end Kirchhoff.Unified.Stage.Restore
