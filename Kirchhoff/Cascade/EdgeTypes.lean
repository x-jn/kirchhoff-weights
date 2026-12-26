module

public import Kirchhoff.Cascade.CutFrame
public import Kirchhoff.Cascade.SignLifts
public import Kirchhoff.Cascade.TrialActive
public import Kirchhoff.Cascade.MarkedFrames

@[expose] public section

/-!
# Finite signed profiles for the active solve

Only the normalized active data are periodic. A chronological choice of
signs or branches can be arbitrary. The finite profile index records a
residue modulo the number of edges in one factor period, together with
the branch tag. The profile uses the source section as its fixed space.
-/

noncomputable section

namespace Kirchhoff.Cascade.EdgeTypes

open Factors MarkTemplates Modal

/-- Residue and branch tag. The type is independent of the finite truncation. -/
abbrev K (p : ℕ) (σ : Type*) := Fin (4 * p) × σ

variable {p N : ℕ} {σ : Type*}

theorem card_K [Fintype σ] (p : ℕ) :
    Fintype.card (K p σ) = 4 * p * Fintype.card σ := by
  simp [K]

/-- The template phase, with the clock of the edge itself. -/
def phase (k : K p σ) : Fin 4 := Fin.ofNat 4 k.1.val

abbrev Axis (k : K p σ) := Fin (modes (phase k))

abbrev pair (k : K p σ) (d : Bool) : Fin 2 ↪ Axis k := inclusion d (phase k)

abbrev r (k : K p σ) := CutFrame.r (phase k)

abbrev t (k : K p σ) := CutFrame.k (phase k)

/-- Retained coordinate pairs in the source section. -/
abbrev S (k : K p σ) := {j : Axis k // j ≠ r k}

/-- The active G pair at a marked end. -/
abbrev inside (k : K p σ) (d : Bool) := CutFrame.inside d (phase k)

abbrev I (k : K p σ) : S k := inside k false

theorem card_side (k : K p σ) (d : Bool) :
    Fintype.card {j : Axis k // j ≠ pair k d 0} = Trial.slotCount (phase k).val := by
  have h : Fintype.card {j : Axis k // j ≠ pair k d 0} = modes (phase k) - 1 := by
    simpa only [Fintype.card_subtype_eq, Fintype.card_fin] using
      Fintype.card_subtype_compl (fun j : Axis k => j = pair k d 0)
  rw [h]
  generalize phase k = u
  fin_cases u <;> rfl

theorem card_S (k : K p σ) : Fintype.card (S k) = Trial.slotCount (phase k).val :=
  card_side k false

def axes (k : K p σ) : (d : Bool) → S k ≃ {j : Axis k // j ≠ pair k d 0}
  | false => Equiv.refl _
  | true => CutFrame.axis (phase k)

@[simp] theorem axes_internal (k : K p σ) (d : Bool) :
    axes k d (I k) = inside k d := by
  cases d
  · rfl
  · exact CutFrame.axis_inside _

theorem axes_numbering (k : K p σ) (d : Bool) {m : ℕ}
    (h : Fintype.card (S k) = Trial.slotCount m)
    (h' : Fintype.card {j : Axis k // j ≠ pair k d 0} = Trial.slotCount m) :
    axes k d = Trial.ProfileFlight.numbering (I k) (inside k d) h h' := by
  cases d
  · exact (Trial.ProfileFlight.numbering_unique (Equiv.refl (S k)) (I k) h h').symm
  · exact CutFrame.axis_numbering _ h h'

variable [NeZero p]

/-- Chronological type schedule before the terminal cut is chosen. -/
def atIndex (p : ℕ) [NeZero p] (tag : ℕ → σ) (m : ℕ) : K p σ :=
  (Fin.ofNat (4 * p) m, tag m)

/-- Restrict the fixed infinite schedule to the first `N` generations. -/
abbrev kind (p : ℕ) [NeZero p] (tag : ℕ → σ) (e : Wiring.Edge N) : K p σ :=
  atIndex p tag e.val

theorem kind_compatible (p : ℕ) [NeZero p] (tag : ℕ → σ) {M : ℕ}
    {e : Wiring.Edge N} {e' : Wiring.Edge M} (h : e.val = e'.val) :
    kind p tag e = kind p tag e' := congrArg (atIndex p tag) h

theorem residue_period (p : ℕ) [NeZero p] (tag : ℕ → σ) (m : ℕ) :
    (atIndex p tag (m + 4*p)).1 = (atIndex p tag m).1 :=
  Fin.ext (Nat.add_mod_right _ _)

theorem phase_index (p : ℕ) [NeZero p] (tag : ℕ → σ) (m : ℕ) :
    phase (atIndex p tag m) = Fin.ofNat 4 m :=
  Fin.ext (Nat.mod_mod_of_dvd m (dvd_mul_right 4 p))

theorem kind_card (p : ℕ) [NeZero p] (tag : ℕ → σ) (e : Wiring.Edge N) :
    Fintype.card (S (kind p tag e)) = Trial.slotCount e.val := by
  rw [card_S, kind, phase_index, Fin.val_ofNat]
  unfold Trial.slotCount
  rw [Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 4)]

section Frequencies

variable {a f g : ℝ}

theorem factors_period (b : Values p) (j : ℕ) :
    Profile.factors b (j+p) = Profile.factors b j := by
  unfold Profile.factors
  have hs (l : ℕ) (d : Letter) : slot p (l+p,d) = slot p (l,d) :=
    slot_period (l,d)
  rw [show j + p + 1 = j + 1 + p by omega, hs, hs, hs, hs]

/-- The normalized physical frequencies repeat every `4*p` edges. -/
theorem data_period (ha : 0 < a) (f g : ℝ) (b : Values p) :
    Function.Periodic (edgeData a f g b) (4*p) := by
  intro m
  rw [Profile.edge_eq ha, Profile.edge_eq ha,
    show (m + 4*p)/4 = m/4+p by omega, factors_period]
  congr 1
  apply Fin.ext
  simp only [Fin.val_ofNat]
  omega

theorem data_mod (ha : 0 < a) (f g : ℝ) (b : Values p) (m : ℕ) :
    edgeData a f g b (m % (4*p)) = edgeData a f g b m := by
  have h (n : ℕ) :
      edgeData a f g b (m % (4*p) + (4*p)*n) = edgeData a f g b (m % (4*p)) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.mul_succ, ← Nat.add_assoc, data_period ha f g b]
      exact ih
  simpa only [Nat.mod_add_div] using (h (m/(4*p))).symm

/-- Assign edge data in the normalized clock to every finite profile. -/
def data (a f g : ℝ) (b : Values p) (k : K p σ) := edgeData a f g b k.1.val

def freq (a f g : ℝ) (b : Values p) (k : K p σ) : Axis k → ℝ :=
  active (data a f g b k)

theorem data_index (ha : 0 < a) (f g : ℝ) (b : Values p) (tag : ℕ → σ) (m : ℕ) :
    data a f g b (atIndex p tag m) = edgeData a f g b m := data_mod ha f g b m

theorem freq_pair (ha : 0 < a) (f g : ℝ) (b : Values p) (k : K p σ) (d : Bool)
    (i : Fin 2) : freq a f g b k (pair k d i) = endpoint d (data a f g b k) i :=
  active_edge ha f g b k.1.val d i

theorem freq_index (ha : 0 < a) (f g : ℝ) (b : Values p) (tag : ℕ → σ)
    (m : ℕ) (d : Bool) (i : Fin 2) :
    freq a f g b (atIndex p tag m) (pair (atIndex p tag m) d i) =
      endpoint d (edgeData a f g b m) i := by
  rw [freq_pair ha, data_index ha]

/-- The clock-normalized key is independent of the incident edge. -/
theorem key_index (ha : 0 < a) (f g : ℝ) (b : Values p) (tag : ℕ → σ)
    (m : ℕ) (d : Bool) :
    key a d (data a f g b (atIndex p tag m)) = atMark a f g b (m + d.toNat) := by
  rw [data_index ha, SignLifts.key_edge]

theorem key_adjacent (ha : 0 < a) (f g : ℝ) (b : Values p) (tag : ℕ → σ) (m : ℕ) :
    key a true (data a f g b (atIndex p tag m)) =
      key a false (data a f g b (atIndex p tag (m+1))) := by
  rw [key_index ha, key_index ha]
  rfl

theorem duration_index (ha : 0 < a) (f g : ℝ) (b : Values p) (T : Key → ℝ)
    (tag : ℕ → σ) (m : ℕ) (d : Bool) :
    duration a T d (data a f g b (atIndex p tag m)) =
      a ^ (m / 4) * physicalDuration a f g b T (m + d.toNat) := by
  rw [data_index ha]
  cases d with
  | false =>
    have h := duration_half ha f g b T (2*m)
    rw [show side (2*m) = false by simp [side], show (2*m)/2 = m by omega,
      show halfMark (2*m) = m by unfold halfMark; omega] at h
    exact h
  | true =>
    have h := duration_half ha f g b T (2*m+1)
    rw [show side (2*m+1) = true by unfold side; exact decide_eq_true (by omega),
      show (2*m+1)/2 = m by omega, show halfMark (2*m+1) = m+1 by unfold halfMark; omega] at h
    exact h

end Frequencies

end Kirchhoff.Cascade.EdgeTypes
