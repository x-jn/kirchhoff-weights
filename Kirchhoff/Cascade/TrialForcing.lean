module

public import Kirchhoff.Cascade.TrialActive
public import Kirchhoff.Cascade.MatchedTable
public import Kirchhoff.Cascade.TrialStop

@[expose] public section

/-!
# Forcing and active matching on the short arcs

At a receiving node the prescribed vector is the actual short-arc output
minus the ideal linearization at the preceding reference node. The
variational recurrence with this vector gives the exact local equation
needed at a fixed point. The first node of each edge has no predecessor
and its slot is reserved for the boundary equations.
-/

noncomputable section

namespace Kirchhoff.Cascade.Trial.Active

open ActiveSlots Gluing

variable {N J : ℕ} {w : ℕ → ℕ} {κ : ℝ} {K : Type*}
  {kind : Wiring.Edge N → K} {S : K → Type*} [∀ k, Fintype (S k)]

abbrev Maps (S : K → Type*) := ∀ k, ℤ → Chart (S k) → Chart (S k)
abbrev Derivatives (S : K → Type*) [∀ k, Fintype (S k)] := ∀ k, ℤ → UniformInverse.Operator (S k)
abbrev Stops (N : ℕ) (w : ℕ → ℕ) := Table N w Pair → Node N w → ℝ

theorem step_node {e : Wiring.Edge N} {i j : Wiring.Times w e}
    (h : j.val = i.val + 1) : Step (Wiring.node w e i) (Wiring.node w e j) := by
  refine ⟨rfl, ?_⟩
  rw [Wiring.index_node, Wiring.index_node]
  have h₁ : -(w e.val:ℤ) ≤ i.val := i.property.1
  omega

def preceding {e : Wiring.Edge N} (j : Wiring.Times w e) (h : j.val ≠ -(w e.val:ℤ)) :
    Wiring.Times w e :=
  ⟨j.val-1, by obtain ⟨h₁,h₂⟩ := j.property; constructor <;> omega⟩


theorem preceding_step {e : Wiring.Edge N} (j : Wiring.Times w e) (h : j.val ≠ -(w e.val:ℤ)) :
    j.val = (preceding j h).val + 1 := by simp [preceding]

variable (I : ∀ k, S k) (hc : ∀ e, Fintype.card (S (kind e)) = slotCount e.val)
  (D : Data N w Pair) (F : Maps S) (A : Derivatives S)

/-- Ideal positions at both ends and the derivative on the same step. -/
def Along : Prop :=
  ∀ e : Wiring.Edge N, ∀ i j : Wiring.Times w e, j.val = i.val + 1 →
    let p := reference I hc D (Wiring.node w e i)
    DifferentiableAt ℝ (F (kind e) i.val) p ∧
    F (kind e) i.val p = reference I hc D (Wiring.node w e j) ∧
    A (kind e) i.val = fderiv ℝ (F (kind e) i.val) p

variable (β E : ℝ) (ω : Mode N → ℝ) (σ : ℕ → ℝ) (τ : Stops N w)

/-- The physical input and output use different slot embeddings when
the marked label changes. -/
def input (x : Table N w Pair) (s : Node N w) : Chart (S (kind s.1)) :=
  extract (modeAt I hc s) (x s)

def output (x : Table N w Pair) (s t : Node N w) : Chart (S (kind t.1)) :=
  extract (modeAt I hc t) (slot (localArc β E ω σ x s (τ x s)))


def forcing (x : Table N w Pair) : Wiring.Table w kind S :=
  fun e j =>
    if h : j.val ≠ -(w e.val:ℤ) then
      let i := preceding j h
      let s := Wiring.node w e i
      Residual.residual (F (kind e) i.val) (reference I hc D s) (input I hc x s)
        (output I hc β E ω σ τ x s (Wiring.node w e j))
    else 0

theorem forcing_step (x : Table N w Pair) {e : Wiring.Edge N}
    {i j : Wiring.Times w e} (h : j.val = i.val + 1) :
    forcing I hc D F β E ω σ τ x e j =
      Residual.residual (F (kind e) i.val) (reference I hc D (Wiring.node w e i))
        (input I hc x (Wiring.node w e i))
        (output I hc β E ω σ τ x (Wiring.node w e i) (Wiring.node w e j)) := by
  have hi : -(w e.val:ℤ) ≤ i.val := i.property.1
  have hj : j.val ≠ -(w e.val:ℤ) := by omega
  have hp : preceding j hj = i := Subtype.ext (show j.val - 1 = i.val by omega)
  subst i
  rw [forcing, dite_eq_left hj]


theorem input_continuous (s : Node N w) : Continuous (fun x => input I hc x s) :=
  (extract (modeAt I hc s)).continuous.comp (continuous_apply s)

variable {τ}

theorem output_continuous (ht : ∀ s t, Step s t → ContinuousOn (fun x => τ x s) D.box)
    {s t : Node N w} (h : Step s t) :
    Continuous (fun x : D.box => output I hc β E ω σ τ x.val s t) := by
  have hz : Continuous (fun x : D.box => localArc β E ω σ x.val s (τ x.val s)) :=
    (localArc_stop_continuousOn β E ω σ s (ht s t h)).domRestrict
  have hslot : Continuous (slot (ι := Mode N)) := by
    apply continuous_pi
    intro i
    exact ((continuous_apply i).comp continuous_fst).prodMk
      ((continuous_apply i).comp continuous_snd)
  exact (extract (modeAt I hc t)).continuous.comp (hslot.comp hz)


theorem forcing_continuous (ht : ∀ s t, Step s t → ContinuousOn (fun x => τ x s) D.box) :
    Continuous (fun x : D.box => forcing I hc D F β E ω σ τ x.val) := by
  apply continuous_pi
  intro e
  apply continuous_pi
  intro j
  by_cases hj : j.val ≠ -(w e.val:ℤ)
  · let i := preceding j hj
    have hij : j.val = i.val + 1 := preceding_step j hj
    have hu := (input_continuous I hc (Wiring.node w e i)).comp
      (continuous_subtypeVal (p := fun y => y ∈ D.box))
    have hy := output_continuous I hc D β E ω σ ht (step_node hij)
    simp_rw [forcing_step I hc D F β E ω σ τ _ hij, Residual.residual]
    exact (hy.sub continuous_const).sub
      ((fderiv ℝ (F (kind e) i.val) (reference I hc D (Wiring.node w e i))).continuous.comp
        (hu.sub continuous_const))
  · simp only [forcing, dite_eq_right hj]
    exact continuous_const


variable {I D F A β E ω σ} {x : Table N w Pair} {u : Wiring.Table w kind S}

theorem Along.correction (ha : Along I hc D F A)
    (hr : Wiring.Recurrence A (forcing I hc D F β E ω σ τ x) u)
    {s t : Node N w} (h : Step s t) :
    ∃ C : Correction (Mode N),
      (∀ i, i ∈ C.active ↔ i.val ∈ activeAt (edge s)) ∧
      C.LinearStep (markMode s) (markMode t) (x s) (localArc β E ω σ x s (τ x s)) ∧
      C.Fixed (markMode s) (markMode t) (corrected I hc D u s) (corrected I hc D u t) := by
  obtain ⟨e,i,j,rfl,rfl,hij⟩ := Wiring.step_cases h
  obtain ⟨hF, hval, hder⟩ := ha e i j hij
  have hlin := hr e i j hij
  rw [forcing_step I hc D F β E ω σ τ x hij, hder] at hlin
  have hs := corrected_extract I hc D u (Wiring.node w e i)
  have ht := corrected_extract I hc D u (Wiring.node w e j)
  rw [Wiring.sample_node] at hs ht
  rw [← hval] at ht
  exact h.correction_of_profile (I (kind e)) (hc e) (hc e) hF hlin hs ht


end Kirchhoff.Cascade.Trial.Active
