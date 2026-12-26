module

public import Unified.StagePhysical
public import Weights.InverseOnLines

@[expose] public section

/-!
# Matching active and passive coordinates at the switches

One slot is one external pair on one side of a switch. Its times are
numbered by distance from the switch, including distance zero. Thus the
initial labels only require a future slot. This parametrization is
finite for every fixed set of edges.
-/

noncomputable section
namespace Kirchhoff.Unified.Stage.Passive

open Cascade.Directions
open Cascade.UniformInverse (Layout first last)
open Cascade.Trial.Active (Periods)
open Cascade.MarkedFrames (along Block)
open Weights

variable {K : Type} {S : K → Type} {M N : ℕ}
    {m : Layout K (Fin M)} {I : ∀ k, S k}

structure Slot (m : Layout K (Fin M)) (I : ∀ k, S k) where
  edge : Fin M
  pair : S (m.kind edge)
  external : pair ≠ I (m.kind edge)
  future : Bool

namespace Slot

variable (i : Slot m I)

def time : Inverse.Times m i.edge :=
  if i.future then last _ _ else first _ _

def inner : ℕ := Inverse.node m i.edge i.time.val

/-- The model includes the inner point in both readings. -/
abbrev Local (N : ℕ) := Fin ((if i.future then N - i.inner else i.inner) + 1)

def bound (N : ℕ) : i.Local N := 0

def index (u : i.Local N) : ℕ :=
  if i.future then i.inner + u.val else i.inner - u.val

@[simp] theorem index_bound (N : ℕ) : i.index (i.bound N) = i.inner := by
  simp [index,bound]

theorem index_le (hb : i.inner ≤ N) (u : i.Local N) : i.index u ≤ N := by
  have hu := u.isLt
  unfold index
  split <;> split at hu <;> omega

theorem index_mem (u : i.Local N) :
    if i.future then i.inner ≤ i.index u else i.index u ≤ i.inner := by
  unfold index
  split <;> simp

theorem index_surjective {s : ℕ} (hs : s ≤ N)
    (hb : if i.future then i.inner ≤ s else s ≤ i.inner) :
    ∃ u : i.Local N, i.index u = s := by
  unfold index
  split at hb
  next h =>
    refine ⟨⟨s - i.inner, by simp [h]; omega⟩, ?_⟩
    simp [h]; omega
  next h =>
    refine ⟨⟨i.inner - s, by simp [h]⟩, ?_⟩
    simp [h]; omega



/-- Linear endpoint projection used in the compact convex set. -/
def active : m.States S →L[ℝ] Pair where
  toFun Y := Y i.edge i.time i.pair
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := (continuous_apply _).comp ((continuous_apply _).comp (continuous_apply _))

def vector (P Q : Periods S) : Plane :=
  if i.future then along (Q (m.kind i.edge) i.pair) .future
  else along (P (m.kind i.edge) i.pair) .past

def product (T : Inverse.Bands m S) : Op :=
  if i.future then (T i.edge i.pair).1 else (T i.edge i.pair).2

variable {P Q : Periods S} {T : Inverse.Bands m S} {B Y : m.States S} {κ : ℝ}

theorem vector_unit (hl : ∀ k j, Block (P k j)) (hr : ∀ k j, Block (Q k j)) :
    ‖i.vector P Q‖ = 1 := by
  unfold vector
  split
  · exact ((hr _ _).endpoint .future).1
  · exact ((hl _ _).endpoint .past).1

theorem det (hT : Inverse.BandsClose m P Q T κ) : (i.product T).det = 1 := by
  unfold product
  split
  · exact (hT i.edge i.pair).1
  · exact (hT i.edge i.pair).2.1

theorem line_mem (h : Inverse.OnLines m I P Q T B Y) :
    asPair.symm (i.active Y) ∈ line (i.product T) (i.vector P Q) := by
  change asPair.symm (Y i.edge i.time i.pair) ∈ _
  unfold time product vector
  split
  · exact h.right i.edge i.pair i.external
  · exact h.left i.edge i.pair i.external

/-- The output is expressed as a physical pair in the same norm used
for the active unknown. -/
def output (P Q : Periods S) (T : Inverse.Bands m S) (Y : m.States S)
    (F : ℕ → Op) (d : ℕ → ℝ) (u : i.Local N) : Pair :=
  asPair (update F d i.inner (i.product T) (i.vector P Q) (i.active Y) (i.index u))

theorem endpoint (h : Inverse.OnLines m I P Q T B Y) (hT : Inverse.BandsClose m P Q T κ)
    (hl : ∀ k j, Block (P k j)) (hr : ∀ k j, Block (Q k j))
    (F : ℕ → Op) (d : ℕ → ℝ) (N : ℕ) :
    i.active Y = i.output P Q T Y F d (i.bound N) := by
  rw [output, index_bound, update_endpoint (i.det hT) (i.vector_unit hl hr)
    (i.line_mem h), ContinuousLinearEquiv.apply_symm_apply]

theorem step {F : ℕ → Op} (hF : ∀ s, (F s).det = 1) (d : ℕ → ℝ)
    (P Q : Periods S) (T : Inverse.Bands m S) (Y : m.States S)
    {u v : i.Local N} (huv : i.index v = i.index u + 1) :
    i.output P Q T Y F d v =
      asPair (physical F d (i.index u) (asPair.symm (i.output P Q T Y F d u))) := by
  rw [output, output, huv, update_succ hF, ContinuousLinearEquiv.symm_apply_apply]

section Continuity

variable {X : Type*} [TopologicalSpace X]
    {A : X → Inverse.Bands m S} {Z : X → m.States S}
    {F : X → ℕ → Op} {D : X → ℕ → ℝ}

theorem continuous_product (hA : Continuous A) : Continuous fun x => i.product (A x) := by
  have he : Continuous fun x => A x i.edge i.pair :=
    (continuous_apply i.pair).comp ((continuous_apply i.edge).comp hA)
  by_cases h : i.future
  · simp only [product, ite_eq_left h]
    exact he.fst
  · simp only [product, ite_eq_right h]
    exact he.snd

theorem continuous_output (hF : ∀ s, Continuous fun x => F x s)
    (hD : ∀ s, Continuous fun x => D x s) (hA : Continuous A) (hZ : Continuous Z)
    (hT : ∀ x, Inverse.BandsClose m P Q (A x) κ)
    (hl : ∀ k j, Block (P k j)) (hr : ∀ k j, Block (Q k j)) (N : ℕ) :
    Continuous fun x => (i.output P Q (A x) (Z x) (F x) (D x) : i.Local N → Pair) := by
  apply continuous_pi
  intro u
  exact asPair.continuous.comp (continuous_update hF hD (i.continuous_product hA)
    (fun x => i.det (hT x)) (i.vector_unit hl hr) (i.active.continuous.comp hZ)
    i.inner (i.index u))

end Continuity
end Slot
end Kirchhoff.Unified.Stage.Passive

