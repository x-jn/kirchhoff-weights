module

public import Mathlib.Data.List.FinRange
public import Mathlib.Algebra.Ring.Periodic

@[expose] public section

/-!
# The two return words

The labels refer to the section hits in §1. A path specifies one node at each
integer time. The graph controls section transitions, independent of the
choice of the continuous-time return map.
-/
namespace Kirchhoff.Itinerary

abbrev Node := Fin 91

/-- The only free choices follow node 0 and node 90. -/
def Follows (i j : Node) : Prop :=
  if i.val = 0 ∨ i.val = 90 then j.val = 0 ∨ j.val = 1 else j.val = i.val + 1

instance (i j : Node) : Decidable (Follows i j) := by unfold Follows; infer_instance

def A : List Node := [0]
def B : List Node := (List.finRange 91).tail

@[simp] theorem length_A : A.length = 1 := rfl
@[simp] theorem length_B : B.length = 90 := by simp [B]

/-- Admissibility at every hit, including joints between successive words. -/
def Path (p : ℤ → Node) : Prop := ∀ n : ℤ, Follows (p n) (p (n + 1))


/-- Out-neighbours in the order used by the certificate. -/
def outgoing (i : Node) : List Node :=
  if h : i.val = 0 ∨ i.val = 90 then [0, 1] else [⟨i.val + 1, by omega⟩]

def edges : List (Node × Node) :=
  (List.finRange 91).flatMap fun i => (outgoing i).map (i, ·)

theorem mem_outgoing {i j : Node} : j ∈ outgoing i ↔ Follows i j := by
  unfold outgoing Follows
  split <;> simp only [List.mem_cons, List.not_mem_nil, or_false, Fin.ext_iff]
  rfl

theorem mem_edges {i j : Node} : (i, j) ∈ edges ↔ Follows i j := by
  simp [edges, List.mem_flatMap, List.mem_map, mem_outgoing]

theorem nodup_edges : edges.Nodup := by
  apply List.nodup_flatMap.mpr
  constructor
  · intro i _
    unfold outgoing
    split <;> simp
  · apply (List.nodup_finRange 91).imp
    intro i j hij
    apply List.disjoint_left.mpr
    intro z h₁ h₂
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp h₁
    obtain ⟨b, _, h⟩ := List.mem_map.mp h₂
    exact hij (congrArg Prod.fst h.symm)

set_option maxRecDepth 2048 in
theorem length_edges : edges.length = 93 := by decide

end Kirchhoff.Itinerary
