module

public import Kirchhoff.Cascade.Freeze
public import Kirchhoff.Cascade.Schedule

@[expose] public section

/-!
# Restrictions of a trial schedule to chronological subpaths

The half-open outgoing step convention assigns the final step of a generation
to that generation. An initial or terminal cut through the interior of an
edge still gives the same consecutive-step relation.
-/

namespace Kirchhoff.Cascade.Trial

variable {N L first : ℕ} {w : ℕ → ℕ}

/-- Local edge and step indices for a subpath starting at a global stamp. -/
noncomputable def pathEdge (N : ℕ) (w : ℕ → ℕ) (first i : ℕ) : ℕ :=
  outgoing 0 (edge : Node N w → ℕ) (first+i)

noncomputable def pathIndex (N : ℕ) (w : ℕ → ℕ) (first i : ℕ) : ℕ :=
  outgoing 0 (index : Node N w → ℕ) (first+i)

theorem path_spec {i : ℕ} (hi : first + i < offset w (4*N)) :
    pathEdge N w first i < 4*N ∧
    pathIndex N w first i < length w (pathEdge N w first i) ∧
    offset w (pathEdge N w first i) + pathIndex N w first i = first+i := by
  obtain ⟨s, t, h, he⟩ := step_at hi
  rw [pathEdge, pathIndex, ← he, h.outgoing_eq, h.outgoing_eq]
  have hb := index_le t
  rw [h.2, ← h.1] at hb
  exact ⟨edge_lt s, hb, rfl⟩

theorem traversal (h : first + L < offset w (4*N)) :
    Freeze.Traversal N L (length w) (pathEdge N w first) (pathIndex N w first) :=
  Freeze.Traversal.from_stamp (offset_strictMono w) (offset_succ w)
    (fun i hi => (path_spec (first := first) (i := i) (N := N) (w := w) (by omega)).1)
    (fun i hi => (path_spec (first := first) (i := i) (N := N) (w := w) (by omega)).2.1)
    (fun i hi => (path_spec (first := first) (i := i) (N := N) (w := w) (by omega)).2.2)

end Kirchhoff.Cascade.Trial
