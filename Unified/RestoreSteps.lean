module

public import Unified.RestorePassage

@[expose] public section

/-!
# Assembling independently stopped steps

The source of a step and its right neighbor are unique. A choice of
solutions with any auxiliary stepwise estimates can therefore be read
as one chronological family with exactly those estimates.
-/

noncomputable section
namespace Kirchhoff.Unified.Stage.Restore.Clock

open Cascade Damping.Arcs Set

variable {σ : Type} {p M : ℕ} [NeZero p] (c : Clock σ p M)

theorem source_unique {e f : Fin M} {i j : c.Time e} {u v : c.Time f}
    (hj : j.val = i.val+1) (hv : v.val = u.val+1)
    (h : c.stamp e i = c.stamp f u) : e = f := by
  apply Fin.ext
  have hf := c.owner_eq (c.stamp_mem e i).1 (c.stamp_lt hj)
  rw [h] at hf
  exact hf.symm.trans (c.owner_eq (c.stamp_mem f u).1 (c.stamp_lt hv))

theorem source_lt (e : Fin M) {i j : c.Time e} (hj : j.val = i.val+1) :
    c.stamp e i < c.N :=
  (c.stamp_lt hj).trans_le (c.strict.monotone e.isLt)

/-- Step data with no choice of output outside the source support. -/
structure Segment (a R β : ℝ) (ω δ : Label → ℝ) (ε T τ w m : ℕ → ℝ)
    (z : c.Path) (s : ℕ) (x v : Label → ℝ → ℝ) (D : ℝ) : Prop where
  solve : IsArc (support M) β (fun l => ω l / c.unit a R s)
    (c.drag a R δ s) x v (Icc 0 (T s))
  start : ∀ l ∈ support M, (x l 0,v l 0) = c.state β ε z s l
  stop : Hit (T s) (τ s) (w s) (ε (s+1)) (m s) (ω (c.omitted (s+1)) / c.unit a R s)
    (x (c.omitted (s+1))) (v (c.omitted (s+1))) D

variable {c} {a R β : ℝ} {ω δ : Label → ℝ} {ε T τ w m : ℕ → ℝ}
    {X : Type*} {z : X → c.Path} {Y : X → Run}

theorem Passage.segment (h : c.Passage a R β ω δ ε T τ w m z Y)
    (t : X) {s : ℕ} (hs : s < c.N) :
    c.Segment a R β ω δ ε T τ w m (z t) s ((Y t).x s) ((Y t).v s) ((Y t).D s) := by
  obtain ⟨h₁,h₂⟩ := h.launch t s hs
  rw [h.time t] at h₁
  exact ⟨h₁,h₂,h.hit t s hs⟩

theorem assemble (P : X → ∀ e : Fin M, c.Time e → c.Time e →
      (Label → ℝ → ℝ) → (Label → ℝ → ℝ) → ℝ → Prop)
    (h : ∀ t e (i j : c.Time e), j.val = i.val+1 → ∃ x v D,
      c.Segment a R β ω δ ε T τ w m (z t) (c.stamp e i) x v D ∧ P t e i j x v D) :
    ∃ Y : X → Run, c.Passage a R β ω δ ε T τ w m z Y ∧
      ∀ t e (i j : c.Time e), j.val = i.val+1 →
        P t e i j ((Y t).x (c.stamp e i)) ((Y t).v (c.stamp e i)) ((Y t).D (c.stamp e i)) := by
  have hs (t : X) (s : ℕ) : ∃ x v D,
      (s < c.N → c.Segment a R β ω δ ε T τ w m (z t) s x v D) ∧
      (c.N ≤ s → D = 0 ∧ x = 0 ∧ v = 0) ∧
      ∀ e (i j : c.Time e), j.val = i.val+1 → c.stamp e i = s → P t e i j x v D := by
    by_cases hlt : s < c.N
    · obtain ⟨e,i,j,rfl,hj⟩ := c.locate hlt
      obtain ⟨x,v,D,hx,hp⟩ := h t e i j hj
      refine ⟨x,v,D,fun _ => hx,fun hs => (not_le.mpr hlt hs).elim,?_⟩
      intro f u v' hv he
      have hfe := c.source_unique hv hj he
      subst f
      have hu := c.stamp_injective e he
      subst u
      have hv' : v' = j := Subtype.ext (hv.trans hj.symm)
      exact hv'.symm ▸ hp
    · refine ⟨0,0,0,fun hs => (hlt hs).elim,fun _ => ⟨rfl,rfl,rfl⟩,?_⟩
      intro e i j hj he
      exact (hlt (he ▸ c.source_lt e hj)).elim
  choose x v D ht using hs
  refine ⟨fun t => ⟨T,x t,v t,D t⟩,⟨?_,fun _ => rfl,?_,?_⟩,?_⟩
  · intro t s hs
    exact ⟨((ht t s).1 hs).solve,((ht t s).1 hs).start⟩
  · exact fun t s hs => ((ht t s).1 hs).stop
  · exact fun t s hs => (ht t s).2.1 hs
  · exact fun t e i j hj => (ht t _).2.2 e i j hj rfl

end Kirchhoff.Unified.Stage.Restore.Clock
