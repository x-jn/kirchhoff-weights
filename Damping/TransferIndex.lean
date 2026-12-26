module

public import Unified.RestoreSteps

@[expose] public section

/-!
# A single reading at each outgoing step

At a shared node the lookup takes the inputs of the new edge. A second
lookup on the previous step retains the old edge for the closing
reading. The values placed beyond the terminal node cause no charges.
-/

noncomputable section
namespace Damping.Transfer.Modal

open Kirchhoff.Unified.Stage.Restore

variable {p M : ℕ} [NeZero p] {σ : Type} (cl : Clock σ p M) {A : Type*}

structure Location (cl : Clock σ p M) (s : ℕ) where
  edge : Fin M
  src : cl.Time edge
  dst : cl.Time edge
  index : cl.stamp edge src = s
  next : dst.val = src.val + 1

def locate (s : ℕ) (hs : s < cl.N) : Location cl s :=
  Classical.choice (by
    obtain ⟨e,i,k,he,hk⟩ := cl.locate hs
    exact ⟨e,i,k,he,hk⟩)

def collect (f : ∀ e, cl.Time e → cl.Time e → A) (a : A) (s : ℕ) : A :=
  if hs : s < cl.N then
    let z := locate cl s hs
    f z.edge z.src z.dst
  else a

theorem collect_at (f : ∀ e, cl.Time e → cl.Time e → A) (a : A)
    (e : Fin M) {i k : cl.Time e} (hk : k.val = i.val+1) :
    collect cl f a (cl.stamp e i) = f e i k := by
  have hs := cl.source_lt e hk
  rw [collect,dite_eq_left hs]
  obtain ⟨d,j,l,hj,hl⟩ := locate cl _ hs
  dsimp
  obtain rfl := cl.source_unique hl hk hj
  obtain rfl := cl.stamp_injective d hj
  obtain rfl : l = k := Subtype.ext (hl.trans hk.symm)
  rfl

def sourceAt (f : ∀ e, cl.Time e → A) (a : A) (s : ℕ) :=
  collect cl (fun e i _ => f e i) a (min s (cl.N-1))

def targetAt (f : ∀ e, cl.Time e → A) (a : A) (s : ℕ) :=
  if s+1 < cl.N then collect cl (fun e _ k => f e k) a s else sourceAt cl f a s

theorem source_at (f : ∀ e, cl.Time e → A) (a : A)
    (e : Fin M) {i k : cl.Time e} (hk : k.val = i.val+1) :
    sourceAt cl f a (cl.stamp e i) = f e i := by
  have hs := cl.source_lt e hk
  rw [sourceAt,min_eq_left (show cl.stamp e i ≤ cl.N-1 by omega)]
  exact collect_at cl _ _ e hk


theorem target_at (f : ∀ e, cl.Time e → A) (a : A)
    (e : Fin M) {i k : cl.Time e} (hk : k.val = i.val+1) (hs : cl.stamp e i + 1 < cl.N) :
    targetAt cl f a (cl.stamp e i) = f e k := by
  rw [targetAt,ite_eq_left hs]
  exact collect_at cl _ _ e hk

theorem terminal_at (f : ∀ e, cl.Time e → A) (a : A) {s : ℕ} (hs : s+1 = cl.N) :
    targetAt cl f a s = sourceAt cl f a s ∧ sourceAt cl f a (s+1) = sourceAt cl f a s := by
  rw [targetAt,ite_eq_right (not_lt.mpr hs.ge)]
  simp only [sourceAt,← hs,Nat.add_sub_cancel,min_eq_right (Nat.le_succ s),min_self,and_self]

end Damping.Transfer.Modal

