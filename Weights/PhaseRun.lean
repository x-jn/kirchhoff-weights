module

public import Weights.PhaseCarry

@[expose] public section

/-!
# Infinite iteration of corrected models

The construction keeps the count at each previous edge and uses the
same terminal sequence of extras to state all finite tests. The state
space of the nonlinear construction can depend on the stage.
-/

noncomputable section

namespace Kirchhoff.Weights.Phase

open Cascade Cascade.Directions Unified.Stage Finset

variable {X : ℕ → Type*} {K M : ℕ} {r : HalfStay.Route} {S H D : ℕ → ℝ} {η : ℝ}
    {e f : ℕ → ℕ} {T : Label → ℕ → Op}

def StablePath (r : HalfStay.Route) (S H : ℕ → ℝ) (e : ℕ → ℕ) (K : ℕ)
    (T : ℕ → Label → ℕ → Op) (η : ℝ) (D : ℕ → ℝ) : Prop :=
  (∀ M, RoutePass r S H e (T M) K M (reserve η D M)) ∧
  (∀ M, NewPass K r.H M (scores r S H e (T (M+1))) (3*η-D M)) ∧
  (∀ M, Close K r.H M (scores r S H e (T M)) (scores r S H e (T (M+1))) (D M)) ∧
  (∀ M, OldSteps S H e K M (T M) (T (M+1)) (D M))

theorem same_scores (he : ∀ j < M, e j = f j) :
    ∀ i a b, MarkTest K r.H i a b → b ≤ M →
      scores r S H e T i a b = scores r S H f T i a b :=
  cutScore_prefix (fun _ h => out_agree he h) (fun _ h => in_agree he h)
    (fun _ _ _ _ _ _ _ _ => rfl)

variable (ok : ∀ M, (ℕ → ℕ) → X M → Prop)
    (link : ∀ M, (ℕ → ℕ) → X M → ℕ → X (M+1) → Prop)
    (transfer : ∀ M, X M → Label → ℕ → Op)

def Advance (r : HalfStay.Route) (S H : ℕ → ℝ) (K : ℕ) (η : ℝ) (D : ℕ → ℝ)
    (M : ℕ) (e : ℕ → ℕ) (x : X M) : Prop :=
  ∃ (n : ℕ) (y : X (M+1)), n ∈ window S H K M ∧
    ok (M+1) (schedule S H e M n) y ∧ link M e x n y ∧
    Carries r S H e (schedule S H e M n) K M (transfer M x) (transfer (M+1) y) η D

theorem iterate (initial : X 0) (hinit : ok 0 0 initial)
    (advance : ∀ M e x, ok M e x → (∀ j, e j ≤ width K) →
      RoutePass r S H e (transfer M x) K M (reserve η D M) →
      Advance ok link transfer r S H K η D M e x) :
    ∃ (e : ℕ → ℕ) (u : ℕ → ℕ → ℕ) (x : ∀ M, X M),
      u 0 = 0 ∧ x 0 = initial ∧ (∀ j, e j ≤ width K) ∧
      (∀ M, (∀ j, u M j ≤ width K) ∧ (∀ j < M, u M j = e j) ∧
        u (M+1) = schedule S H (u M) M (outgoing S H e M) ∧
        ok M (u M) (x M) ∧ link M (u M) (x M) (outgoing S H e M) (x (M+1))) ∧
      StablePath r S H e K (fun M => transfer M (x M)) η D := by
  classical
  let Good (M : ℕ) := {z : (ℕ → ℕ) × X M //
    ok M z.1 z.2 ∧ (∀ j, z.1 j ≤ width K) ∧
    RoutePass r S H z.1 (transfer M z.2) K M (reserve η D M)}
  let start : Good 0 := ⟨(0,initial),hinit,fun _ => Nat.zero_le _,pass_zero K r.H _ _⟩
  have step (M : ℕ) (x : Good M) :
      ∃ (n : ℕ) (y : Good (M+1)), n ∈ window S H K M ∧
      y.val.1 = schedule S H x.val.1 M n ∧ link M x.val.1 x.val.2 n y.val.2 ∧
      Carries r S H x.val.1 y.val.1 K M (transfer M x.val.2)
        (transfer (M+1) y.val.2) η D := by
    obtain ⟨n,y,hn,hy,hlink,hc⟩ :=
      advance M _ _ x.property.1 x.property.2.1 x.property.2.2
    exact ⟨n,⟨(schedule S H x.val.1 M n,y),hy,propose_bounded x.property.2.1 hn,hc.1⟩,
      hn,rfl,hlink,hc⟩
  choose count next hstep using step
  let y := Nat.rec (motive := Good) start next
  let x (M : ℕ) := (y M).val.2
  let u (M : ℕ) := (y M).val.1
  let n (M : ℕ) := count M (y M)
  have hn M : n M ∈ window S H K M := (hstep M (y M)).1
  have hnext M : u (M+1) = schedule S H (u M) M (n M) := (hstep M (y M)).2.1
  have hlink M : link M (u M) (x M) (n M) (x (M+1)) := (hstep M (y M)).2.2.1
  have hc M : Carries r S H (u M) (u (M+1)) K M
      (transfer M (x M)) (transfer (M+1) (x (M+1))) η D := (hstep M (y M)).2.2.2
  obtain ⟨e,he,hb,hfix⟩ := fixed_clock hn hnext
  have hs (M : ℕ) := same_scores (r := r) (S := S) (H := H) (K := K)
    (T := transfer M (x M)) (hfix M).1
  refine ⟨e,u,x,rfl,rfl,hb,?_,?_,?_,?_,?_⟩
  · intro M
    rw [he]
    exact ⟨(y M).property.2.1,(hfix M).1,hnext M,(y M).property.1,hlink M⟩
  · intro M i a b t hy
    change _ ≤ |scores r S H e (transfer M (x M)) i a b|
    rw [← hs _ i a b t hy]
    exact (y M).property.2.2 i a b t hy
  · intro M i a t
    rw [← hs (M+1) i a _ t le_rfl]
    exact (hc M).2.1 i a t
  · intro M i a b t hy
    rw [← hs M i a b t hy,← hs (M+1) i a b t (by omega)]
    exact (hc M).2.2.1 i a b t hy
  · intro M i m hm s hl hu
    have hx := (mem_retained.mp hm).2
    rw [← (hfix M).2.1 m hx.le] at hl
    rw [← (hfix M).2.1 (m+1) hx] at hu
    exact (hc M).2.2.2 i m hm s hl hu

end Kirchhoff.Weights.Phase
