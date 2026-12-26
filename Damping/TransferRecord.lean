module

public import Damping.TransferGate

@[expose] public section

/-!
# A trial comparison from signed section data

The source bound is on retained coordinates only. The received chart
is read at the parameter of the prescribed next state on the earlier
edge. Neither bound involves a trajectory at the actual hit.
-/

noncomputable section
namespace Damping.Transfer.Modal

open Damping.Arcs Damping.Waits
open Kirchhoff.Unified.Stage (radius)
open Kirchhoff.Weights.Old (pairOf)
open Finset

variable {ι : Type*} [DecidableEq ι] {Q : Set (ℝ × ℝ)}

structure Entry (w : Row ι) (F : Trace ι) (u : ℕ) (q : Q)
    (a R J ε : ℝ) (U S H : ℕ → ℝ) (p : ℕ → ℕ) : Prop where
  active : F.active u = univ.map w.place
  source : q.val = F.param u u
  nonneg : 0 ≤ ε
  zero : F.x u (w.place w.entry) 0 = 0
  sign : 0 ≤ F.v u (w.place w.entry) 0
  distance : ∀ i, i ≠ w.entry →
    ‖(F.x u (w.place i) 0,F.v u (w.place i) 0) - pairOf (w.state q) i‖ ≤ ε
  frequency : ∀ i, |relative a R (nodeGen S H p u) F.frequency (w.place i) - w.h i| ≤
    J * radius a R U S H p u

structure Exit (w : Row ι) (F : Trace ι) (u : ℕ) (q : Q) (C ε : ℝ) : Prop where
  target : q.val = F.param u (u+1)
  zero : F.x (u+1) (w.place w.exit) 0 = 0
  sign : 1 ≤ C * F.v (u+1) (w.place w.exit) 0
  distance : ∀ i, i ≠ w.exit →
    ‖(F.x (u+1) (w.place i) 0,F.v (u+1) (w.place i) 0) -
      pairOf (w.node q (w.index+1)) i‖ ≤ ε

variable {F : Trace ι} {w : Row ι} {q t : Q} {n u : ℕ}
    {a R B L C T m J D δ ε ε₀ : ℝ} {U S H : ℕ → ℝ} {p : ℕ → ℕ}

theorem Entry.initial (h : Entry w F u q a R J ε U S H p)
    (hr : w.Regular Q C T J m D δ)
    (hf : F.Valid a R B L C T ε₀ U S H p n) (hu : u < n) :
    ∀ i ∈ F.active u, deviation (F.x u) (F.v u) (w.y q) (w.v q) i ≤ J*ε :=
  hr.initial h.active q (hf.full hu) (hf.split hu) sdiff_disjoint (hf.card u hu)
    h.source h.zero h.sign h.nonneg h.distance

theorem Entry.rounded (h : Entry w F u q a R J ε U S H p) :
    ∀ i ∈ F.active u, |relative a R (nodeGen S H p u) F.frequency i - w.rate i| ≤
      J * radius a R U S H p u := by
  intro i hi
  rw [h.active,mem_map] at hi
  obtain ⟨i,_,rfl⟩ := hi
  rw [w.rate_at]
  exact h.frequency i

theorem Entry.step {rows : ℕ → Row ι} {q₀ t₀ : ℕ → Q} {x y : ℕ → ℝ}
    (h : Entry (rows u) F u (q₀ u) a R J (x u) U S H p)
    (hr : (rows u).Regular Q C T J m D δ)
    (hf : F.Valid a R B L C T ε₀ U S H p n) (hu : u < n) (hy : 0 ≤ y u)
    (he : u+1 < n → Exit (rows u) F u (t₀ u) C (y u))
    (hh : let i := (rows u).place (rows u).exit
      Hit T ((rows u).time (q₀ u)) δ 1 m (relative a R (nodeGen S H p u) F.frequency i)
        (F.x u i) (F.v u i) (F.duration u)) :
    (guide rows q₀ t₀ x y δ).AtStep F a R C J T m U S H p n u := by
  refine ⟨h.source,fun hv => (he hv).target,h.nonneg,hy,
    Row.active h.active (rows u).exit,hr.ideal h.active (q₀ u),
    h.initial hr hf hu,h.rounded,hh,hr.hit (q₀ u),fun hv => (he hv).zero,?_,?_,?_⟩
  · intro hv
    simpa only [guide,one_mul] using (he hv).sign
  · intro hv i hi
    obtain ⟨hi',hi⟩ := mem_erase.mp hi
    rw [h.active,mem_map] at hi
    obtain ⟨i,_,rfl⟩ := hi
    simp only [Guide.chart,guide,(rows u).arrival _ (hr.orbit _ (t₀ u).property)]
    exact (he hv).distance i (fun e => hi' (congrArg (rows u).place e))
  · intro _ i hi
    obtain ⟨hi',hi⟩ := mem_erase.mp hi
    rw [h.active,mem_map] at hi
    obtain ⟨i,_,rfl⟩ := hi
    simp only [Guide.chart,guide,(rows u).arrival _ (hr.orbit _ (t₀ u).property),
      (rows u).arrival _ (hr.orbit _ (q₀ u).property)]
    rw [dist_comm]
    exact hr.target_change (t₀ u) (q₀ u) i (fun e => hi' (congrArg (rows u).place e))

end Damping.Transfer.Modal
