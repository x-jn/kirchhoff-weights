module

public import Damping.TransferTrace
public import Damping.TransferAlign
public import Weights.OldTame

@[expose] public section

/-!
# Reading the short-arc comparisons in the common physical parameters

The parameter set is a subset of the stiffness-energy plane. It can
be the neighborhood used for the coupled reference family. The two
parameters at a middle are allowed to differ.
-/

noncomputable section
namespace Damping.Transfer.Modal

open Damping.Arcs Damping.Waits
open Kirchhoff.Unified.Stage (radius)
open Kirchhoff.Weights.Old (Period Readings)
open Finset Real

variable {ι : Type*} {Q : Set (ℝ × ℝ)}

structure Guide (ι : Type*) (Q : Set (ℝ × ℝ)) where
  source : ℕ → Q
  arrive : ℕ → Q
  deviation : ℕ → ℝ
  targetError : ℕ → ℝ
  idealFreq : ℕ → ι → ℝ
  y : ℕ → Q → ι → ℝ → ℝ
  w : ℕ → Q → ι → ℝ → ℝ
  duration : ℕ → Q → ℝ
  low : ℕ → ι
  center : ℕ → ℝ
  width : ℕ → ℝ
  sign : ℕ → ℝ

namespace Guide

variable [DecidableEq ι]

def period (X : Guide ι Q) (F : Trace ι) (u : ℕ) (q : Q) :=
  Period.ofPhysical (stiffness (F.active u) q.val.1 (X.y u q)) (X.duration u q)

def readings (X : Guide ι Q) (F : Trace ι) (a R : ℝ) (S H : ℕ → ℝ) (p : ℕ → ℕ) :
    Readings Q where
  arc u := physical (F.coefficient u) (F.duration u)
  guide u := X.period F u (X.source u)
  source := X.source
  arrive := X.arrive
  deviation := X.deviation
  sigma := F.sigma a R S H p

def chart (X : Guide ι Q) (u : ℕ) (q : Q) (i : ι) :=
  (X.y u q i (X.duration u q), X.w u q i (X.duration u q))

def error (X : Guide ι Q) (v : ℕ → ℝ) (u : ℕ) :=
  X.deviation u + v u + (dist (X.source u) (X.arrive u) +
    dist (X.arrive u) (X.source (u+1))) + X.targetError u

/-- The local comparison data in a section. Only the two prescribed
states enter the discrepancy bounds. No actual stiffness or endpoint
comparison is a hypothesis. -/
structure AtStep (X : Guide ι Q) (F : Trace ι) (a R C J T m : ℝ)
    (U S H : ℕ → ℝ) (p : ℕ → ℕ) (n u : ℕ) : Prop where
  source : (X.source u).val = F.param u u
  target : u+1 < n → (X.arrive u).val = F.param u (u+1)
  nonneg : 0 ≤ X.deviation u
  next : 0 ≤ X.targetError u
  low : X.low u ∈ F.active u
  ideal : Bounded (F.active u) (X.source u).val.1 C T 0 0 (X.idealFreq u) 0
    (X.y u (X.source u)) (X.w u (X.source u))
  initial : ∀ i ∈ F.active u,
    Arcs.deviation (F.x u) (F.v u) (X.y u (X.source u)) (X.w u (X.source u)) i ≤
      J * X.deviation u
  rounded : ∀ i ∈ F.active u, |relative a R (nodeGen S H p u) F.frequency i - X.idealFreq u i| ≤
    J * radius a R U S H p u
  actualHit : Hit T (X.center u) (X.width u) (X.sign u) m
    (relative a R (nodeGen S H p u) F.frequency (X.low u))
    (F.x u (X.low u)) (F.v u (X.low u)) (F.duration u)
  idealHit : Hit T (X.center u) (X.width u) (X.sign u) m (X.idealFreq u (X.low u))
    (X.y u (X.source u) (X.low u)) (X.w u (X.source u) (X.low u)) (X.duration u (X.source u))
  prescribed : u+1 < n → F.x (u+1) (X.low u) 0 = 0
  orientation : u+1 < n → 1 ≤ C * (X.sign u * F.v (u+1) (X.low u) 0)
  targetChart : u+1 < n → ∀ i ∈ (F.active u).erase (X.low u),
    ‖(F.x (u+1) i 0, F.v (u+1) i 0) - X.chart u (X.arrive u) i‖ ≤ X.targetError u
  smooth : u+1 < n → ∀ i ∈ (F.active u).erase (X.low u),
    ‖X.chart u (X.arrive u) i - X.chart u (X.source u) i‖ ≤ J * dist (X.source u) (X.arrive u)

variable {F : Trace ι} {X : Guide ι Q} {a R B L C J T m ε κ : ℝ}
variable {U S H : ℕ → ℝ} {p : ℕ → ℕ} {u n : ℕ}

theorem AtStep.orientation_sum (h : X.AtStep F a R C J T m U S H p n u)
    (hf : F.Valid a R B L C T ε U S H p n) (hu : u+1 < n) :
    1 ≤ C * |F.v (u+1) (X.low u) 0 + F.v u (X.low u) (F.duration u)| := by
  have hu' := Nat.lt_of_succ_lt hu
  have hb := hf.box u hu'
  have hr := hb.rel (hf.active u hu' h.low)
  have hs := h.actualHit.margin.trans_le
    (h.actualHit.sign_speed _ (Set.Ioo_subset_Icc_self h.actualHit.arrival))
  rw [mul_left_comm] at hs
  have hv := pos_of_mul_pos_right hs hr.le
  rw [← h.actualHit.toGate.abs_mul, mul_add]
  exact (h.orientation hu).trans (mul_le_mul_of_nonneg_left
    ((le_add_of_nonneg_right hv.le).trans (le_abs_self _)) (zero_le_one.trans hb.one))

theorem AtStep.change (h : X.AtStep F a R C J T m U S H p n u)
    (hu : u+1 < n) :
    ‖F.param u (u+1) - F.param u u‖ = dist (X.source u) (X.arrive u) := by
  rw [← h.target hu, ← h.source, ← dist_eq_norm, dist_comm]
  rfl

theorem AtStep.previous (h : X.AtStep F a R C J T m U S H p n u)
    (hu : u+1 < n) (i : ι) (hi : i ∈ (F.active u).erase (X.low u)) :
    amp (F.x (u+1) i 0 - X.y u (X.source u) i (X.duration u (X.source u)))
      (F.v (u+1) i 0 - X.w u (X.source u) i (X.duration u (X.source u))) ≤
      X.targetError u + J * dist (X.source u) (X.arrive u) :=
  (norm_sub_le_norm_sub_add_norm_sub _ (X.chart u (X.arrive u) i) _).trans
    (add_le_add (h.targetChart hu i hi) (h.smooth hu i hi))

theorem AtStep.weight (h : X.AtStep F a R C J T m U S H p n u) :
    (X.readings F a R S H p).weight (radius a R U S H p) u ≤
      X.error (radius a R U S H p) u :=
  le_add_of_nonneg_right h.next

theorem tame_weight (hs : ∀ u < n, X.AtStep F a R C J T m U S H p n u)
    (ht : ∑ u ∈ range n, X.error (radius a R U S H p) u ≤ κ) :
    ∑ u ∈ range n, (X.readings F a R S H p).weight (radius a R U S H p) u ≤ κ :=
  (sum_le_sum fun _ hu => (hs _ (mem_range.mp hu)).weight).trans ht

end Guide
end Damping.Transfer.Modal
