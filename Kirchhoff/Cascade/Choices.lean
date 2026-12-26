module

public import Kirchhoff.Cascade.Exclusions
public import Kirchhoff.Cascade.Gap
public import Kirchhoff.Cascade.Period
public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public section

set_option linter.concreteInstances false

/-!
# From excluded frequencies to chronological waits

For every passive label the period at a marked orbit is taken in the same
physical phase coordinates on its two incident edges. This file links the
actual transfer of the passive equation to the finite list of admissible
elliptic operators and then chooses the waits.
-/

noncomputable section

namespace Kirchhoff.Cascade.Factors

open Elliptic Module Set

abbrev Phase := EuclideanSpace ℝ (Fin 2)

/-- Matrix action on the Euclidean phase plane, with its operator norm. -/
def asOp (M : Matrix (Fin 2) (Fin 2) ℝ) : Op Phase :=
  M.toEuclideanLin.toContinuousLinearMap

@[simp] theorem tr_asOp (M : Matrix (Fin 2) (Fin 2) ℝ) :
    tr (asOp M) = M.trace :=
  M.trace_toLin_eq (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis

@[simp] theorem det_asOp (M : Matrix (Fin 2) (Fin 2) ℝ) :
    LinearMap.det (asOp M).toLinearMap = M.det :=
  LinearMap.det_toLin (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis M

theorem asOp_apply (M : Matrix (Fin 2) (Fin 2) ℝ) (v : Phase) :
    (asOp M v).ofLp = M.mulVec v.ofLp := rfl

/-- Full transfer on a marked period. -/
def periodOp (P : ℝ → ℝ) (T ρ : ℝ) : Op Phase := asOp (Hill.transfer P T ρ)

theorem tr_periodOp {P : ℝ → ℝ} {T : ℝ} (hc : ContinuousOn P (Icc 0 T))
    (ht : 0 ≤ T) (ρ : ℝ) : tr (periodOp P T ρ) = Hill.trace P T ρ :=
  (tr_asOp _).trans (Hill.trace_transfer hc ht ρ)

theorem det_periodOp {P : ℝ → ℝ} {T : ℝ} (hc : ContinuousOn P (Icc 0 T))
    (ht : 0 ≤ T) (ρ : ℝ) : LinearMap.det (periodOp P T ρ).toLinearMap = 1 :=
  (det_asOp _).trans (Hill.det_transfer hc ht ρ)

def hyper (U : Label → ℕ → Op Phase) (i : Label) (m : ℕ) : Prop := 2 < |tr (U i m)|

theorem elliptic_of_not_hyper {U : Op Phase} (hd : LinearMap.det U.toLinearMap = 1)
    (hn : ∀ q : ℚ, tr U ≠ 2 * Real.cos (Real.pi * (q : ℝ))) (h : ¬ 2 < |tr U|) :
    Hyp U := by
  have hp : tr U ≠ 2 := by simpa using hn 0
  have hm : tr U ≠ -2 := by simpa using hn 1
  obtain ⟨hl, hu⟩ := abs_le.mp (not_lt.mp h)
  exact ⟨hd, abs_lt.mpr ⟨lt_of_le_of_ne hl hm.symm, lt_of_le_of_ne hu hp⟩⟩

variable {p K : ℕ} [NeZero p] {a f g : ℝ}
variable {σ : Type*} {b : Values p}
variable {P C : σ → EdgeData → ℝ → ℝ} {T : σ → EdgeData → ℝ}

/-- Each actual half-stay uses its edge's full physical period. Both halves
of an interior mark refer to the same operator `U i m`. The associated
profiles can have different normalized durations at a change of generation. -/
def MarkedPeriods (a f g : ℝ) (K : ℕ) (b : Values p)
    (P : σ → EdgeData → ℝ → ℝ) (T : σ → EdgeData → ℝ) (U : Label → ℕ → Op Phase) : Prop :=
  ∀ i r, r / 2 ∈ bands K i →
    let e := edgeData a f g b (r / 2)
    ∃ s, ContinuousOn (P s e) (Icc 0 (T s e)) ∧ 0 < T s e ∧
      U i (halfMark r) = periodOp (P s e) (T s e) (localFreq a f g b (r / 2) i)

variable {U : Label → ℕ → Op Phase}

/-- Exclusion and the determinant identity hold on every half-stay, including
a terminal half whose other incident edge is no longer passive. -/
theorem Excludes.half {i : Label} {r : ℕ}
    (h : Excludes a f g K b P T C) (hu : MarkedPeriods a f g K b P T U)
    (hr : r / 2 ∈ bands K i) :
    LinearMap.det (U i (halfMark r)).toLinearMap = 1 ∧
      ∀ q : ℚ, tr (U i (halfMark r)) ≠ 2 * Real.cos (Real.pi * (q : ℝ)) := by
  obtain ⟨s, hc, ht, he⟩ := hu i r hr
  rw [he, tr_periodOp hc ht.le]
  exact ⟨det_periodOp hc ht.le _, h.trace_ne s hr⟩

/-- A single finite elliptic operator list covers every half of every band.
This conclusion concerns all generations, prior to the choice of waits. -/
theorem Excludes.elliptic_list [Finite σ] (h : Excludes a f g K b P T C)
    (ha : 0 < a) (hu : MarkedPeriods a f g K b P T U) :
    ∃ S : Finset (Op Phase), (∀ A ∈ S, Hyp A) ∧
      (∀ A ∈ S, ∀ q : ℚ, tr A ≠ 2 * Real.cos (Real.pi * (q : ℝ))) ∧
      ∀ i r, r / 2 ∈ bands K i → ¬hyper U i (halfMark r) → U i (halfMark r) ∈ S := by
  let S := {A : Op Phase | ∃ i r, r / 2 ∈ bands K i ∧
    ¬hyper U i (halfMark r) ∧ U i (halfMark r) = A}
  have hS : S.Finite := by
    apply (finite_templates ha f g b K (fun s e => periodOp (P s e) (T s e))).subset
    rintro _ ⟨i, r, hr, _, rfl⟩
    obtain ⟨s, _, _, he⟩ := hu i r hr
    exact ⟨s, i, r/2, hr, he.symm⟩
  refine ⟨hS.toFinset, ?_, ?_, fun i r hr hn =>
    hS.mem_toFinset.mpr ⟨i, r, hr, hn, rfl⟩⟩
  · intro A hA
    obtain ⟨i, r, hr, hn, rfl⟩ := hS.mem_toFinset.mp hA
    obtain ⟨hd, he⟩ := h.half hu hr
    exact elliptic_of_not_hyper hd he hn
  · intro A hA
    obtain ⟨i, r, hr, _, rfl⟩ := hS.mem_toFinset.mp hA
    exact (h.half hu hr).2

/-- The quantitative elliptic-gap estimate now has a threshold fixed before
any wait or integer rounding scale. It uses the actual common period twice. -/
theorem Excludes.simultaneous [Kirchhoff.Cascade.Growth] [Finite σ] (h : Excludes a f g K b P T C)
    (ha : 0 < a) (hu : MarkedPeriods a f g K b P T U) :
    ∃ c : ℝ, 0 < c ∧ ∀ (v : Incoming Phase) (w : Outgoing Phase) (J₀ : ℕ), ∃ n : ℕ → ℕ,
      (∀ m, n m ∈ Finset.Icc (Waiting.base J₀ m) (Waiting.base J₀ m + 2 * (2 * K + 1))) ∧
      (∀ m, ∀ t ∈ waitingTests K (hyper U) m, Crosses c (fun m t => U t.1 m) v w n m t) ∧
      (∀ N m, ∀ t ∈ finiteTests K N (hyper U) m, Crosses c (fun m t => U t.1 m) v w n m t) := by
  obtain ⟨S, hs, hn, hmem⟩ := h.elliptic_list ha hu
  have hdim : finrank ℝ Phase = 2 := by simp [Phase]
  obtain ⟨c, hc, hchoose⟩ := Elliptic.simultaneous K hdim S hs hn
  refine ⟨c, hc, hchoose (hyper U) (fun m t => U t.1 m) ?_⟩
  intro m t ht
  have hw := mem_waitingTests.mp ht
  have he : halfMark (2 * m) = m := by unfold halfMark; omega
  have hb : 2 * m / 2 ∈ bands K t.1 := by
    rw [show 2 * m / 2 = m by omega]
    exact hw.both_halves.2.2
  simpa only [he] using hmem t.1 (2*m) hb (by rw [he]; exact hw.mark_elliptic)


/-- Common physical coefficient and period at each mark. -/
def physicalPeriods (a f g : ℝ) (b : Values p) (c : ℕ → ℝ → ℝ) (τ : ℕ → ℝ)
    (i : Label) (m : ℕ) : Op Phase := periodOp (c m) (τ m) (Ω a f g b i)

/-- At a join, the generation scale changes the period length, coefficient
and passive frequency together. The period transfer itself is unchanged.
This works even if the incident edges have different active dimensions. -/
theorem markedPeriods_of_common (ha : 0 < a) (c : ℕ → ℝ → ℝ) (τ : ℕ → ℝ)
    (hc : ∀ m, Continuous (c m)) (ht : ∀ m, 0 < τ m)
    (hcommon : ∀ r : ℕ,
      let d := a ^ (r / 2 / 4)
      let e := edgeData a f g b (r / 2)
      ∃ s, P s e = (fun t => c (halfMark r) (t / d)) ∧ T s e = d * τ (halfMark r)) :
    MarkedPeriods a f g K b P T (physicalPeriods a f g b c τ) := by
  intro i r _
  obtain ⟨s, hs, hs'⟩ := hcommon r
  have hd := pow_pos ha (r / 2 / 4)
  refine ⟨s, ?_, ?_, ?_⟩
  · rw [hs]
    exact ((hc _).comp (continuous_id.div_const _)).continuousOn
  · rw [hs']
    exact mul_pos hd (ht _)
  · rw [hs, hs', localFreq, inv_mul_eq_div]
    exact congrArg asOp (Hill.transfer_rescale (hc _).continuousOn (ht _).le hd _).symm

end Kirchhoff.Cascade.Factors
