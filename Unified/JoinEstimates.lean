module

public import Unified.JoinOrbit
public import Unified.JoinFill

@[expose] public section

/-! # Passive estimates on closed generations in physical time -/

noncomputable section
namespace Kirchhoff.Unified.Join
open Cascade.Frequencies Damping.Arcs Set Filter Kirchhoff.Duration

variable {ι : Type*} [DecidableEq ι] (e : ι ↪ ℕ) {β : ℝ} {ω δ A B : ι → ℝ}
  {N j n : ℕ} {b : ℕ → ℕ}

omit [DecidableEq ι] in
theorem nonneg_fill (hA : ∀ i, 0 ≤ A i) (k : ℕ) : 0 ≤ fill e A k := by
  by_cases h : k ∈ range e
  · obtain ⟨i, rfl⟩ := h
    simpa only [fill_apply] using hA i
  · exact (fill_off e A h).ge

omit [DecidableEq ι] in
theorem rapid_fill (h : ∀ q : ℕ, Summable (fun i => freq (e i) ^ q * A i)) (q : ℕ) :
    Summable (fun k => freq k ^ q * fill e A k) := by
  rw [fill_map e A (fun k y => freq k ^ q * y) (by simp), summable_fill_iff]
  exact h q

variable {C : Chain β ω δ n}

theorem prepared_one (M : C.Motion) (hn : 0 < n) {i : ι}
    (h : i ∈ C.I → C.x 0 i 0 ^ 2 + C.v 0 i 0 ^ 2 ≤ B i ^ 2) :
    modes e C.I M.X 0 (e i) ^ 2 + modes e C.I M.V 0 (e i) ^ 2 ≤ fill e B (e i) ^ 2 := by
  by_cases hi : i ∈ C.I
  · rw [modes_on e M.X hi, modes_on e M.V hi, fill_apply,
      (M.initial_cell hn hi).1, (M.initial_cell hn hi).2]
    exact h hi
  · simp [modes, hi, sq_nonneg]

variable {P : Finset ι}

theorem passive (M : C.Motion) (hA : ∀ i, 0 ≤ A i)
    (hb : StrictMono b) (h0 : b 0 = 0) (hN : n = b N) (hj : j < N)
    (h : ∀ s ∈ Finset.Ico (b j) (b (j+1)), ∀ i ∈ C.I, i ∉ P →
      ∀ u ∈ Icc 0 (C.D s), |C.x s i u| ≤ A i ∧ |C.v s i u| ≤ A i)
    {t : ℝ} (ht : t ∈ Icc (start (spans b C.step N) j) (start (spans b C.step N) (j+1)))
    {k : ℕ} (hk : k ∉ P.map e) :
    |modes e C.I M.X t k| ≤ fill e A k ∧ |modes e C.I M.V t k| ≤ fill e A k := by
  rw [start_spans h0 hj.le, start_spans h0 hj] at ht
  obtain ⟨s,hs,ht'⟩ := covers_in (c := start C.step) (hb (Nat.lt_succ_self j)) ht
  have hsn : s < n := (Finset.mem_Ico.mp hs).2.trans_le ((hb.monotone hj).trans_eq hN.symm)
  by_cases hmem : k ∈ C.I.map e
  · obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hmem
    have hni : i ∉ P := fun hh => hk (Finset.mem_map.mpr ⟨i,hh,rfl⟩)
    rw [modes_on e M.X hi, modes_on e M.V hi, fill_apply, (M.reads s hsn i hi t ht').1,
      (M.reads s hsn i hi t ht').2]
    exact h s hs i hi hni _ (C.localTime_mem hsn ht')
  · rw [modes_off e M.X hmem, modes_off e M.V hmem, abs_zero]
    exact ⟨nonneg_fill e hA _, nonneg_fill e hA _⟩

end Kirchhoff.Unified.Join
