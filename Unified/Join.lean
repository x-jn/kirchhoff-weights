module

public import Damping.Arcs
public import Mathlib.Analysis.Calculus.Deriv.Comp

@[expose] public section

/-! # Joining consecutive arcs in physical time -/

noncomputable section
namespace Kirchhoff.Unified.Join

open Damping.Arcs Set Filter
open scoped Topology
variable {b : ℕ → ℝ} {N : ℕ}

theorem covers (hn : 0 < N) {t : ℝ} (ht : t ∈ Icc (b 0) (b N)) :
    ∃ j < N, t ∈ Icc (b j) (b (j+1)) := by
  induction N with
  | zero => omega
  | succ n ih =>
    by_cases h : b n ≤ t
    · exact ⟨n, Nat.lt_succ_self _, h, ht.2⟩
    have hn' : 0 < n := Nat.pos_of_ne_zero fun he => by
      rw [he] at h
      exact h ht.1
    obtain ⟨i, hi, hit⟩ := ih hn' ⟨ht.1, le_of_not_ge h⟩
    exact ⟨i, by omega, hit⟩

theorem paste {Y : Type*} (hb : Monotone b) (f : ℕ → ℝ → Y)
    (h : ∀ j, j+1 < N → f j (b (j+1)) = f (j+1) (b (j+1))) :
    ∃ u : ℝ → Y, ∀ j < N, EqOn u (f j) (Icc (b j) (b (j+1))) := by
  induction N with
  | zero => exact ⟨f 0, fun j hj => by omega⟩
  | succ n ih =>
    obtain ⟨u, hu⟩ := ih (fun j hj => h j (by omega))
    by_cases hn : n = 0
    · subst n
      exact ⟨f 0, fun j hj => by rw [show j = 0 by omega]; exact fun _ _ => rfl⟩
    refine ⟨fun t => if t ≤ b n then u t else f n t, ?_⟩
    intro j hj t ht
    change (if t ≤ b n then u t else f n t) = f j t
    by_cases hjn : j < n
    · rw [ite_eq_left (ht.2.trans (hb hjn))]
      exact hu j hjn ht
    have e : j = n := by omega
    subst j
    rcases ht.1.eq_or_lt with he|hlt
    · subst t
      rw [ite_eq_left le_rfl]
      cases n with
      | zero => contradiction
      | succ m =>
        exact (hu m (Nat.lt_succ_self _) ⟨hb (Nat.le_succ _),le_rfl⟩).trans
          (h m (Nat.lt_succ_self _))
    · exact ite_eq_right hlt.not_ge

theorem deriv_glue {f g : ℝ → ℝ} (hb : Monotone b) (hn : 0 < N)
    (h : ∀ j < N, ∀ t ∈ Icc (b j) (b (j+1)),
      HasDerivWithinAt f (g t) (Icc (b j) (b (j+1))) t) :
    ∀ t ∈ Icc (b 0) (b N), HasDerivWithinAt f (g t) (Icc (b 0) (b N)) t := by
  induction N with
  | zero => omega
  | succ n ih =>
    by_cases hn' : n = 0
    · subst n
      exact h 0 (by decide)
    have hl := ih (Nat.pos_of_ne_zero hn') (fun j hj => h j (by omega))
    have hr := h n (Nat.lt_succ_self _)
    intro t ht
    rcases lt_trichotomy t (b n) with hlt|he|hgt
    · refine (hl t ⟨ht.1,hlt.le⟩).mono_of_mem_nhdsWithin ?_
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hlt)]
        with s hs hs' using ⟨hs.1, le_of_lt hs'⟩
    · subst t
      have ha := hb (Nat.zero_le n)
      have hz := hb (Nat.le_succ n)
      rw [← Icc_union_Icc_eq_Icc ha hz]
      exact (hl _ ⟨ha,le_rfl⟩).union (hr _ ⟨le_rfl,hz⟩)
    · refine (hr t ⟨hgt.le,ht.2⟩).mono_of_mem_nhdsWithin ?_
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hgt)]
        with s hs hs' using ⟨le_of_lt hs', hs.2⟩

end Kirchhoff.Unified.Join
