module

public import Weights.OldPath

@[expose] public section

/-!
# Uniform control on every interval of chronological nodes

Error accounting and the transfer product both use the same clipped
clock. In particular no error at a return is dropped when a generation
is cut short at either end of the path.
-/

noncomputable section

namespace Kirchhoff.Weights.Old

open Cascade Cascade.Products Gevrey.Averaging
open Cascade.PassiveTransfer (Op)
open Finset Real Period
open StageWeight (Waits Clock steps mark gen frequency short eps)

variable {M r a R α U ω : ℝ} {H : ℕ → ℝ} {extra : ℕ → ℕ}
variable {j k s t n l W K : ℕ} {L : Layout}

def first (L : Layout) (s t j i : ℕ) := clip s t (L.start (j+i))

namespace Data

def parts (D : Data) (L : Layout) (s t j i : ℕ) := D.slice L s t (j+i)

def transfer (D : Data) (a R ω : ℝ) (N : ℕ → ℕ) (k : ℕ) : Op :=
  (D.arc k).U (ω / frequency a R (gen N k))

variable {D : Data}

theorem parts_next (D : Data) (hL : L.Ordered) (s t j i : ℕ) :
    first L s t j (i+1) = first L s t j i + (D.parts L s t j i).length := by
  rw [first, ← Nat.add_assoc]
  exact (D.slice_length hL s t (j+i)).symm

theorem parts_join (D : Data) (hL : L.Ordered) (s t j i : ℕ) :
    joinCost (D.parts L s t j) i = 0 := by
  change |D.b (first L s t j (i+1) + 0) -
    D.b (first L s t j i + (D.parts L s t j i).length)| = 0
  rw [Nat.add_zero, D.parts_next hL, sub_self, abs_zero]

theorem parts_drift (D : Data) (hL : L.Ordered) (s t j n : ℕ) :
    ∑ i ∈ range n, (D.parts L s t j i).drift =
      ∑ k ∈ range (first L s t j n - first L s t j 0), D.e (first L s t j 0+k) := by
  have hm : Monotone (first L s t j) := monotone_nat_of_le_succ fun i => by
    rw [D.parts_next hL]
    exact Nat.le_add_right .. 
  induction n with
  | zero => rw [Nat.sub_self, sum_range_zero, sum_range_zero]
  | succ n ih =>
    have h₀ := hm (Nat.zero_le n)
    have he : first L s t j (n+1) - first L s t j 0 =
        (first L s t j n - first L s t j 0) + (D.parts L s t j n).length := by
      rw [D.parts_next hL]
      omega
    rw [sum_range_succ, ih, he, sum_range_add]
    apply congrArg (_ + ·)
    refine sum_congr rfl fun i _ => ?_
    rw [← Nat.add_assoc, Nat.add_sub_of_le h₀]
    rfl

theorem parts_error (D : Data) (hL : L.Ordered)
    (hstart : first L s t j 0 = s) (hend : first L s t j (n+1) = t) :
    totalError (D.parts L s t j) n = ∑ k ∈ range (t-s), D.e (s+k) := by
  rw [totalError, D.parts_drift hL, hstart, hend, sum_eq_zero (fun i _ =>
    D.parts_join hL s t j i), add_zero]

theorem parts_transfer (D : Data) (a R ω : ℝ)
    (hc : Clock a R H (steps a R H extra))
    (hstart : first (clockLayout a R H extra) s t j 0 = s)
    (hend : first (clockLayout a R H extra) s t j (n+1) = t) :
    generations (D.parts (clockLayout a R H extra) s t j) (relative a R ω j) n =
      segment (D.transfer a R ω (steps a R H extra)) s (t-s) := by
  let L := clockLayout a R H extra
  have ho := clock_ordered a R H extra
  have hf : ∀ i ≤ n, ∀ k < (D.parts L s t j i).length,
      D.transfer a R ω (steps a R H extra) (first L s t j i+k) =
        ((D.parts L s t j i).arc k).U (relative a R ω j i) := by
    intro i _ k hk
    have he := D.slice_length ho s t (j+i)
    change first L s t j i + (D.parts L s t j i).length = clip s t (L.start (j+i+1)) at he
    have hb := clip_interval (show clip s t (L.start (j+i)) ≤ first L s t j i+k from
      Nat.le_add_right _ _) (show first L s t j i+k < clip s t (L.start (j+i+1)) by omega)
    rw [transfer, clock_gen_of_bounds hc (j := j+i) hb.1 hb.2]
    rfl
  have h := flatten (D.transfer a R ω (steps a R H extra))
    (D.parts L s t j) (relative a R ω j) (first L s t j) (n := n)
    (fun i _ => D.parts_next ho s t j i) hf
  rw [show first L s t j 0 = s from hstart, show first L s t j (n+1) = t from hend] at h
  exact h

theorem Fits.restrict (h : D.Fits L M r s t) {s' t' : ℕ} (hs : s ≤ s') (ht : t' ≤ t) :
    D.Fits L M r s' t' :=
  ⟨fun k u v => h.actual k (hs.trans u) (v.trans_le ht),
    fun k u v => h.nonneg k (hs.trans u) (v.trans_le ht),
    fun j k u v => h.outValid j k (hs.trans u) (v.trans ht),
    fun j k u v => h.inValid j k (hs.trans u) (v.trans ht),
    fun j k u v => h.outMean j k (hs.trans u) (v.trans ht),
    fun j k u v => h.inMean j k (hs.trans u) (v.trans ht),
    fun j k u v => h.outMove j k (hs.trans u) (v.trans_le ht),
    fun j k u v => h.inMove j k (hs.trans u) (v.trans_le ht),
    fun j k u v => h.outNear j k (hs.trans u) (v.trans_le ht),
    fun j k u v => h.inNear j k (hs.trans u) (v.trans_le ht)⟩

theorem sub_drift (D : Data) (hn : ∀ k < n, 0 ≤ D.e k) (hst : s ≤ t) (htn : t ≤ n) :
    ∑ k ∈ range (t-s), D.e (s+k) ≤ ∑ k ∈ range n, D.e k := by
  have hp : 0 ≤ ∑ k ∈ range s, D.e k :=
    sum_nonneg fun k hk => hn k ((mem_range.mp hk).trans_le (hst.trans htn))
  refine (le_add_of_nonneg_left hp).trans ?_
  rw [← sum_range_add, Nat.add_sub_of_le hst]
  exact sum_le_sum_of_subset_of_nonneg (range_mono htn) (fun k hk _ => hn _ (mem_range.mp hk))

end Data

theorem first_start {N : ℕ → ℕ} (hc : Clock a R H N) (hst : s ≤ t)
    (hL : ∀ j, L.start j = mark N (4*j)) :
    first L s t (gen N s) 0 = s := by
  rw [first, Nat.add_zero, hL, clip, max_eq_left (clock_start_le hc s), min_eq_right hst]

theorem first_end {N : ℕ → ℕ} (hc : Clock a R H N) (hst : s ≤ t)
    (hL : ∀ j, L.start j = mark N (4*j)) :
    first L s t (gen N s) (gen N t - gen N s+1) = t := by
  rw [first, ← Nat.add_assoc, Nat.add_sub_of_le (hc.gen_mono hst), hL, clip]
  exact min_eq_left ((clock_before_next hc t).le.trans (le_max_right _ _))

end Kirchhoff.Weights.Old
