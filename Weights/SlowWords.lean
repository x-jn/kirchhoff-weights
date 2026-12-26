module

public import Weights.SlowBoxes

@[expose] public section

/-! Applying the uniform word bounds to the actual order of hits in a bilateral path. -/

noncomputable section

namespace Kirchhoff.Weights.WordTransfer

open Hyperbolic Set Slow
open Itinerary hiding Point
open Slow.Section (Side)
open Slow.PhysicalLift (Order)
open Slow.Coordinates (Point)
open Slow.TripleFlight (initial Orbit)
open Certificate.Symbolic (AllRows)
open Certificate.Physical (cycleNode cycleNode_eq cycleNode_mem)

variable {σ : Order} {s : Side} {B r ε : ℝ} {c : ℤ → Word} {x : ℤ → Point}

structure Inside (c : ℤ → Word) (B : ℝ) (x : ℤ → Point) : Prop where
  hit : ∀ i, Certificate.Section.InBox (labels c i) true (x i).1.1 (x i).1.2
  slow : ∀ i, ‖(x i).2‖ ≤ B

theorem label_word (c : ℤ → Word) (k : ℤ) {n : ℕ} (hn : n < (c k).hits) :
    labels c (start c k + n) = cycleNode (c k) n := by
  rw [cycleNode_eq hn, labels_get (σ := c) (n := start c k + n) (k := k)
    (by omega) (by rw [start_succ]; omega)]
  simp
  rfl

def wordSample (w : AllRows) (x : ℤ → Point) (c : ℤ → Word) (k : ℤ) (i : Node) : Point :=
  if i ∈ (c k).nodes then x (start c k + ((i.val - 1 : ℕ) : ℤ)) else (w.periodicPoint i, 0)

theorem wordSample_at (w : AllRows) (x : ℤ → Point) (c : ℤ → Word) (k : ℤ)
    {n : ℕ} (hn : n < (c k).hits) :
    wordSample w x c k (cycleNode (c k) n) = x (start c k + n) := by
  rw [wordSample, ite_eq_left (cycleNode_mem _ _), cycleNode_eq hn]
  erw [Word.val_node (c k) n hn]
  split
  · next he =>
      rw [he, Word.hits_a] at hn
      have : n = 0 := by omega
      simp [this]
  · simp

theorem Inside.mem (h : Inside c B x) (w : AllRows) (k : ℤ) :
    wordSample w x c k ∈ samples B := by
  intro i _
  by_cases hi : i ∈ (c k).nodes
  · obtain ⟨n,hn,rfl⟩ := List.mem_iff_getElem.mp hi
    have hn' : n < (c k).hits := hn
    erw [← cycleNode_eq hn']
    rw [wordSample_at w x c k hn']
    have hh := h.hit (start c k + n)
    rw [label_word c k hn'] at hh
    exact ⟨hh, by simpa [Metric.mem_closedBall] using h.slow (start c k + n)⟩
  · rw [wordSample, ite_eq_right hi]
    have hb := (norm_nonneg _).trans (h.slow 0)
    exact ⟨w.joined_inBox i, by simpa [Metric.mem_closedBall] using hb⟩

theorem product_congr {f g : ℕ → Entries} {n : ℕ} (h : ∀ i < n, f i = g i) :
    product ε f n = product ε g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [product, product, h n n.lt_succ_self, ih (fun i hi => h i (Nat.lt_succ_of_lt hi))]

def block (σ : Order) (s : Side) (r ε : ℝ) (x : ℤ → Point) (m : ℤ) (n : ℕ) : Entries :=
  product (detune s ε) (fun i => entries σ s r ε (x (m+i))) n

theorem Uniform.word (hu : Uniform σ s r B ε) (w : AllRows) (h : Inside c B x) (k : ℤ) :
    GoodEntries (detune s ε) (block σ s r ε x (start c k) (c k).hits) := by
  have he : wordEntries σ s r ε (wordSample w x c k) (c k) =
      block σ s r ε x (start c k) (c k).hits := by
    apply product_congr
    intro i hi
    exact congrArg (entries σ s r ε) (wordSample_at w x c k hi)
  rw [← he]
  exact hu _ _ (h.mem w k)

theorem Inside.mode_ne (h : Inside c B x) (ho : Orbit s r ε (labels c) x) (σ : Order) (n : ℤ) :
    mode (kept σ) (initial σ s ε (x n)) ≠ 0 := by
  rw [initial, mode_kept]
  cases s
  · change (x n).1 ≠ 0
    exact (Coordinates.sq_pos_iff _).mp (lt_trans (by norm_num) (h.hit n).high_pair)
  · intro he
    exact (ho.landing n).valid.positive.ne' (congrArg Prod.fst he)

end Kirchhoff.Weights.WordTransfer
