module

public import Kirchhoff.Cascade.Frequencies
public import Kirchhoff.Analysis.TerminalData

@[expose] public section

/-!
# Frequency packets for the limit and for the terminal offsets

A generation slot consists of the two sine indices carrying its labels.
Each whole generation uses two adjacent slots. The offsets count only
completed generations and therefore exclude both terminal active labels.
-/

noncomputable section

namespace Kirchhoff.Cascade.Frequencies

open Function Kirchhoff.Terminal Letter

/-- Both zero-based indices in a generation, on the same global embedding. -/
def slot (e : Label ↪ ℕ) (l : ℕ) : Finset ℕ :=
  {e (l, F), e (l, G)}

variable (e : Label ↪ ℕ)

@[simp] theorem card_slot (l : ℕ) : (slot e l).card = 2 := by
  simp [slot]

theorem mem_slot_iff {n l : ℕ} :
    n ∈ slot e l ↔ ∃ d : Letter, e (l, d) = n := by
  simp only [slot, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro (rfl | rfl)
    · exact ⟨F, rfl⟩
    · exact ⟨G, rfl⟩
  · rintro ⟨d, rfl⟩
    cases d <;> simp

@[simp] theorem label_mem_slot_iff (i : Label) (l : ℕ) :
    e i ∈ slot e l ↔ i.1 = l := by
  rcases i with ⟨k, d⟩
  cases d <;> simp [slot]

theorem disjoint_slot : Pairwise (Function.onFun Disjoint (slot e)) := by
  intro j k hjk
  apply Finset.disjoint_left.mpr
  intro n hn hk
  obtain ⟨d, rfl⟩ := (mem_slot_iff e).mp hn
  exact hjk ((label_mem_slot_iff e _ _).mp hk)

theorem mem_endSet_iff {n N : ℕ} :
    n ∈ endSet (slot e) N ↔ ∃ i : Label, i.1 < N ∧ e i = n := by
  simp only [endSet, Finset.mem_biUnion, Finset.mem_range, mem_slot_iff]
  constructor
  · rintro ⟨l, hl, d, rfl⟩
    exact ⟨(l, d), hl, rfl⟩
  · rintro ⟨⟨l,d⟩, hl, rfl⟩
    exact ⟨l, hl, d, rfl⟩

@[simp] theorem label_mem_endSet_iff (i : Label) (N : ℕ) :
    e i ∈ endSet (slot e) N ↔ i.1 < N := by
  simp [mem_endSet_iff]

theorem endSet_eq_map (N : ℕ) : endSet (slot e) N = (terminalLabels N).map e := by
  ext n
  simp [mem_endSet_iff]

theorem endSet_succ_eq_map (N : ℕ) : endSet (slot e) (N+1) = (allLabels N).map e :=
  endSet_eq_map e _

@[simp] theorem card_endSet (N : ℕ) : (endSet (slot e) N).card = 2 * N := by
  simp [endSet_eq_map, terminalLabels_card]

theorem endSet_succ (N : ℕ) :
    endSet (slot e) (N+1) = slot e N ∪ endSet (slot e) N := by
  simp [endSet, Finset.range_add_one, Finset.biUnion_insert]

/-- The inclusion of the complete truncation into the global sine spectrum. -/
def finiteIndex (N : ℕ) : ↥(allLabels N) ↪ ℕ :=
  ⟨fun i => e i.val, fun _ _ h => Subtype.ext (e.injective h)⟩

@[simp] theorem finiteIndex_apply (N : ℕ) (i : ↥(allLabels N)) :
    finiteIndex e N i = e i.val := rfl

theorem finiteIndex_range (N : ℕ) :
    Set.range (finiteIndex e N) = ↑(endSet (slot e) (N + 1)) := by
  ext n
  simp only [Set.mem_range, finiteIndex_apply, Finset.mem_coe, endSet_succ_eq_map,
    Finset.mem_map]
  exact ⟨fun ⟨i, hi⟩ => ⟨i, i.property, hi⟩, fun ⟨i, hi, ei⟩ => ⟨⟨i, hi⟩, ei⟩⟩

theorem mem_packet_iff {n j : ℕ} :
    n ∈ packet (slot e) j ↔ ∃ i : Label, (i.1 = j ∨ i.1 = j + 1) ∧ e i = n := by
  rw [packet, Finset.mem_union, mem_slot_iff, mem_slot_iff]
  constructor
  · rintro (⟨d, rfl⟩ | ⟨d, rfl⟩)
    · exact ⟨(j,d), Or.inl rfl, rfl⟩
    · exact ⟨(j+1,d), Or.inr rfl, rfl⟩
  · rintro ⟨⟨l,d⟩, hl, rfl⟩
    change l = j ∨ l = j + 1 at hl
    rcases hl with rfl | rfl
    · exact Or.inl ⟨d, rfl⟩
    · exact Or.inr ⟨d, rfl⟩

@[simp] theorem label_mem_packet_iff (i : Label) (j : ℕ) :
    e i ∈ packet (slot e) j ↔ i.1 = j ∨ i.1 = j + 1 := by
  simp [packet]

@[simp] theorem card_packet (j : ℕ) : (packet (slot e) j).card = 4 := by
  rw [packet, Finset.card_union_of_disjoint (disjoint_slot e (show j ≠ j + 1 by omega))]
  simp

theorem active_mem_packet {i : Label} {m : ℕ} (hi : i ∈ activeAt m) :
    e i ∈ packet (slot e) (m / 4) :=
  (label_mem_packet_iff e i _).mpr (mem_active_generation hi)

/-- The four active systems in a generation cover exactly the two adjacent slots. -/
theorem packet_eq_union (j : ℕ) :
    packet (slot e) j = (Finset.range 4).biUnion (fun k => (activeAt (4*j + k)).map e) := by
  ext n
  rw [mem_packet_iff, Finset.mem_biUnion]
  constructor
  · rintro ⟨i, hi, rfl⟩
    rcases i with ⟨l,d⟩
    change l = j ∨ l = j + 1 at hi
    rcases hi with hl | hl <;> subst l
    · refine ⟨0, by decide, Finset.mem_map.mpr ⟨(j,d), ?_, rfl⟩⟩
      cases d <;> simp [activeAt, support_start]
    · refine ⟨3, by decide, Finset.mem_map.mpr ⟨(j+1,d), ?_, rfl⟩⟩
      cases d <;> simp [activeAt, support_after_G]
  · rintro ⟨k, hk, hn⟩
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hn
    have hm := mem_active_generation hi
    have := Finset.mem_range.mp hk
    exact ⟨i, by omega, rfl⟩

variable {R : ℕ} {Ω : Label → ℝ} {a L U : ℝ}

/-- Recover a two-sided bound in the units used by the spectral rate estimate. -/
theorem Admissible.slot_shape (h : Admissible R Ω)
    (hl : ∀ i : Label, L * a ^ i.1 ≤ Ω i)
    (hu : ∀ i : Label, Ω i ≤ U * a ^ i.1) :
    ∀ j n, n ∈ slot h.embedding j →
      L / 2 * (R * a ^ j) ≤ freq n ∧ freq n ≤ (3 * U / 2) * (R * a ^ j) := by
  intro j n hn
  obtain ⟨d, rfl⟩ := (mem_slot_iff h.embedding).mp hn
  rw [h.freq_embedding]
  exact h.shape (j,d) (hl _) (hu _)

/-- Both the active upper and lower estimates hold for the complete packet.
The constants are independent of the factors after their compact bounds are fixed. -/
theorem Admissible.packet_shape (h : Admissible R Ω)
    (ha : 1 ≤ a) (hL : 0 < L) (hU : 0 < U)
    (hl : ∀ i : Label, L * a ^ i.1 ≤ Ω i)
    (hu : ∀ i : Label, Ω i ≤ U * a ^ i.1) :
    ∀ j n, n ∈ packet (slot h.embedding) j →
      L / 2 * (R * a ^ j) ≤ freq n ∧ freq n ≤ (3 * U / 2 * a) * (R * a ^ j) := by
  intro j n hn
  rw [packet_eq_union, Finset.mem_biUnion] at hn
  obtain ⟨k, hk, hi⟩ := hn
  obtain ⟨i, hact, rfl⟩ := Finset.mem_map.mp hi
  have hshape := h.active_shape ha hL hU hact (hl i) (hu i)
  have := Finset.mem_range.mp hk
  rw [show (4 * j + k) / 4 = j by omega] at hshape
  constructor
  · rw [← mul_assoc]
    exact hshape.1
  · exact hshape.2.trans_eq (by ring)

end Kirchhoff.Cascade.Frequencies
