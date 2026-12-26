module

public import Damping.ChainRow
public import Weights.SlowPhysical

@[expose] public section

/-!
# Compatibility of the two finite-word transfer conventions

The matrix formula in this directory carries two extra Wronskian integrals.
The main chain proof keeps just the first row of the matrix and the two
integrals. On valid packets these conventions agree exactly, including at
zero detuning. The last strict sign tests differ by a positive diagonal
factor. Both chronological products encode the same map and integrals.
-/

noncomputable section

namespace Damping.Chain

open Kirchhoff Kirchhoff.Weights Kirchhoff.Modal
open Kirchhoff.Itinerary (Word Node)
open Kirchhoff.Cascade (Letter)
open Kirchhoff.Slow.ArcWord (side)
open Kirchhoff.Slow.Chain (offset)
open Kirchhoff.Certificate.Physical (cycleNode cycleNode_eq)
open Kirchhoff.Certificate.Symbolic (AllRows)
open Filter
open scoped Topology

namespace Packet

def entries (P : Packet) : WordTransfer.Entries := ((P.1 0 0,P.1 0 1),P.2)

theorem move_entries {P : Packet} {d : ℝ} (h : valid d P) :
    move P.1 = WordTransfer.act d (entries P) := by
  funext z
  apply Prod.ext <;> simp only [move, entries, WordTransfer.act, h.2.1, h.2.2] <;> ring

theorem slope_identity {P : Packet} {d : ℝ} (h : valid d P) :
    P.1 1 1 * (P.1 0 1 * P.2.1 + (1 - P.1 0 0) * P.2.2) =
      P.1 0 1 * P.2.1 + d * P.2.2 ^ 2 := by
  obtain ⟨hd,hu,hv⟩ := h
  rw [Matrix.det_fin_two, hu, hv] at hd
  rw [hv]
  linear_combination -P.2.2 * hd

theorem test_iff_good {P : Packet} {d : ℝ} (h : valid d P) :
    test d P ↔ WordTransfer.GoodEntries d (entries P) := by
  simp only [test, WordTransfer.GoodEntries, entries, ← h.2.2, ← slope_identity h]
  constructor
  · rintro ⟨ha,hb,he,hu,hs⟩
    exact ⟨ha,hb,hu,he,(mul_pos_iff_of_pos_left he).mp hs⟩
  · rintro ⟨ha,hb,hu,he,hs⟩
    exact ⟨ha,hb,he,hu,mul_pos he hs⟩

theorem entries_join {P : Packet} {d : ℝ} (h : valid d P) (Q : Packet) :
    entries (join P Q) = WordTransfer.combine d (entries Q) (entries P) := by
  ext <;> simp [entries, join, WordTransfer.combine, Matrix.mul_apply,
    Fin.sum_univ_two, h.2.1, h.2.2] <;> ring

private theorem assoc (d : ℝ) (p q r : WordTransfer.Entries) :
    WordTransfer.combine d (WordTransfer.combine d p q) r =
      WordTransfer.combine d p (WordTransfer.combine d q r) := by
  ext <;> simp only [WordTransfer.combine] <;> ring

private theorem fold_entries {α : Type*} {f : α → Packet} {d : ℝ} {l : List α}
    (h : ∀ i ∈ l, valid d (f i)) (q : WordTransfer.Entries) :
    WordTransfer.combine d (entries (word f l)) q =
      l.foldl (fun p i => WordTransfer.combine d (entries (f i)) p) q := by
  induction l generalizing q with
  | nil =>
    simp [word, entries, id, WordTransfer.combine]
  | cons i l ih =>
    rw [word, entries_join (h i List.mem_cons_self), assoc, List.foldl_cons]
    exact ih (fun k hk => h k (List.mem_cons_of_mem _ hk)) _

theorem entries_word {α : Type*} {f : α → Packet} {d : ℝ} {l : List α}
    (h : ∀ i ∈ l, valid d (f i)) :
    entries (word f l) =
      l.foldl (fun p i => WordTransfer.combine d (entries (f i)) p)
        WordTransfer.unitEntries := by
  rw [← fold_entries h]
  simp [WordTransfer.combine, WordTransfer.unitEntries]

end Packet

theorem columnSlope_eq_mixedIntegral {ι : Type*} [Fintype ι] (β : ℝ) (h : ι → ℝ)
    (z : State ι) (i : ι) (d : ℝ) (q : Pair) (T : ℝ) :
    columnSlope β h z i ((1+d)*h i) q T = WordTransfer.mixedIntegral β h z i d q T := by
  unfold columnSlope mixed WordTransfer.mixedIntegral
  apply intervalIntegral.integral_congr
  intro t _
  exact congrArg (h i * ·) (add_comm _ _)

theorem entries_arc {ι : Type*} [Fintype ι] (β : ℝ) (h : ι → ℝ)
    (z : State ι) (i : ι) (d T : ℝ) :
    Packet.entries (arc β h z i d T) = WordTransfer.arcEntries β h z i d T := by
  let q := entry z i
  let r := active β h z i T
  let A := passiveTransfer β h z ((1+d)*h i) T
  simp only [Packet.entries, arc, WordTransfer.arcEntries, WordTransfer.asMatrix,
    WordTransfer.moving, WordTransfer.write_first, WordTransfer.write_second]
  have h₁ := congrArg Prod.fst (changed_first q r A)
  have h₂ := congrArg Prod.fst (changed_second q r A)
  exact Prod.ext (Prod.ext h₁ h₂)
    (Prod.ext (columnSlope_eq_mixedIntegral β h z i d q T)
      (columnSlope_eq_mixedIntegral β h z i d (perp q) T))

theorem detuning_eq (j : Letter) (ε : ℝ) :
    detuning j ε = WordTransfer.detune (side j) ε := by
  cases j
  · rfl
  · change 1 / (1+ε^2) - 1 = -(ε^2) / (1+ε^2)
    have hn : 1+ε^2 ≠ 0 := by positivity
    field_simp
    ring

/-- The mixed integrals are unchanged on adding absent modes or permuting
the active indices. The entry frame itself is carried by the same index. -/
theorem arc_entries_lift {ι κ : Type*} [Fintype ι] [Fintype κ] (k : ι ↪ κ)
    {h : ι → ℝ} {H : κ → ℝ} (hh : ∀ i, H (k i) = h i) (β : ℝ) (z : State ι)
    (i : ι) (d T : ℝ) :
    WordTransfer.arcEntries β H (liftState k z) (k i) d T =
      WordTransfer.arcEntries β h z i d T := by
  have hm (y : State ι) : WordTransfer.mode (k i) (liftState k y) = WordTransfer.mode i y := by
    simp [WordTransfer.mode]
  have hi (p : Pair) : WordTransfer.mixedIntegral β H (liftState k z) (k i) d p T =
      WordTransfer.mixedIntegral β h z i d p T := by
    unfold WordTransfer.mixedIntegral
    apply intervalIntegral.integral_congr
    intro t _
    simp only [WordTransfer.mixedDensity, hh, flow_lift k hh, liftState_fst, liftState_snd,
      coeff_liftState, ← passiveTransfer_apply, passiveTransfer_lift k hh]
  simp only [WordTransfer.arcEntries, WordTransfer.asMatrix, hh, flow_lift k hh, hm,
    passiveTransfer_lift k hh, hi]

open Slow.PhysicalLift (Order)
open Slow.TripleFlight (initial freq)

private theorem reorder (σ : Order) (s : Slow.Section.Side) (ε : ℝ) (x : Raw) :
    initial σ s ε x = liftState σ.symm.toEmbedding (initial 1 s ε x) := by
  have he : Function.Surjective σ.symm.toEmbedding := σ.symm.surjective
  ext k <;> obtain ⟨i,rfl⟩ := he k
  · rw [liftState_fst]
    simp [initial, Slow.PhysicalLift.pack]
  · rw [liftState_snd]
    simp [initial, Slow.PhysicalLift.pack]

theorem entries_row (σ : Order) (j : Letter) (ε : ℝ) (x : Raw) :
    Packet.entries (row j (ε,x)) = WordTransfer.entries σ (side j) (offset j) ε x := by
  have hh (i : Fin 3) : freq σ (side j) (offset j) ε (σ.symm.toEmbedding i) = freqs j ε i := by
    simp [freqs, freq, Slow.PhysicalLift.frequencies]
  rw [row, entries_arc, detuning_eq, WordTransfer.entries, reorder]
  exact (arc_entries_lift σ.symm.toEmbedding hh _ (source j (ε,x)) 2 _ _).symm

private theorem fold_nodes (d : ℝ) (P : Word) (f : Node → WordTransfer.Entries) :
    P.nodes.foldl (fun p i => WordTransfer.combine d (f i) p) WordTransfer.unitEntries =
      WordTransfer.product d (fun n => f (cycleNode P n)) P.hits := by
  have h : P.nodes = (List.range P.hits).map (cycleNode P) := by
    apply List.ext_getElem (by simp [Word.hits])
    intro i hi _
    rw [List.getElem_map, List.getElem_range, cycleNode_eq (P := P) hi]
  rw [h, List.foldl_map]
  generalize P.hits = n
  induction n with
  | zero => simp [WordTransfer.product]
  | succ n ih => rw [List.range_succ, List.foldl_append, ih]; rfl

variable {j : Letter} {ε : ℝ} {P : Word} {x : Node → Raw}

/-- Exact compatibility of both chronological products, also at resonance. -/
theorem entries_wordAt (σ : Order)
    (h : ∀ i ∈ P.nodes, Packet.valid (detuning j ε) (row j (ε,x i))) :
    Packet.entries (wordAt j ε x P) =
      WordTransfer.wordEntries σ (side j) (offset j) ε x P := by
  rw [wordAt, Packet.entries_word (f := fun i => row j (ε,x i)) h]
  simp only [entries_row σ, detuning_eq]
  exact fold_nodes _ _ (fun i => WordTransfer.entries σ (side j) (offset j) ε (x i))

theorem valid_rows_near (j : Letter) (U : ℝ) :
    ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ x ∈ boxes U, ∀ i : Node,
      Packet.valid (detuning j ε) (row j (ε,x i)) := by
  have hg : ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ x ∈ boxes U, ∀ i : Node,
      Slow.Flight.Good (side j) (offset j) (ε,x i) := by
    apply (boxes_compact U).eventually_forall_of_forall_eventually
    intro x hx
    refine eventually_all.mpr fun i => ?_
    have hi := boxes_entry hx i
    have hc : Continuous (fun p : ℝ × (Node → Raw) => (p.1, p.2 i)) :=
      continuous_fst.prodMk ((continuous_apply i).comp continuous_snd)
    exact (hc.continuousAt (x := (0,x))).eventually
      (Slow.Flight.good_near (side j) (offset j) (a := (x i).1) hi.x_pos
        (lt_trans (by norm_num) hi.high_pair) (x i).2)
  filter_upwards [hg] with ε he x hx i
  exact arc_valid _ _ (source_ne j (ε,x i) (boxes_entry hx i) (he x hx i)) _ _

theorem compatible_word (σ : Order)
    (h : ∀ i ∈ P.nodes, Packet.valid (detuning j ε) (row j (ε,x i))) :
    let d := WordTransfer.detune (side j) ε
    let p := WordTransfer.wordEntries σ (side j) (offset j) ε x P
    move (wordAt j ε x P).1 = WordTransfer.act d p ∧
      (Packet.test (detuning j ε) (wordAt j ε x P) ↔ WordTransfer.GoodEntries d p) := by
  have hv : Packet.valid (detuning j ε) (wordAt j ε x P) :=
    Packet.word_valid (P := fun i => row j (ε,x i)) h
  dsimp only
  rw [Packet.move_entries hv, Packet.test_iff_good hv, entries_wordAt σ h, detuning_eq]
  simp

/-- On a matched orbit the old matrix acts exactly as the physical transfer
between the word boundaries. The permutation can be the one used to cut
the actual switch. -/
theorem move_word_at_hit {c : ℤ → Word} {z : ℤ → Raw} {B : ℝ}
    (h : WordTransfer.Inside c B z)
    (ho : Slow.TripleFlight.Orbit (side j) (offset j) ε (Itinerary.labels c) z)
    (w : AllRows) (σ : Order) (k : ℤ) :
    move (wordAt j ε (WordTransfer.wordSample w z c k) (c k)).1 =
      WordTransfer.track σ (side j) (offset j) ε z
        (Itinerary.start c k) (Itinerary.start c (k+1)) := by
  have ha : ∀ i ∈ (c k).nodes, Packet.valid (detuning j ε)
      (row j (ε,WordTransfer.wordSample w z c k i)) := by
    intro i hi
    obtain ⟨n,hn,rfl⟩ := List.mem_iff_getElem.mp hi
    have hn' : n < (c k).hits := hn
    erw [← cycleNode_eq hn']
    rw [WordTransfer.wordSample_at w z c k hn']
    exact arc_valid Slow.Flight.β (freqs j ε)
      (z := source j (ε,z (Itinerary.start c k + n))) (i := 2)
      (WordTransfer.radius_ne (h.mode_ne ho 1 (Itinerary.start c k + n))) _ _
  have he : WordTransfer.wordEntries σ (side j) (offset j) ε
      (WordTransfer.wordSample w z c k) (c k) =
      WordTransfer.block σ (side j) (offset j) ε z (Itinerary.start c k) (c k).hits := by
    apply WordTransfer.product_congr
    intro n hn
    exact congrArg (WordTransfer.entries σ (side j) (offset j) ε)
      (WordTransfer.wordSample_at w z c k hn)
  rw [(compatible_word σ ha).1, he, WordTransfer.track_word h ho]

/-- Every independently chosen chart sample in a bounded box admits the
two strict matrix tests at the same nonzero splitting parameter. No matching or
periodicity of the samples is imposed. -/
theorem signed_words (w : AllRows) (U : ℝ) :
    ∀ᶠ ε in 𝓝[≠] (0 : ℝ), ∀ x ∈ boxes U, ∀ P : Word,
      let A := (wordAt .F ε x P).1
      let B := (wordAt .G ε x P).1
      A.det = 1 ∧ Positive A ∧ B.det = 1 ∧ |B.trace| < 2 ∧ |(B*B).trace| < 2 := by
  have H (j : Letter) : ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ x ∈ boxes U, ∀ P : Word,
      Packet.valid (detuning j ε) (wordAt j ε x P) ∧ Packet.test (detuning j ε) (wordAt j ε x P) := by
    filter_upwards [valid_rows_near j U, test_word w j U .a, test_word w j U .b]
      with ε hv ha hb x hx P
    refine ⟨Packet.word_valid (P := fun i => row j (ε,x i)) (fun i _ => hv x hx i),?_⟩
    cases P
    · exact ha x hx
    · exact hb x hx
  filter_upwards [(H .F).filter_mono nhdsWithin_le_nhds, (H .G).filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with ε hF hG he x hx P
  have hε : ε ≠ 0 := he
  obtain ⟨hv,ht⟩ := hF x hx P
  obtain ⟨hw,hs⟩ := hG x hx P
  exact ⟨hv.1, Packet.pos_of_test hv ht (detuning_pos hε), hw.1,
    Packet.elliptic_of_test hw hs (detuning_neg hε)⟩

/-- On the first switch, even decay of the product of the two coordinates
at both ends forces every vector to vanish. The word sequence and the
choice of samples at its successive steps are arbitrary. -/
theorem zero_of_word_product_limits (w : AllRows) (U : ℝ) :
    ∀ᶠ ε in 𝓝[≠] (0 : ℝ), ∀ (c : ℤ → Word) (x : ℤ → Node → Raw),
      (∀ k, x k ∈ boxes U) → ∀ z : ℤ → Pair,
      (∀ k, z (k+1) = move (wordAt .F ε (x k) (c k)).1 (z k)) →
      Tendsto (fun k => (z k).1 * (z k).2) atBot (𝓝 0) →
      Tendsto (fun k => (z k).1 * (z k).2) atTop (𝓝 0) → ∀ k, z k = 0 := by
  filter_upwards [signed_words w U] with ε hs c x hx z hstep hbot htop
  exact zero_of_two_limits (M := fun k => (wordAt .F ε (x k) (c k)).1)
    (fun k => (hs (x k) (hx k) (c k)).2.1)
    (fun k => (hs (x k) (hx k) (c k)).1) hstep hbot htop

end Damping.Chain
