module

public import Kirchhoff.Analysis.Limit
public import Kirchhoff.Cascade.Gluing
public import Kirchhoff.Cascade.Slots

@[expose] public section

/-!
# From a finite matched system to the modal compactness hypotheses

A single embedding into the positive Dirichlet spectrum is used throughout.
The finite flow is defined at every real time. The bounds on the passive
coordinates are only needed on the actual generations and at their last mark.
-/

noncomputable section

namespace Kirchhoff.Cascade.ZeroExtension

open Gluing Set Terminal
open Frequencies (fill fill_apply fill_off finiteIndex)

abbrev Modes (N : ℕ) := ↥(allLabels N)

variable {N : ℕ} (e : Label ↪ ℕ)

/-- Coordinates for the entire finite solution, including its global
continuation outside the chosen itinerary. -/
def X (β E : ℝ) (P : Schedule (Modes N)) (t : ℝ) : ℕ → ℝ :=
  fill (finiteIndex e N) (P.solution β E t).1

def V (β E : ℝ) (P : Schedule (Modes N)) (t : ℝ) : ℕ → ℝ :=
  fill (finiteIndex e N) (P.solution β E t).2

theorem endSet_map (N : ℕ) :
    endSet (Frequencies.slot e) N =
      (Finset.univ.filter fun i : Modes N => i.val.1 < N).map (finiteIndex e N) := by
  ext n
  rw [Frequencies.mem_endSet_iff, Finset.mem_map]
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact ⟨⟨i, mem_allLabels.mpr hi.le⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩, rfl⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨i.val, (Finset.mem_filter.mp hi).2, rfl⟩

theorem offset_fill (x : Modes N → ℝ) :
    offset (fun i => i.val.1) N x =
      ∑ n ∈ endSet (Frequencies.slot e) N, fill (finiteIndex e N) x n ^ 2 := by
  rw [endSet_map, Finset.sum_map]
  simp only [fill_apply, offset, Finset.sum_filter]

theorem summable_moment (x : Modes N → ℝ) (w : ℕ → ℝ) :
    Summable (fun n => w n * fill (finiteIndex e N) x n ^ 2) :=
  (Frequencies.summable_fill_moment_iff ..).mpr (hasSum_fintype _).summable

theorem strain (x : ℝ → Modes N → ℝ) (t : ℝ) :
    modalStrain (fun s => fill (finiteIndex e N) (x s)) t =
      ∑ i, x t i ^ 2 := by
  rw [Frequencies.modalStrain_fill, tsum_fintype]

variable {β E : ℝ} (P : Schedule (Modes N))

theorem support (β E t : ℝ) {n : ℕ} (hn : n ∉ endSet (Frequencies.slot e) (N+1)) :
    X e β E P t n = 0 ∧ V e β E P t n = 0 := by
  have h : n ∉ Set.range (finiteIndex e N) := by
    rw [Frequencies.finiteIndex_range]
    exact hn
  exact ⟨fill_off _ _ h, fill_off _ _ h⟩

theorem strain_X (β E t : ℝ) :
    modalStrain (X e β E P) t = ∑ i, (P.solution β E t).1 i ^ 2 :=
  strain e (fun s => (P.solution β E s).1) t

theorem strain_V (β E t : ℝ) :
    modalStrain (V e β E P) t = ∑ i, (P.solution β E t).2 i ^ 2 :=
  strain e (fun s => (P.solution β E s).2) t

theorem dx (β E : ℝ) (hω : ∀ i, P.ω i = freq (e i.val)) (t : ℝ) (n : ℕ) :
    HasDerivAt (fun s => X e β E P s n) (freq n * V e β E P t n) t := by
  by_cases hn : n ∈ Set.range (finiteIndex e N)
  · obtain ⟨i, rfl⟩ := hn
    have h := (Modal.hasDerivAt_field_iff.mp (P.derivative β E t)).1 i
    rw [hω i] at h
    simp only [X, V, fill_apply]
    exact h
  · simp only [X, V, fill_off _ _ hn, mul_zero]
    exact hasDerivAt_const _ _

theorem dv (β E : ℝ) (hω : ∀ i, P.ω i = freq (e i.val)) (t : ℝ) (n : ℕ) :
    HasDerivAt (fun s => V e β E P s n)
      (-freq n * (β - P.B + modalStrain (X e β E P) t) * X e β E P t n) t := by
  by_cases hn : n ∈ Set.range (finiteIndex e N)
  · obtain ⟨i, rfl⟩ := hn
    have h := (Modal.hasDerivAt_field_iff.mp (P.derivative β E t)).2 i
    rw [hω i] at h
    rw [strain_X]
    simp only [X, V, fill_apply]
    exact h
  · simp only [X, V, fill_off _ _ hn, mul_zero]
    exact hasDerivAt_const _ _

variable (hN : P.N = N)
  (hgen : ∀ i, P.gen i = i.val.1)
  (hend : (P.omitIndex P.steps).val.1 = N)
  (hm : 0 < margin β E P.B P.G (P.omitIndex 0) (P.y 0))
  (hmatch : ∀ k < P.steps, P.MatchedAt β E k)

include hm in
theorem energy (t : ℝ) :
    modalEnergy (β - P.B) (X e β E P) (V e β E P) t =
      E + P.G + β * P.B - P.B ^ 2 / 2 := by
  rw [modalEnergy, strain_X, strain_V]
  exact P.energy_eq hm t

include hN hgen hend hm hmatch in
theorem terminal_B :
    P.B = ∑ n ∈ endSet (Frequencies.slot e) N, X e β E P (P.time P.steps) n ^ 2 := by
  have he : P.gen (P.omitIndex P.steps) = P.N := by rw [hgen, hend, hN]
  refine (P.terminal_B hm hmatch he).trans ?_
  rw [hN, funext hgen]
  exact offset_fill e _

include hN hgen hend hm hmatch in
theorem terminal_G :
    P.G = ∑ n ∈ endSet (Frequencies.slot e) N, V e β E P (P.time P.steps) n ^ 2 := by
  have he : P.gen (P.omitIndex P.steps) = P.N := by rw [hgen, hend, hN]
  refine (P.terminal_G hm hmatch he).trans ?_
  rw [hN, funext hgen]
  exact offset_fill e _

variable {A : ℕ → ℝ}
  (hterm : ∀ i : Modes N, i.val.1 < N →
    |(P.y P.steps i).1| ≤ A (e i.val) ∧ |(P.y P.steps i).2| ≤ A (e i.val))

include hend hm hmatch hterm in
theorem terminal {n : ℕ} (hn : n ∈ endSet (Frequencies.slot e) N) :
    |X e β E P (P.time P.steps) n| ≤ A n ∧
    |V e β E P (P.time P.steps) n| ≤ A n := by
  rw [endSet_map] at hn
  obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hn
  have hil := (Finset.mem_filter.mp hi).2
  have hne : i ≠ P.omitIndex P.steps := by
    rintro rfl
    exact (ne_of_lt hil) hend
  simp only [X, V, fill_apply, (P.assemble hm hmatch le_rfl).2]
  have hs : slot (P.state β E P.steps) i = P.y P.steps i :=
    slot_restore β E P.B P.G (P.y P.steps) hne
  change |(slot (P.state β E P.steps) i).1| ≤ _ ∧ |(slot (P.state β E P.steps) i).2| ≤ _
  rw [hs]
  exact hterm i hil

theorem passive (β E : ℝ) (hA : ∀ n, 0 ≤ A n) {j n : ℕ} {t : ℝ}
    (hp : ∀ i : Modes N, i.val.1 ≠ j → i.val.1 ≠ j+1 →
      |(P.solution β E t).1 i| ≤ A (e i.val) ∧ |(P.solution β E t).2 i| ≤ A (e i.val))
    (hn : n ∉ packet (Frequencies.slot e) j) :
    |X e β E P t n| ≤ A n ∧ |V e β E P t n| ≤ A n := by
  by_cases h : n ∈ Set.range (finiteIndex e N)
  · obtain ⟨i, rfl⟩ := h
    simp only [X, V, fill_apply]
    rw [Frequencies.finiteIndex_apply, Frequencies.label_mem_packet_iff, not_or] at hn
    exact hp i hn.1 hn.2
  · simp only [X, V, fill_off _ _ h, abs_zero]
    exact ⟨hA n, hA n⟩

/-- The bound on either offset uses only the truncated part of the
terminal array. No summable majorant on the final active pair is used. -/
theorem offset_le (f : Modes N → ℝ) (hf : ∀ i : Modes N, i.val.1 < N → |f i| ≤ A (e i.val))
    (hs : Summable (fun n => A n ^ 2)) :
    offset (fun i => i.val.1) N f ≤ ∑' n, A n ^ 2 := by
  rw [offset_fill e]
  refine le_trans ?_ (hs.sum_le_tsum (endSet (Frequencies.slot e) N)
    (fun n _ => sq_nonneg _))
  apply Finset.sum_le_sum
  intro n hn
  rw [endSet_map] at hn
  obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hn
  rw [fill_apply, Frequencies.finiteIndex_apply, ← sq_abs (f i)]
  exact pow_le_pow_left₀ (abs_nonneg _) (hf i (Finset.mem_filter.mp hi).2) 2

include hN hgen hterm in
theorem B_le (hs : Summable (fun n => A n ^ 2)) : P.B ≤ ∑' n, A n ^ 2 := by
  rw [Schedule.B, hN, funext hgen]
  exact offset_le e _ (fun i hi => (hterm i hi).1) hs

include hN hgen hterm in
theorem G_le (hs : Summable (fun n => A n ^ 2)) : P.G ≤ ∑' n, A n ^ 2 := by
  rw [Schedule.G, hN, funext hgen]
  exact offset_le e _ (fun i hi => (hterm i hi).2) hs

/-- Construct the compactness input without any additional assumptions
on the exact solution beyond the trial bounds and the matched equations.
All equation and energy fields follow from the same finite modal flow. -/
def approximation (β E : ℝ) (hβ : β ∈ Ioc 0 (1/2)) (hE : E ∈ Ioc 0 1)
    (e : Label ↪ ℕ) (P : ∀ N, Schedule (↥(allLabels N)))
    (d : ℕ → ℕ → ℝ) (lo hi : ℕ → ℝ) (A : ℕ → ℝ)
    (hN : ∀ N, (P N).N = N)
    (hgen : ∀ N (i : ↥(allLabels N)), (P N).gen i = i.val.1)
    (hω : ∀ N (i : ↥(allLabels N)), (P N).ω i = freq (e i.val))
    (hend : ∀ N, ((P N).omitIndex (P N).steps).val.1 = N)
    (hm : ∀ N, 0 < margin β E (P N).B (P N).G ((P N).omitIndex 0) ((P N).y 0))
    (hmatch : ∀ N k, k < (P N).steps → (P N).MatchedAt β E k)
    (hlo : ∀ j, 0 < lo j) (hhi : Summable hi)
    (hd : ∀ N j, j < N → d N j ∈ Icc (lo j) (hi j))
    (hstop : ∀ N j, N ≤ j → d N j = 0)
    (ht : ∀ N, Duration.start (d N) N = (P N).time (P N).steps)
    (hA : ∀ n, 0 ≤ A n)
    (hrapid : ∀ k : ℕ, Summable (fun n => freq n ^ k * A n))
    (hsmall : 2 * (∑' n, A n ^ 2) ≤ E / 2)
    (hsmallβ : (∑' n, A n ^ 2) ≤ β / 2)
    (hpass : ∀ N j, j < N →
      ∀ t ∈ Icc (Duration.start (d N) j) (Duration.start (d N) (j+1)),
        ∀ i : ↥(allLabels N), i.val.1 ≠ j → i.val.1 ≠ j+1 →
          |((P N).solution β E t).1 i| ≤ A (e i.val) ∧
          |((P N).solution β E t).2 i| ≤ A (e i.val))
    (hterm : ∀ N (i : ↥(allLabels N)), i.val.1 < N →
      |((P N).y (P N).steps i).1| ≤ A (e i.val) ∧
      |((P N).y (P N).steps i).2| ≤ A (e i.val)) :
    Terminal.Approximation β E := by
  have hs : Summable (fun n => A n ^ 2) := Analysis.Limit.summable_sq (by
    simpa using hrapid 0)
  refine
    { hβ := hβ
      hE := hE
      slot := Frequencies.slot e
      disjoint := Frequencies.disjoint_slot e
      X := fun N => X e β E (P N)
      V := fun N => V e β E (P N)
      B := fun N => (P N).B
      G := fun N => (P N).G
      cap := ∑' n, A n ^ 2
      B_bound := fun N => ⟨(P N).B_nonneg,
        (B_le e (P N) (hN N) (hgen N) (hterm N) hs).trans hsmallβ⟩
      G_bound := fun N => ⟨(P N).G_nonneg, G_le e (P N) (hN N) (hgen N) (hterm N) hs⟩
      d := d
      lo := lo
      hi := hi
      lo_pos := hlo
      hi_sum := hhi
      duration := hd
      stopped := hstop
      support := fun N t _ hn => support e (P N) β E t hn
      dx := fun N => dx e (P N) β E (hω N)
      dv := fun N => dv e (P N) β E (hω N)
      energy := fun N => energy e (P N) (hm N)
      terminal_B := ?_
      terminal_G := ?_
      A := A
      nonneg := hA
      rapid := hrapid
      small := hsmall
      passive := fun N j hj t ht' _ hn =>
        passive e (P N) β E hA (hpass N j hj t ht') hn
      terminal := ?_ }
  · intro N
    rw [ht]
    exact terminal_B e (P N) (hN N) (hgen N) (hend N) (hm N) (hmatch N)
  · intro N
    rw [ht]
    exact terminal_G e (P N) (hN N) (hgen N) (hend N) (hm N) (hmatch N)
  · intro N n hn
    rw [ht]
    exact terminal e (P N) (hend N) (hm N) (hmatch N) (hterm N) hn

end Kirchhoff.Cascade.ZeroExtension
