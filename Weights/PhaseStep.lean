module

public import Weights.PhaseWindow
public import Mathlib.Tactic.Choose

@[expose] public section

/-!
# Test margins for one exact edge extension

A score is the scalar between the two cuts of a test. The model on the
new edge agrees exactly with the old scores on the prefix. Only tests
ending at the new mark need either a transverse flight or an elliptic
phase choice. The final comparison with an actual path is quantitative
and simultaneous for every path with the specified error.
-/

noncomputable section

namespace Kirchhoff.Weights.Phase

open Cascade Finset

abbrev Score := Label → ℕ → ℕ → ℝ

/-- All tests visible at the middle of M, including tests of labels that
have not yet been introduced. -/
def Pass (K : ℕ) (H : Label → ℕ → Prop) (M : ℕ) (u : Score) (level : ℝ) : Prop :=
  ∀ i a b, MarkTest K H i a b → b ≤ M → level ≤ |u i a b|

/-- Only tests first visible when the edge M has been added. -/
def NewPass (K : ℕ) (H : Label → ℕ → Prop) (M : ℕ) (u : Score) (level : ℝ) : Prop :=
  ∀ i a, MarkTest K H i a (M+1) → level ≤ |u i a (M+1)|

/-- A uniform error for all scores in the prefix. -/
def Close (K : ℕ) (H : Label → ℕ → Prop) (M : ℕ) (u v : Score) (loss : ℝ) : Prop :=
  ∀ i a b, MarkTest K H i a b → b ≤ M → |u i a b - v i a b| ≤ loss

variable {K M A : ℕ} {H : Label → ℕ → Prop} {u v : Score} {α β η σ c loss : ℝ}
    {angles : Finset ℝ}

theorem pass_zero (K : ℕ) (H : Label → ℕ → Prop) (u : Score) (α : ℝ) :
    Pass K H 0 u α := by
  intro i a b t hb
  have := t.lt
  omega

theorem Pass.weaken (h : Pass K H M u α) (hl : β ≤ α) : Pass K H M u β :=
  fun i a b t hb => hl.trans (h i a b t hb)

theorem pass_succ_iff :
    Pass K H (M+1) u α ↔ Pass K H M u α ∧ NewPass K H M u α := by
  constructor
  · intro h
    exact ⟨fun i a b t hb => h i a b t (by omega),
      fun i a t => h i a _ t le_rfl⟩
  · rintro ⟨h,h'⟩ i a b t hb
    rcases eq_or_lt_of_le hb with rfl|hlt
    · exact h' i a t
    · exact h i a b t (by omega)

theorem abs_margin {x y : ℝ} (hx : α ≤ |x|) (hd : |x - y| ≤ loss) :
    α - loss ≤ |y| := by
  have := (abs_sub_abs_le_abs_sub x y).trans hd
  linarith

theorem Pass.perturb (h : Pass K H M u α) (hd : Close K H M u v loss) :
    Pass K H M v (α - loss) :=
  fun i a b t hb => abs_margin (h i a b t hb) (hd i a b t hb)

theorem NewPass.perturb (h : NewPass K H M u α) (hd : Close K H (M+1) u v loss) :
    NewPass K H M v (α - loss) :=
  fun i a t => abs_margin (h i a t) (hd i a _ t le_rfl)

/-- A single choice independent of the stage. Here d bounds the ideal
flight scores from below and c bounds the absolute cosine amplitudes. -/
def margin (d c σ : ℝ) : ℝ := min (1/2) (min (d/4) (c*σ/8))

theorem margin_spec {d : ℝ} (hd : 0 < d) (hc : 0 < c) (hσ : 0 < σ) :
    0 < margin d c σ ∧ margin d c σ < 1 ∧
    4 * margin d c σ ≤ d ∧ 4 * margin d c σ ≤ c * (σ/2) := by
  have h₁ := min_le_left (1/2 : ℝ) (min (d/4) (c*σ/8))
  have h₂ := min_le_right (1/2 : ℝ) (min (d/4) (c*σ/8))
  have h₃ := h₂.trans (min_le_left ..)
  have h₄ := h₂.trans (min_le_right ..)
  unfold margin
  exact ⟨by positivity, by linarith, by linarith, by linarith⟩

/-- A lower bound for any finite family of nonzero signed transverse
flight scores. Empty families are permitted. -/
theorem finite_lower (scores : Finset ℝ) (h : ∀ x ∈ scores, x ≠ 0) :
    ∃ d : ℝ, 0 < d ∧ ∀ x ∈ scores, d ≤ |x| := by
  by_cases hne : scores.Nonempty
  · obtain ⟨x,hx,hmin⟩ := exists_min_image scores (fun t => |t|) hne
    exact ⟨|x|, abs_pos.mpr (h _ hx), hmin⟩
  · exact ⟨1,one_pos,fun x hx => (hne ⟨x,hx⟩).elim⟩

/-- Uniform constants for every choice of prefix and outgoing window. -/
theorem uniform_margins (K : ℕ) (angles scores : Finset ℝ)
    (hang : ∀ θ ∈ angles, Irrational (θ / Real.pi))
    (hflight : ∀ x ∈ scores, x ≠ 0) (hc : 0 < c) :
    ∃ σ η : ℝ, 0 < σ ∧ Separated (width K) angles σ ∧
      0 < η ∧ η < 1 ∧ (∀ x ∈ scores, 4 * η ≤ |x|) ∧ 4 * η ≤ c * (σ/2) := by
  obtain ⟨σ,hσ,sep⟩ := exists_separation (width K) angles hang
  obtain ⟨d,hd,hl⟩ := finite_lower scores hflight
  obtain ⟨he,he',hf,ha⟩ := margin_spec hd hc hσ
  exact ⟨σ,margin d c σ,hσ,sep,he,he',fun x hx => hf.trans (hl _ hx),ha⟩

/-- A test across a single flight is uniformly close to a fixed nonzero
scalar over the entire proposed window. -/
def Flight (W A : ℕ) (η : ℝ) (f : ℕ → ℝ) : Prop :=
  ∃ x : ℝ, 4 * η ≤ |x| ∧ ∀ n ∈ Icc A (A+W), |x - f n| ≤ η

/-- Precise input from the elliptic half-stay lemma. The amplitude, offset,
nominal angle and list of moving increments are independent of the proposed
count. Only increments after the fixed lower endpoint are estimated. -/
def Moving (W A : ℕ) (angles : Finset ℝ) (σ c η : ℝ) (f : ℕ → ℝ) : Prop :=
  ∃ (θ₀ amp shift : ℝ) (θ : ℕ → ℝ),
    θ₀ ∈ angles ∧ c ≤ |amp| ∧
    (∀ r, A ≤ r → r < A+W → |θ r - θ₀| ≤ tolerance W σ) ∧
    ∀ n ∈ Icc A (A+W),
      |amp * Real.cos (accumulated θ n + shift) - f n| ≤ η

/-- One simultaneous choice for adjacent and nonadjacent fresh tests.
The theorem is local to the chosen prefix. -/
theorem pick_fresh (model : ℕ → Score)
    (hσ : 0 < σ) (sep : Separated (width K) angles σ)
    (hc : 0 < c) (hη : 4 * η ≤ c * (σ/2))
    (flight : ∀ i, M ∈ bands K i → H i M → H i (M+1) →
      Flight (width K) A η (fun n => model n i M (M+1)))
    (moving : ∀ i a, MarkTest K H i a (M+1) → a < M →
      Moving (width K) A angles σ c η (fun n => model n i a (M+1))) :
    ∃ n ∈ Icc A (A + width K), NewPass K H M (model n) (3*η) := by
  classical
  let S := rotating K M H
  have hex : ∀ p : ↥S, Moving (width K) A angles σ c η
      (fun n => model n p.val.1 p.val.2 (M+1)) := by
    intro p
    obtain ⟨t,ht⟩ := mem_rotating.mp p.property
    exact moving _ _ t ht
  unfold Moving at hex
  choose θ₀ amp shift θ hp using hex
  have hS : S.attach.card ≤ width K := by rw [card_attach]; exact rotating_card ..
  obtain ⟨n,hn,hgood⟩ := pick_moving hσ sep S.attach hS A θ₀ shift θ
    (fun p _ => (hp p).1) (fun p _ => (hp p).2.2.1)
  refine ⟨n,hn,?_⟩
  intro i a t
  rcases (Nat.le_of_lt_succ t.lt).eq_or_lt with rfl|ha
  · obtain ⟨x,hx,he⟩ := flight i t.last_edge t.left t.right
    exact (show 3*η ≤ 4*η - η by linarith).trans (abs_margin hx (he _ hn))
  · let p : ↥S := ⟨(i,a),mem_rotating.mpr ⟨t,ha⟩⟩
    have hcos := hgood p (mem_attach _ _)
    have hl : 4 * η ≤ |amp p * Real.cos (accumulated (θ p) n + shift p)| := by
      rw [abs_mul]
      exact hη.trans (mul_le_mul (hp p).2.1 hcos (by positivity) (hc.le.trans (hp p).2.1))
    exact (show 3*η ≤ 4*η - η by linarith).trans
      (abs_margin hl ((hp p).2.2.2 _ hn))

/-- The model supplies a stronger bound on the new tests. The estimate
for a trial path loses only the uniform perturbation of a single score,
regardless of how many previous tests were retained. -/
theorem pick_step (old : Score) (model : ℕ → Score)
    (hσ : 0 < σ) (sep : Separated (width K) angles σ)
    (hc : 0 < c) (hη : 4 * η ≤ c * (σ/2))
    (level : α ≤ 3*η) (prior : Pass K H M old α)
    (fixed : ∀ n ∈ Icc A (A+width K), ∀ i a b,
      MarkTest K H i a b → b ≤ M → model n i a b = old i a b)
    (flight : ∀ i, M ∈ bands K i → H i M → H i (M+1) →
      Flight (width K) A η (fun n => model n i M (M+1)))
    (moving : ∀ i a, MarkTest K H i a (M+1) → a < M →
      Moving (width K) A angles σ c η (fun n => model n i a (M+1))) :
    ∃ n ∈ Icc A (A + width K),
      NewPass K H M (model n) (3*η) ∧ Pass K H (M+1) (model n) α ∧
      ∀ v loss, Close K H (M+1) (model n) v loss →
        Pass K H (M+1) v (α-loss) ∧ NewPass K H M v (3*η-loss) := by
  obtain ⟨n,hn,hnew⟩ := pick_fresh model hσ sep hc hη flight moving
  have hall : Pass K H (M+1) (model n) α := by
    refine pass_succ_iff.mpr ⟨?_,fun i a t => level.trans (hnew i a t)⟩
    intro i a b t hb
    rw [fixed _ hn i a b t hb]
    exact prior _ _ _ t hb
  exact ⟨n,hn,hnew,hall,fun _ _ hd => ⟨hall.perturb hd, hnew.perturb hd⟩⟩

end Kirchhoff.Weights.Phase
