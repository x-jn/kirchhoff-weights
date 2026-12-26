module

public import Unified.BootstrapRadius

@[expose] public section

/-!
# The three terms of the defect of an orbit

A frozen step compares first with the physical output. Its ideal
linearization is taken at the fixed, nominal reference, although its
argument starts at the moving reference. Finally the terminal reference
uses the new parameter. These comparisons are divided by the spatial
weight at the source, including on the flight.
-/

noncomputable section
namespace Kirchhoff.Unified.Stage.Bootstrap

open Weights.Inverse Cascade.UniformInverse
open Cascade.Wiring (external)
open Real

theorem distance_step (i : ℤ) :
    Profile.distance i - 1 ≤ Profile.distance (i+1) := by
  rcases lt_trichotomy i 0 with hi|rfl|hi
  · exact (Profile.distance_left_step i hi).symm.le
  · norm_num [Profile.distance]
  · rw [Profile.distance_right_step i hi]; linarith

theorem spatial_step {J : Type*} {α : ℝ} (hα : 0 ≤ α) (ext : J → Bool)
    (i : ℤ) (j : J) :
    Profile.weight α ext (i+1) j ≤ Profile.weight α ext i j * Real.exp α := by
  rw [Profile.weight,Profile.weight,← exp_add,exp_le_exp]
  obtain ⟨h₀,h₁⟩ := Profile.exponent_range hα ext j
  linarith only [h₁,mul_le_mul_of_nonneg_left (distance_step i) h₀]

variable {K : Type} {S : K → Type} [∀ k, Fintype (S k)] {M : ℕ}
    {m : Layout K (Fin M)} {I : ∀ k, S k}
    {α H L V B D δ : ℝ}
    {E : Type} [PseudoMetricSpace E] {P : Reference m S E}
    {q : Parameters m E} {Q : Set E}

omit [∀ k, Fintype (S k)] in
theorem Regular.drift (h : Regular P I α L Q) (hα : 0 ≤ α) (hL : 0 ≤ L)
    (hq : ∀ e i, q e i ∈ Q) {e : Fin M} {i i' : Times m e} (hi : i'.val = i.val + 1)
    {w : ℝ} (hw : 0 ≤ w) (hd : dist (q e i) (q e i') ≤ w * V)
    (hB : Real.exp α * L * V ≤ B) (j : S (m.kind e)) :
    ‖P e i' (q e i) j - P e i' (q e i') j‖ ≤
      Profile.weight α (external I (m.kind e)) i.val j * (w * B) := by
  have hs := (Profile.weight_pos α (external I (m.kind e)) i.val j).le
  refine (h e i' j _ (hq e i) _ (hq e i')).trans ?_
  rw [hi]
  exact (mul_le_mul (mul_le_mul_of_nonneg_right (spatial_step hα _ _ _) hL)
    hd dist_nonneg (by positivity)).trans ((show
      Profile.weight α (external I (m.kind e)) i.val j * exp α * L * (w*V) =
      Profile.weight α (external I (m.kind e)) i.val j * (w * (exp α * L * V))
      by ring).trans_le
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hB hw) hs))

variable {w : Fin M → ℤ → ℝ} {Y G : m.States S}
    {A : ∀ k, ℤ → Operator (S k)}

/-- The ideal comparison uses the same parameter in its argument and
at the end of the step. Only the actual orbit uses two parameters. -/
def Frozen (P : Reference m S E) (I : ∀ k, S k) (A : ∀ k, ℤ → Operator (S k))
    (q : Parameters m E) (q₀ : E) (Y G : m.States S)
    (α H B δ : ℝ) (w : Fin M → ℤ → ℝ) : Prop :=
  ∀ e (i i' : Times m e), i'.val = i.val + 1 →
    let s := Profile.weight α (external I (m.kind e)) i.val
    ∃ F : Space (S (m.kind e)) → Space (S (m.kind e)),
      F (P e i (q e i)) = P e i' (q e i) ∧
      OutputComparison s (Y e i) (G e i) (F (Y e i)) (w e i.val * B) ∧
      LocalComparison F (A (m.kind e) i.val) (P e i (q e i)) (Y e i) (P e i q₀) s H δ

omit [∀ k, Fintype (S k)] [PseudoMetricSpace E] in
theorem exterior_size
    (hy : NodeBound m I α w (Y - evaluate P q) D)
    (hsmall : ∀ e (i : Times m e), w e i.val * D ≤ 1)
    {e : Fin M} {i : Times m e} {j : S (m.kind e)}
    (href : ‖P e i (q e i) j‖ ≤
      (H-1) * Profile.weight α (external I (m.kind e)) i.val j) :
    ‖Y e i j‖ ≤ H * Profile.weight α (external I (m.kind e)) i.val j := by
  have hp := hy e i j
  have hs := mul_le_mul_of_nonneg_right (hsmall e i)
    (Profile.weight_pos α (external I (m.kind e)) i.val j).le
  change ‖Y e i j - P e i (q e i) j‖ ≤
    w e i.val * Profile.weight α (external I (m.kind e)) i.val j * D at hp
  exact (norm_le_norm_sub_add (Y e i j) (P e i (q e i) j)).trans (by
    linarith only [hp,hs,href])

def ExternalSize (P : Reference m S E) (I : ∀ k, S k) (α H : ℝ) (Q : Set E) : Prop :=
  ∀ e (i : Times m e) j, j ≠ I (m.kind e) → ∀ x ∈ Q,
    ‖P e i x j‖ ≤ H * exp (-α * Profile.distance i.val)

theorem Frozen.shots {q₀ : E}
    (hf : Frozen P I A q q₀ Y G α H B δ w)
    (hp : Regular P I α L Q) (hα : 0 ≤ α) (hL : 0 ≤ L)
    (hq : ∀ e i, q e i ∈ Q) (he : ExternalSize P I α (H-1) Q)
    (hw : ∀ e (i : Times m e), 0 ≤ w e i.val)
    (hd : ∀ e (i i' : Times m e), i'.val = i.val + 1 →
      dist (q e i) (q e i') ≤ w e i.val * V)
    (hB : Real.exp α * L * V ≤ B)
    (hy : NodeBound m I α w (Y - evaluate P q) D)
    (hsmall : ∀ e (i : Times m e), w e i.val * D ≤ 1) :
    Shots m I A α w (evaluate P q) Y G H B δ := by
  intro e i i' hi
  obtain ⟨F,hF,hu,hv⟩ := hf e i i' hi
  have hwB := (norm_nonneg _).trans hu.ordinary
  refine ⟨?_,F,P e i q₀,F (Y e i),hu,OutputComparison.self hv hwB,hv,?_⟩
  · intro j hj
    have hj' : j ≠ I (m.kind e) := by
      rintro rfl
      simp [Profile.weight,Profile.exponent,Cascade.Wiring.external_internal] at hj
    apply exterior_size hy hsmall
    rw [Profile.weight,Profile.exponent,Cascade.Wiring.external_other _ hj']
    exact he e i j hj' _ (hq e i)
  · intro j
    rw [evaluate,hF]
    exact hp.drift hα hL hq hi (hw e i) (hd e i i' hi) hB j

end Kirchhoff.Unified.Stage.Bootstrap
