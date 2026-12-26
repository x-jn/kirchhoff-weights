module

public import Weights.InverseControl
public import Weights.InverseProfiles

@[expose] public section

/-!
# Uniform inverse for networks with variable weights

The list of profile types is finite. The edge set, the two lengths on
each edge, the weight and the boundary transmission operator are chosen
after the inverse constants. In particular there is no dependence on
the number of stages or the ratio of successive stays.
-/

noncomputable section

namespace Kirchhoff.Weights.Inverse

open Cascade.UniformInverse Filter Set

variable {K E : Type*} {J : K → Type*} [∀ k, Fintype (J k)]
    {A : ∀ k, ℤ → Operator (J k)} {L B : ℝ}

theorem common_threshold [Finite K] (hL : 1 ≤ L) (hA : ∀ k, Hyperbolic (A k) L)
    (hB : 0 ≤ B) :
    ∃ n : ℕ, ∃ T : ℝ, 0 < T ∧ tol n + B * T ≤ 1/2 ∧
      ∀ k w, Admissible w L → Controls (scaled (A k) w) T n := by
  let T := 1 / (4 * (B+1))
  have hT : 0 < T := by unfold T; positivity
  have hT' : T ≤ 1/2 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hT'' : B * T ≤ 1/4 := by
    have h₁ : 0 < 4 * (B+1) := by positivity
    unfold T
    rw [← mul_div_assoc, div_le_iff₀ h₁]
    linarith
  have hgood : ∀ᶠ n : ℕ in atTop,
      ∀ k w, Admissible w L → Controls (scaled (A k) w) T n :=
    eventually_all.mpr fun k => (hA k).control hL hT hT'
  obtain ⟨n,hn,hn'⟩ := (hgood.and (small_tol (by norm_num : (0:ℝ) < 1/4))).exists
  exact ⟨n,T,hT,by linarith,hn⟩

/-- Give every edge its own copy of the type. This changes no node or
incidence, and permits independent temporal scales on the different edges. -/
abbrev individual (m : Layout K E) : Layout E E := ⟨id,m.left,m.right⟩

variable [Fintype E]

def network (m : Layout K E) (A : ∀ k, ℤ → Operator (J k))
    (w : E → ℤ → ℝ) (P : m.Ends J →L[ℝ] m.Ends J) : m.States J →ₗ[ℝ] m.States J :=
  (individual m).matrix (fun e => J (m.kind e)) (fun e => scaled (A (m.kind e)) (w e)) P

omit [Fintype E] in
theorem network_first (m : Layout K E) (A : ∀ k, ℤ → Operator (J k))
    (w : E → ℤ → ℝ) (P : m.Ends J →L[ℝ] m.Ends J) (x : m.States J) (e : E) :
    network m A w P x e (first _ _) = (m.incoming J x - P (m.outgoing J x)) e :=
  (individual m).matrix_first (fun e => J (m.kind e))
    (fun e => scaled (A (m.kind e)) (w e)) P x e

omit [Fintype E] in
theorem network_step (m : Layout K E) (A : ∀ k, ℤ → Operator (J k))
    (w : E → ℤ → ℝ) (P : m.Ends J →L[ℝ] m.Ends J) (x : m.States J)
    (e : E) (i : ℤ) (hi : -(m.left e:ℤ) ≤ i) (hi' : i < (m.right e:ℤ)+1) :
    network m A w P x e ⟨i+1,by omega,by omega⟩ =
      x e ⟨i+1,by omega,by omega⟩ -
        (w e i / w e (i+1)) • A (m.kind e) i (x e ⟨i,hi,hi'.le⟩) := by
  have h := (individual m).matrix_step (fun e => J (m.kind e))
    (fun e => scaled (A (m.kind e)) (w e)) P x e i hi hi'
  rw [Layout.sample_eq _ _ _ _ ⟨by change -(m.left e:ℤ) ≤ i+1; omega,
      by change i+1 ≤ (m.right e:ℤ)+1; omega⟩,
    (individual m).sample_eq (fun e => J (m.kind e)) x e ⟨hi,hi'.le⟩] at h
  exact h

/-- A fixed finite system has a unique continuous solution under
continuous variation of the lines and forcing. -/
theorem solve_at {T : ℝ} {n : ℕ} (m : Layout K E) (hm : m.Long n)
    (w : E → ℤ → ℝ) (hT : 0 < T)
    (hc : ∀ e, Controls (scaled (A (m.kind e)) (w e)) T n)
    {W : Type*} [TopologicalSpace W] (P : W → m.Ends J →L[ℝ] m.Ends J)
    (y : W → m.States J) (hp : ∀ t, tol n + ‖P t‖ * T ≤ 1/2)
    (hP : Continuous P) (hy : Continuous y) :
    ∃ x : W → m.States J, Continuous x ∧ ∀ t,
      network m A w (P t) (x t) = y t ∧ ‖x t‖ ≤ (tol n)⁻¹ * ‖y t‖ ∧
      ∀ z, network m A w (P t) z = y t → z = x t := by
  let J' := fun e => J (m.kind e)
  let A' := fun e => scaled (A (m.kind e)) (w e)
  have lower (t : W) (x : m.States J) :
      tol n * ‖x‖ ≤ ‖network m A w (P t) x‖ :=
    (individual m).lower J' A' (P t) x hT hm hc (hp t)
  choose F hF hnorm using fun t =>
    inverse_of_lower (network m A w (P t)) (tol_pos n) (lower t)
  let x (t : W) := (F t).symm (y t)
  have hx (t : W) : network m A w (P t) (x t) = y t := by
    rw [← hF t]
    exact (F t).apply_symm_apply (y t)
  refine ⟨x,(individual m).solution_continuous J' A' hT hm hc hp hP hy hx,
    fun t => ⟨hx t,?_,?_⟩⟩
  · exact ((F t).symm.toContinuousLinearMap.le_opNorm (y t)).trans
      (mul_le_mul_of_nonneg_right (hnorm t) (norm_nonneg _))
  · intro z hz
    apply (F t).injective
    rw [hF t,hF t,hz,hx]

universe u v

theorem uniform_solve [Finite K] (hL : 1 ≤ L) (hA : ∀ k, Hyperbolic (A k) L)
    (hB : 0 ≤ B) :
    ∃ n : ℕ, ∃ C : ℝ, 0 < C ∧
      ∀ (E : Type u) [Fintype E] (m : Layout K E), m.Long n →
      ∀ w : E → ℤ → ℝ, (∀ e, Admissible (w e) L) →
      ∀ (W : Type v) [TopologicalSpace W] (P : W → m.Ends J →L[ℝ] m.Ends J)
        (y : W → m.States J), (∀ t, ‖P t‖ ≤ B) → Continuous P → Continuous y →
      ∃ x : W → m.States J, Continuous x ∧
        ∀ t, network m A w (P t) (x t) = y t ∧ ‖x t‖ ≤ C * ‖y t‖ ∧
          ∀ z, network m A w (P t) z = y t → z = x t := by
  obtain ⟨n,T,hT,hb,hc⟩ := common_threshold hL hA hB
  refine ⟨n,(tol n)⁻¹,inv_pos.mpr (tol_pos _),?_⟩
  intro E _ m hm w hw W _ P y hbound hP hy
  exact solve_at m hm w hT (fun e => hc _ _ (hw e)) P y
    (fun t => (add_le_add (le_refl _) (mul_le_mul_of_nonneg_right
      (hbound t) hT.le)).trans hb) hP hy

/-- The analytic hypotheses are the unweighted transverse kernel,
smooth marked returns and their exponential rate. The external and
temporal exponents can both equal μ/4. -/
theorem matching [Finite K]
    {V : K → Type*} [∀ k, NormedAddCommGroup (V k)] [∀ k, NormedSpace ℝ (V k)]
    {F : ∀ k, ℤ → V k →L[ℝ] V k} {L₀ R₀ : ∀ k, Space (J k) ≃L[ℝ] V k}
    {α θ μ : ℝ} (ha : 0 ≤ α) (hθ : 0 ≤ θ) (hμ : α + θ < μ) (hB : 0 ≤ B)
    (ext : ∀ k, J k → Bool) (hk : ∀ k, TrivialKernel (F k))
    (hl : ∀ k, Profile.AtMark (F k) (L₀ k) atBot μ)
    (hr : ∀ k, Profile.AtMark (F k) (R₀ k) atTop μ) :
    let A := fun k => conjugate (F k) (Profile.weightedFrame α (ext k) (L₀ k) (R₀ k))
    ∃ n : ℕ, ∃ C : ℝ, 0 < C ∧
      ∀ (E : Type u) [Fintype E] (m : Layout K E), m.Long n →
      ∀ w : E → ℤ → ℝ, (∀ e, Admissible (w e) (Real.exp θ)) →
      ∀ (W : Type v) [TopologicalSpace W] (P : W → m.Ends J →L[ℝ] m.Ends J)
        (y : W → m.States J), (∀ t, ‖P t‖ ≤ B) → Continuous P → Continuous y →
      ∃ x : W → m.States J, Continuous x ∧
        ∀ t, network m A w (P t) (x t) = y t ∧ ‖x t‖ ≤ C * ‖y t‖ ∧
          ∀ z, network m A w (P t) z = y t → z = x t :=
  uniform_solve (Real.one_le_exp_iff.2 hθ)
    (fun k => marked_profile ha hθ hμ (ext k) (hk k) (hl k) (hr k)) hB

end Kirchhoff.Weights.Inverse
