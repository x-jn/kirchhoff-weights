module

public import Weights.ClusterForecastInitial
public import Weights.ClusterForecastSplice
public import Unified.StagePassiveAppend

@[expose] public section

/-!
# Closing the weighted history estimate on the added edge

The old history is a genuine matched solution, with a separate
incoming estimate through the shared node. For the outgoing reading
one keeps precisely the frequencies carried into the prediction.
-/

noncomputable section

namespace Kirchhoff.Unified.Forecast.Packet

open MeasureTheory Set Weights.Cluster Real
open scoped Classical

variable {ι : Type*} {a R B C H μ : ℝ} {σ : ℕ × ι → Param}
    {I : Finset (ℕ × ι)} {A L n u : ℕ}
    {b : Scale σ (fun j => scale R a j.1)}
    {s : State σ (fun j => scale R a j.1)} {P Q : Parameter → Orbit (ℕ × ι)}
    {D F ρ W : ℕ → ℝ} {c d : ℕ → ℝ → ℝ}
    {z w : ℕ × ι → Pair}
    {h : ℕ → Slice σ (fun j => scale R a j.1) I}

theorem newMass_eq
    (hs : Physical B A D c) (hH : H ≤ B)
    (hg : ∀ u < L, (leg b P Q s n u).Regular H)
    (ht : Physical B (A+L) F d)
    (hρ : ∀ u < L, ρ (A+u) = b.ρ)
    (h₀ : ∀ j ∈ b.old, ∀ q : Band (σ j) (scale R a j.1),
      s.z j q = transfer (hs.regular ρ) q A (w j))
    (hh : ∀ j : I, h (A+u) j =
      deviations (ht.regular ρ) (σ j.val) (scale R a j.val.1) (z j.val) (A+u))
    (hu : u ≤ L) :
    newMass b I (trajectory b P Q s n u) (h (A+u)) =
      mass (ht.regular ρ) ((physical_splice hs hH hg).regular ρ)
        I σ (fun j => scale R a j.1) z w (fun j => decide (j ∈ b.old)) a R (A+u) := by
  rw [newMass,mass]
  conv_rhs => rw [← Finset.sum_coe_sort]
  apply Finset.sum_congr rfl
  intro j _
  rw [hh,retainedError]
  by_cases hj : j.val ∈ b.old
  · rw [ite_eq_left hj,trajectory_oscillation (z := w) hs hH hg hρ hj (h₀ j.val hj) hu]
    simp only [hj,decide_true,ite_true]
  simp only [hj,ite_false,decide_false,Bool.false_eq_true]

theorem envelope_le {i : ℕ} (hi : A ≤ i) (hw : 0 ≤ W i)
    {J K : ℝ} (hj : J ≤ B) (hk : K ≤ B) :
    Stage.envelope J K μ (A+n) W i ≤
      B * (W i + Weights.Cluster.profile μ A (A+n) i) := by
  have he : Weights.Cluster.profile μ A (A+n) i =
      exp (-μ * (Damping.Extension.cutDistance (A+n) i : ℝ)) := by
    rw [Weights.Cluster.profile,ite_eq_right hi.not_gt,Damping.Extension.cutDistance]
    split <;> rfl
  rw [he,mul_add,Stage.envelope,add_comm]
  exact add_le_add (mul_le_mul_of_nonneg_right hk hw)
    (mul_le_mul_of_nonneg_right hj (exp_pos _).le)

theorem newMass_bound [Fintype ι] {J K : ℝ}
    (hc : Budget a C ρ W A (A+L))
    (hB : 1 ≤ B) (hBC : 4 * B^2 * (1+B) ≤ C)
    (hμ : 0 < μ) (hμC : 2 * (1 - exp (-μ))⁻¹ ≤ C)
    (hC : 1 ≤ C) (hR : 14*C ≤ R)
    (hsmall : boxFactor a C (Fintype.card ι) R ≤ 1)
    (hs : Physical B A D c) (hH : H ≤ B)
    (hg : ∀ u < L, (leg b P Q s n u).Regular H)
    (ht : Physical B (A+L) F d)
    (hρ : ∀ u < L, ρ (A+u) = b.ρ)
    (h₀ : ∀ j ∈ b.old, ∀ q : Band (σ j) (scale R a j.1),
      s.z j q = transfer (hs.regular ρ) q A (w j))
    (hh : ∀ u ≤ L, ∀ j : I, h (A+u) j =
      deviations (ht.regular ρ) (σ j.val) (scale R a j.val.1) (z j.val) (A+u))
    (hσ : ∀ j ∈ I, ‖σ j‖ + 2 ≤ C * scale R a j.1)
    (hkept : ∀ j ∈ I, j ∈ b.old → ‖w j‖ ≤ C ∧ ‖z j - w j‖ ≤ C * W 0)
    (homit : ∀ i ≤ A+L, ∀ j ∈ I, j ∉ b.old →
      exp (-((scale R a j.1)^2)/4) ≤ W i ∧ ‖z j‖ ≤ C)
    (hold : ∀ i < A, ∀ t ∈ Icc 0 (min (F i) (D i)),
        |F i-D i| + |d i t-c i t| ≤ B * W i)
    (hj : J ≤ B) (hk : K ≤ B)
    (hnew : ∀ u < L, newMass b I (trajectory b P Q s n u) (h (A+u)) ≤ W (A+u) →
      ∀ t ∈ Icc 0 (min (F (A+u)) (leg b P Q s n u).duration),
        |F (A+u) - (leg b P Q s n u).duration| +
        |d (A+u) t - (leg b P Q s n u).coeff t| ≤ Stage.envelope J K μ (A+n) W (A+u)) :
    ∀ u ≤ L, newMass b I (trajectory b P Q s n u) (h (A+u)) ≤
      boxFactor a C (Fintype.card ι) R * W (A+u) := by
  have he (v : ℕ) (hv : v ≤ L) :=
    newMass_eq (h := h) (z := z) (w := w) hs hH hg ht hρ h₀ (hh v hv) hv
  intro u hu
  rw [he u hu]
  refine packed_hbox (retained := fun _ j => decide (j ∈ b.old)) (A+n) hc
    hB hBC hμ hμC hC hR hsmall ht (physical_splice hs hH hg)
    ?_ hσ ?_ ?_ ?_ (A+u) (by omega)
  · intro j _
    have h₁ : 1 ≤ scale R a j.1 :=
      (by linarith only [hC,hR] : (1:ℝ) ≤ R).trans (scale_ge (by linarith) hc.growth _)
    exact ⟨zero_le_one.trans h₁,by nlinarith⟩
  · intro i _ j hmem hkeep
    exact hkept j hmem (of_decide_eq_true hkeep)
  · intro i hi j hmem hom
    exact homit i hi j hmem (of_decide_eq_false hom)
  intro i hi hm
  rcases lt_or_ge i A with hi'|hi'
  · rw [splice_before hi',Weights.Cluster.profile_before μ hi',add_zero]
    intro t ht
    rw [splice_before hi']
    exact hold i hi' t ht
  obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le hi'
  have hv : v < L := by omega
  rw [← he v hv.le] at hm
  rw [splice_after hv]
  intro t ht
  rw [splice_after hv]
  exact (hnew v hv hm t ht).trans (envelope_le hi' (hc.pos _ hi.le).le hj hk)

end Kirchhoff.Unified.Forecast.Packet
