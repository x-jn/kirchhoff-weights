module

public import Damping.TransferFuture
public import Unified.StageCalendar
public import Weights.OldTame

@[expose] public section

/-!
# Tame paths and actual physical damping

The local hypotheses use only coefficient and arrival-time errors.
In particular, the value at an interior middle can be read in two
different active sets. Their parameter difference is charged in
Readings.weight. This file restores the physical scalar losses as well.
-/

noncomputable section
namespace Damping.Transfer

open Damping.Waits
open Kirchhoff Kirchhoff.Cascade.Products Kirchhoff.Unified.Stage
open Kirchhoff.Weights.Old (Readings Reference Controlled Period length)
open Finset Real

variable {Q : Type*} [PseudoMetricSpace Q] {X : Readings Q} {P : Reference Q}
variable {a R θ M C B r ω κ α β : ℝ} {U S H : ℕ → ℝ} {p : ℕ → ℕ} {γ : ℝ → ℝ}
variable {W j s t n l K : ℕ}

/-- The shifted waiting budget bounds the rounding and active damping
errors at every source node on the path. -/
theorem reading_sum (hw : Schedule a R U S H) (hp : Allowed S H W p)
    (hW : (W:ℝ)+1 ≤ S 0)
    (h : ∑ u ∈ range n, (X.deviation u + X.variation u) ≤ κ) :
    ∑ u ∈ range n, X.weight (radius a R U S H p) u ≤ κ + 24 * total a R U H := by
  have he (u : ℕ) : X.weight (radius a R U S H p) u =
      (X.deviation u + X.variation u) + radius a R U S H p u := by
    unfold Readings.weight
    ring
  have hr : ∑ u ∈ range n, radius a R U S H p u ≤ 24 * total a R U H :=
    node_sum_le_finset (J := nodeGen S H p) (w := err U R a)
      (generation_count_uniform hw hp hW (range n)) (fun j => (hw.errpos j).le) hw.finite_shift
  simp only [he, sum_add_distrib] at h ⊢
  exact add_le_add h hr

def physicalLoss (A : ℕ → Period) (a R ν : ℝ) (S H : ℕ → ℝ) (p : ℕ → ℕ) (u : ℕ) :=
  ν / freq R a (nodeGen S H p u) * (A u).duration

omit [PseudoMetricSpace Q] in
theorem physicalLoss_nonneg (hw : Schedule a R U S H)
    (h : X.Local P (layout S H p) (radius a R U S H p) C M r n)
    (hM : 1 ≤ M) (hγ₀ : 0 ≤ γ ω) (β : ℝ) {u : ℕ} (hu : u < n) :
    0 ≤ physicalLoss X.arc a R (Real.sqrt β*γ ω) S H p u :=
  mul_nonneg (div_nonneg (mul_nonneg (Real.sqrt_nonneg _) hγ₀)
    (freq_pos hw.rpos hw.apos _).le) ((h.actual _ hu).1.pos hM).le

/-- Corollary 5.3 including the physical forward transfer. The two
bounds on ω may hold on an entire spectral interval. -/
theorem tame_future (hw : Schedule a R U S H) (hθ : θ < 1)
    (hS : ∀ j, S (j+1) ≤ a^θ * S j) (hp : Allowed S H W p) (hW : (W:ℝ)+1 ≤ S 0)
    (h : X.Local P (layout S H p) (radius a R U S H p) C M r n)
    (hP : P.Regular C) (hC : 1 ≤ C) (hcm : C^2 ≤ M) (hM : Real.exp 1 ≤ M)
    (hr : 0 ≤ r) (hr' : r < 1)
    (htame : ∑ u ∈ range n, X.weight (radius a R U S H p) u ≤ κ) (hκ : 2*C^2*κ ≤ 1)
    (hβ : β ≤ 1) (hB : 0 ≤ B) (hω : 0 < ω)
    (hlo : freq R a l ≤ B*ω) (hhi : ω ≤ B*freq R a l)
    (hγ₀ : 0 ≤ γ ω) (hγ : 1 + γ ω ≤ U l) (hD : (B*total a R U H)^2 ≤ (2*M)⁻¹)
    (hα : 0 < α) (hwide : B*a⁻¹^K ≤ slowThreshold M)
    (hcost : oldConst M r B * slowRatio a θ ^ (K+1) / (1-slowRatio a θ) ≤ α/32)
    (hR : Real.log (oldConst M r B) ≤ α/32 * S 0)
    (hmark : middle S H p (4*(l+K+1)) ≤ s) (hst : s ≤ t) (htn : t ≤ n) :
    let T := reducedStep X.arc a R ω (Real.sqrt β*γ ω/ω) S H p
    let d := physicalLoss X.arc a R (Real.sqrt β*γ ω) S H p
    let bound := cutoff α S l ^ (-(1/4) : ℝ)
    Controlled bound (segment T s (t-s)) ∧
    ‖segment (withLoss T d) s (t-s)‖ ≤ bound ∧
      ∀ z, length (segment (withLoss T d) s (t-s) z) ≤ bound * length z := by
  let D := X.data P C (radius a R U S H p)
  have hpos := hw.radius_pos p
  have hf := h.fits hpos hP hC hcm hr hr'.le
  have hs := hf.restrict (Nat.zero_le s) htn
  have he := (D.sub_drift (fun _ hu => h.error_nonneg hpos hu) hst htn).trans
    (Readings.error_sum htame P hκ)
  have hk := shear_ratio_small hw hβ hB hω hlo hγ₀ hγ hD
  have ho := future_bound hs hw hθ hS hp hW hM hr hr' hω hhi hk hα hwide hcost hR hmark hst he
  have hm := (Real.one_le_exp zero_le_one).trans hM
  have hd (u : ℕ) (hu : u ∈ Ico s t) :
      0 ≤ physicalLoss X.arc a R (Real.sqrt β*γ ω) S H p u :=
    physicalLoss_nonneg hw h hm hγ₀ β ((mem_Ico.mp hu).2.trans_le htn)
  exact ⟨ho, restored_bound hst hd ho⟩

end Damping.Transfer
