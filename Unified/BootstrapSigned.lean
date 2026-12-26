module

public import Unified.BootstrapChart
public import Unified.BootstrapEstimate

@[expose] public section

/-!
# Frozen comparisons for the actual signed derivative table

The state argument and the two physical parameters vary. Each mode
frequency in the cut is kept fixed. The derivative used by the inverse
is evaluated at the original parameters and their original reference.
-/

noncomputable section
namespace Kirchhoff.Unified.Stage.Bootstrap

open Weights.Inverse Cascade Cascade.UniformInverse
open Cascade.EdgeTypes Cascade.EdgeSampling Cascade.Factors

variable {p M : ℕ} [NeZero p] {σ : Type}
    {a β E f g α H B L D ρ V J μ : ℝ}
    {b : Values p} {c : Cuts p σ} {x : Points p σ}
    {m : Layout (K p σ) (Fin M)}
    {P : Reference m S (ℝ × ℝ)} {q : Parameters m (ℝ × ℝ)}
    {Q : Set (ℝ × ℝ)} {Y O : m.States S} {w : Fin M → ℤ → ℝ}

/-- Only a local property of the reference at the two parameters and
the comparison of the physical output with a frozen ideal map. -/
structure Stops (a β E f g : ℝ) (b : Values p) (c : Cuts p σ) (x : Points p σ)
    (P : Reference m S (ℝ × ℝ)) (q : Parameters m (ℝ × ℝ))
    (Y O : m.States S) (w : Fin M → ℤ → ℝ) (α B : ℝ) : Prop where
  nominal : ∀ e i, P e i (β,E) = x (m.kind e) i.val
  orbit : ∀ e (i i' : Times m e), i'.val = i.val+1 →
    (c (m.kind e)).F (q e i, EdgeTypes.freq a f g b (m.kind e))
      i.val (P e i (q e i)) = P e i' (q e i)
  defect : ∀ e (i i' : Times m e), i'.val = i.val+1 →
    OutputComparison (Profile.weight α (Wiring.external I (m.kind e)) i.val)
      (Y e i) (O e i)
      ((c (m.kind e)).F (q e i, EdgeTypes.freq a f g b (m.kind e)) i.val (Y e i))
      (w e i.val * B)

def Domains (a β E f g : ℝ) (b : Values p) (c : Cuts p σ) (x : Points p σ)
    (ρ H : ℝ) : Prop :=
  ∀ (k : K p σ) (i : ℤ) (α : ℝ),
    ShotDomain (Cut.visits (EdgeSampling.base β E a f g b k) (x k) (Cut.tag i)) ρ H
      (fun u => (c k).F u i) (rowTransfer (c k) (CutFrame.axis (phase k)) (Cut.tag i))
      (Profile.weight α (Wiring.external I k) i)

theorem Stops.frozen
    (hs : Stops a β E f g b c x P q Y O w α B)
    (hdom : Domains a β E f g b c x ρ H) (hr : 0 < ρ)
    (hb : Bounds α H B L V J) (hα : 0 ≤ α) (hμ : α ≤ μ) (hD : 0 < D)
    (hreg : Regular P I α L Q) (he : ExternalSize P I μ L Q)
    (h₀ : (β,E) ∈ Q) (hq : ∀ e i, q e i ∈ Q)
    (hq' : ∀ e i, dist (q e i) (β,E) ≤ tolerance ρ H L D)
    (hy : NodeBound m I α w (Y-evaluate P q) D)
    (hsmall : ∀ e (i : Times m e), w e i.val * D ≤ tolerance ρ H L D) :
    Frozen P I (derivatives β E a f g b c x) q (β,E) Y O α H B (threshold H D) w := by
  intro e i i' hi
  let k := m.kind e
  let u := EdgeSampling.base β E a f g b k
  let v : Cut.Base (Axis k) := (q e i, EdgeTypes.freq a f g b k)
  have hv : ‖v-u‖ ≤ tolerance ρ H L D := by
    have h := hq' e i
    rw [dist_eq_norm] at h
    change ‖((q e i - (β,E)), EdgeTypes.freq a f g b k - EdgeTypes.freq a f g b k)‖ ≤ _
    rw [Prod.norm_def]
    exact max_le h (by simp only [sub_self,norm_zero]; exact (norm_nonneg _).trans h)
  refine ⟨(c k).F v i.val, hs.orbit e i i' hi, hs.defect e i i' hi, ?_⟩
  have hz : (u,P e i (β,E)) ∈ Cut.visits u (x k) (Cut.tag i.val) := by
    rw [hs.nominal]
    exact Cut.mem_visits _ _ _
  change LocalComparison ((c k).F v i.val) (fderiv ℝ ((c k).F u i.val) (x k i.val))
    (P e i (q e i)) (Y e i) (P e i (β,E)) _ _ _
  rw [show x k i.val = P e i (β,E) from (hs.nominal _ _).symm]
  refine ideal_step (hdom k i.val α) hr hb.one hb.lipschitz hD
    (fun j => ⟨Profile.weight_pos _ _ _ _,Profile.weight_le hα _ _ _⟩)
    hz hv ?_ ?_ (hy e i) (hsmall e i)
  · intro j
    exact (hreg e i j _ (hq _ _) _ h₀).trans (mul_le_mul_of_nonneg_left (hq' e i)
      (mul_nonneg (Profile.weight_pos ..).le hb.lipschitz))
  · intro j hj
    have hj' : j ≠ I k := by
      intro h
      rw [h] at hj
      simp [Profile.weight,Profile.exponent,Wiring.external_internal] at hj
    rw [Profile.weight,Profile.exponent,Wiring.external_other _ hj']
    exact he.weaken hb.lipschitz (by linarith only [hb.margin] : L ≤ H)
      hμ e i j hj' _ (hq e i)

end Kirchhoff.Unified.Stage.Bootstrap
