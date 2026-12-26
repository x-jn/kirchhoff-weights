module

public import Unified.BootstrapEnergy
public import Unified.BootstrapSigned
public import Unified.BootstrapReadings

@[expose] public section

/-!
# Uniform smallness on an observed orbit

All observations of the same chronological node use the same total
energy. The passive sets at its different readings may differ. The
individual losses are indexed by chronological steps, including at
the end of every edge.
-/

noncomputable section
namespace Kirchhoff.Unified.Stage.Bootstrap

open Weights.Inverse Cascade.UniformInverse
open Damping.Arcs Damping.Waits Damping.Extension Filter

variable {K : Type} {M W : ℕ} {m : Layout K (Fin M)} {ι : Type}
    {a R α β E F η H L D r : ℝ} {U S₀ H₀ : ℕ → ℝ} {p : ℕ → ℕ}
    {q : Parameters m (ℝ × ℝ)} {𝒰 𝒮 ℋ : ℝ → ℕ → ℝ}

def Observed (ι : Type) (q : Parameters m (ℝ × ℝ))
    (a R α β E F : ℝ) (U S₀ H₀ : ℕ → ℝ) (p : ℕ → ℕ) : Prop :=
  ∃ loss : ℕ → ℝ,
    (∀ k < middle S₀ H₀ p M, 0 ≤ loss k ∧ loss k ≤ F * radius a R U S₀ H₀ p k) ∧
    ∀ e (i : Times m e), ∃ (I B : Finset ι) (l : ι → ℕ) (x v : ι → ℝ → ℝ) (t : ℝ),
      PassiveSmall B l α S₀ x v t ∧
      energy I β x v t = update E loss (node m e i.val) ∧
      q e i = parameter I B β x v t

theorem Observed.close (h : Observed ι q a R α β E F U S₀ H₀ p)
    (hc : closeToBase ι a R α β E F η U S₀ H₀ W)
    (hp : Allowed S₀ H₀ W p)
    (hm : Weights.StageWeight.Fits m (edgeSteps S₀ H₀ p)) (e : Fin M) (i : Times m e) :
    dist (q e i) (β,E) ≤ η := by
  obtain ⟨loss,hl,ht⟩ := h
  obtain ⟨I,B,l,x,v,t,hpass,he,hq⟩ := ht e i
  have hr : node m e i.val ≤ middle S₀ H₀ p M :=
    (index_range hm ⟨e,i⟩).2.1.trans (middle_mono S₀ H₀ p e.isLt)
  rw [hq]
  exact (hc p hp (node m e i.val) loss (fun k hk => hl k (hk.trans_le hr))
    I B l x v t hpass he).2

/-- The parameter neighborhood can be smaller than the inverse's
linearization tolerance. Both are chosen before the stage. -/
theorem observed_scales (ι : Type) (h : Family a 𝒰 𝒮 ℋ)
    (hα : 0 < α) (hβ : 0 ≤ β) (E : ℝ) (hF : 0 ≤ F) (W : ℕ)
    (hη : 0 < η) (hr : 0 < r) (hH : 1 ≤ H) (hL : 0 ≤ L) (hD : 0 < D) :
    ∀ᶠ R : ℝ in atTop,
      closeToBase ι a R α β E F (min η (tolerance r H L D)) (𝒰 R) (𝒮 R) (ℋ R) W ∧
      ∀ p s, radius a R (𝒰 R) (𝒮 R) (ℋ R) p s * D ≤ tolerance r H L D := by
  have ht := tolerance_pos hr hH hL hD
  have hsmall := h.total_tendsto.mul_const D
  rw [zero_mul] at hsmall
  filter_upwards [h.schedules,parameters_close ι h hα hβ E hF (lt_min hη ht) W,
    hsmall.eventually_le_const ht] with R hs hc hu
  exact ⟨hc,fun _ _ => (mul_le_mul_of_nonneg_right (hs.err_le _) hD.le).trans hu⟩

end Kirchhoff.Unified.Stage.Bootstrap
