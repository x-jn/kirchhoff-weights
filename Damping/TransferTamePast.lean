module

public import Damping.TransferSection
public import Damping.TransferTame
public import Damping.TransferWidth

@[expose] public section

/-!
# Far past on the physical modal path

The only input estimate comparing two endpoints is on the active
section chart. All passive estimates, the missing low velocity, the
unit change in the flux and the count of intermediate nodes have
already been accounted for.
-/

noncomputable section
namespace Damping.Transfer

open Damping.Waits ModalPath
open Kirchhoff Kirchhoff.Cascade.Products Kirchhoff.Unified.Stage
open Kirchhoff.Weights.Old (Controlled Period)
open Finset Real

variable {ι : Type*} [DecidableEq ι] {P : ModalPath ι}
variable {a R c θ α M B C L r β ω κ : ℝ} {U S H E : ℕ → ℝ} {p : ℕ → ℕ} {γ : ℝ → ℝ}
variable {s t n l K W : ℕ}

def unitAt (a R : ℝ) (S H : ℕ → ℝ) (p : ℕ → ℕ) (u : ℕ) :=
  freq R a (nodeGen S H p u)

def modalPeriods (P : ModalPath ι) (a R : ℝ) (S H : ℕ → ℝ) (p : ℕ → ℕ) (u : ℕ) :=
  (P.arc (unitAt a R S H p) u).period

def junctionPrice (C L M : ℝ) := ModalPath.price C (sectionPrice C L M) M

theorem tame_past (hw : Schedule a R U S H) (hp : Allowed S H W p)
    (hW : (W:ℝ)+1 ≤ S 0) (hK : Width a c B M r θ α K)
    (hC : 0 ≤ C) (hL : 0 ≤ L) (hM : 1 ≤ M) (hceil : Arcs.ceiling C ≤ M)
    (hcurv : 2 * (Arcs.ceiling C + 1) * Arcs.ceiling C ≤ M)
    (h : P.Local (unitAt a R S H p) C n) (htime : ∀ u < n, P.duration u ≤ M)
    (he : ∀ u < n, 0 ≤ E u) (htame : ∑ u ∈ range n, E u ≤ κ)
    (hκ : junctionPrice C L M * κ ≤ 1)
    (hr : ∀ u, u+1 < n → ∃ i, P.SectionRead (unitAt a R S H p) C L (E u) u i)
    (hβ : β ≤ 1) (hc : 0 < c) (hB : 0 ≤ B)
    (hlo : freq R a l ≤ B*ω) (hω : c * freq R a l ≤ ω)
    (hγ₀ : 0 ≤ γ ω) (hγ : 1 + γ ω ≤ U l) (hD : (B*total a R U H)^2 ≤ (2*M)⁻¹)
    (hl : K < l) (hend : t ≤ middle S H p (4*(l-K))) (hst : s ≤ t) (htn : t ≤ n) :
    Controlled (pastConst (2*M) a c * Real.exp (pastConst (2*M) a c * a⁻¹^K * H (l-1)))
      (segment (reducedStep (modalPeriods P a R S H p) a R ω
        (Real.sqrt β*γ ω/ω) S H p) s (t-s)) := by
  have hωp := (mul_pos hc (freq_pos hw.rpos hw.apos _)).trans_le hω
  have hk := shear_ratio_small hw hβ hB hωp hlo hγ₀ hγ hD
  have hm := zero_le_one.trans hM
  have hj := sectionPrice_nonneg hC hL hm
  have hbounds := h.internal_bound hC hj hm he htime (fun u hu => by
    obtain ⟨_, hr'⟩ := hr u hu
    exact h.read hu (htime _ (Nat.lt_of_succ_lt hu)) hr')
  have hρ : ∀ u ∈ Ico s t, 1 ≤ ω / unitAt a R S H p u :=
    fun _ hu => hK.unit.trans (ratio_lower hw hl hc hω hend (mem_Ico.mp hu).2)
  have hs := (h.sum_join hC htn hρ).trans (hbounds.trans
    ((mul_le_mul_of_nonneg_left htame (ModalPath.price_nonneg hC hj hm)).trans hκ))
  have hv (u : ℕ) (hu : u ∈ Ico s t) :
      (P.arc (unitAt a R S H p) u).Valid (2*M) (Real.sqrt β*γ ω/ω) := by
    have h₀ := (mem_Ico.mp hu).2.trans_le htn
    exact modal_fast (h.arc u h₀) hceil hcurv (htime u h₀) hk
  exact far_past hw hp hW hl (le_trans (by decide) hK.large) hc
    (by linarith : 1 ≤ 2*M) (small_shear hM hk) hK.fast hω hend hst hv hs

end Damping.Transfer
