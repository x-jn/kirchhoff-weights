module

public import Unified.InverseIdealRead
public import Weights.OldCutPeriod
public import Damping.ArcsDriven

@[expose] public section

/-!
# The ideal period in the selection table

Only the normalized interval is used in the comparison. The physical
ideal solution need not be a global flow outside the time window.
-/

noncomputable section
namespace Kirchhoff.Unified.Stage.Ideal

open Modal Modal.Mark Cascade Cascade.Cut Cascade.ReturnResidual
open Weights.Old (Period cutPeriod modalPeriod)
open Damping.Arcs Set
open Gevrey.Averaging (Admissible)

variable {ι : Type} [Fintype ι] [DecidableEq ι] {r k : ι}
    {L : Type} [DecidableEq L] {A : Finset L}
    {H T t K δ : ℝ} {η : L → ℝ} {y w : L → ℝ → ℝ}
    {e : ι ≃ ↥A} {u : Axis r ≃ Axis k} {b : Cut r k}
    {n : ℤ} {p : Base ι} {x : Coords r} {P : Period}

theorem period_eq :
    cutPeriod b (tag n) (p,x) =
      modalPeriod p.1.1 p.2 (state b p n x) (b.time (tag n) (p,x)) := by
  unfold state
  rcases lt_trichotomy n 0 with hn|hn|hn
  · have hg : tag n = 0 := ite_eq_left hn
    rw [hg,ite_eq_left hn.le]
    rfl
  · subst n
    rw [ite_eq_left le_rfl]
    rfl
  · have hg : tag n = 2 := by simp [tag,hn.not_gt,hn.ne']
    rw [hg,ite_eq_right hn.not_ge]
    rfl

theorem cut_period (hf : b.frame = CutFrame.transport u)
    (h : Bounded A p.1.1 H T 0 0 η 0 y w)
    (he : ∀ j, η (e j).val = p.2 j)
    (hi : sample A y w 0 = Damping.Arcs.start (low e r k n) 1 p.1.1 p.1.2 (chart e u n x))
    (ht : t ∈ Icc 0 T) (hs : t = b.time (tag n) (p,x))
    (hh : ceiling H ≤ K) (ha : Admissible K t)
    (hc : Period.Close (Period.ofPhysical (stiffness A p.1.1 y) t) P δ) :
    Period.Valid K (cutPeriod b (tag n) (p,x)) ∧
    Period.Close (cutPeriod b (tag n) (p,x)) P δ := by
  have hz := pull_flow h he (pull_start hf hi)
  have hr := h.control.enlarge hh
  have hq : EqOn (Hill.profile p.1.1 p.2 (state b p n x)) (stiffness A p.1.1 y) (Icc 0 t) := by
    intro v hv
    rw [Hill.profile,← hz (Icc_subset_Icc_right ht.2 hv)]
    exact pull_coeff ..
  rw [period_eq,← hs,modalPeriod]
  refine ⟨Period.Valid.of_physical (Hill.profile_continuous ..) ha hr.one ?_,hc.1,?_⟩
  · intro v hv
    rw [hq hv]
    have hv' : v ∈ Icc 0 T := Icc_subset_Icc_right ht.2 hv
    exact ⟨by rw [← one_div,div_le_iff₀' hr.pos]; exact hr.lower v hv',hr.upper v hv'⟩
  · intro v hv
    have hv' : t*v ∈ Icc 0 t := ⟨mul_nonneg ht.1 hv.1,mul_le_of_le_one_right ht.1 hv.2⟩
    change |Hill.profile _ _ _ (t*v) - P.curve v| ≤ δ
    rw [hq hv']
    exact hc.2 v hv

end Kirchhoff.Unified.Stage.Ideal
