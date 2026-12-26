module

public import Weights.CutWitness
public import Weights.CutOpenGrowth
public import Kirchhoff.Cascade.MarkedDiagonal

@[expose] public section

/-!
# From discrete hyperbolic samples to the physical passive equation

A bounded pair of return gaps at the base parameter converts two
geometric estimates into physical exponential decay. Conversely,
physical decay at a nearby parameter implies boundedness for any
set of samples.
-/

noncomputable section

namespace Kirchhoff.Weights.CutOpen

open Filter Topology Hyperbolic Modal Cascade

variable {ι X : Type*} [Fintype ι] {β ρ : ℝ} {h : ι → ℝ} {z : State ι}

theorem transfer_limit {l : Filter X} {B : X → ℝ} {H : X → ι → ℝ} {Z : X → State ι} {R T : X → ℝ}
    {t : ℝ} (hB : Tendsto B l (𝓝 β)) (hH : Tendsto H l (𝓝 h)) (hZ : Tendsto Z l (𝓝 z))
    (hR : Tendsto R l (𝓝 ρ)) (hT : Tendsto T l (𝓝 t)) :
    Tendsto (fun x => passiveTransfer (B x) (H x) (Z x) (R x) (T x)) l
      (𝓝 (passiveTransfer β h z ρ t)) :=
  by
    have ht := (((hB.prodMk_nhds hH).prodMk_nhds hZ).prodMk_nhds hR).prodMk_nhds hT
    have ht' := ((contDiff_passiveTransfer_joint (ι := ι)).continuous.tendsto
      ((((β,h),z),ρ),t)).comp ht
    exact ht'

/-- Conservation bounds the entire profile even when the constant
coefficient is not strictly positive. -/
theorem profile_bounded (β : ℝ) (h : ι → ℝ) (z : State ι) :
    ∃ C, ∀ t, |Factors.profile β h z t| ≤ C := by
  refine ⟨β^2 + 2 * energy β z + 1, fun t => ?_⟩
  have he := energy_flow β h z t
  have hv : 0 ≤ ∑ i, (flow β h z t).2 i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hs : Factors.profile β h z t ^ 2 ≤ β^2 + 2 * energy β z := by
    unfold Factors.profile Modal.coeff
    unfold energy at *
    nlinarith
  exact abs_le.mpr ⟨by nlinarith [sq_nonneg (Factors.profile β h z t + 1)],
    by nlinarith [sq_nonneg (Factors.profile β h z t - 1)]⟩

theorem at_base {L R : ℕ → ℝ} (hn : NoPassiveDecay β h z ρ)
    (hL : Tendsto L atTop atBot) (hR : Tendsto R atTop atTop)
    (bL : ∃ B, ∀ n, |L (n + 1) - L n| ≤ B)
    (bR : ∃ B, ∀ n, |R (n + 1) - R n| ≤ B)
    (v : Plane)
    (dL : Decay (fun n => passiveTransfer β h z ρ (L n)) v)
    (dR : Decay (fun n => passiveTransfer β h z ρ (R n)) v) :
    v = 0 := by
  let F := fun t => passiveTransfer β h z ρ t v
  have hs : BoundStates.Solves (Factors.profile β h z) ρ (fun t => (F t).1)
      (fun t => (F t).2) := by
    simp only [F, passiveTransfer_apply]
    exact fun t => passiveColumn_solves β h z ρ v t t t Set.left_mem_uIcc
  obtain ⟨A,μ,hA,hμ,hm⟩ := hs.exponential_of_return_decay
    (profile_bounded β h z) hL hR bL bR dL dR
  have dx : BoundStates.Decays (fun t => (F t).1) :=
    .of_exponential hA hμ fun t => by simpa using (norm_fst_le _).trans (hm t)
  have dy : BoundStates.Decays (fun t => (F t).2) :=
    .of_exponential hA hμ fun t => by simpa using (norm_snd_le _).trans (hm t)
  exact hn v ((dx.tendsto_zero tendsto_abs_atBot_atTop).prodMk_nhds
    (dy.tendsto_zero tendsto_abs_atBot_atTop)) ((dx.tendsto_zero tendsto_abs_atTop_atTop).prodMk_nhds
    (dy.tendsto_zero tendsto_abs_atTop_atTop))

private theorem bounded_column {F : ℝ → Plane} (hc : Continuous F)
    (hl : Tendsto F atBot (𝓝 0)) (hr : Tendsto F atTop (𝓝 0)) :
    ∃ C, ∀ t, ‖F t‖ ≤ C := by
  obtain ⟨a,ha⟩ := eventually_atBot.mp
    (hl.norm.eventually (gt_mem_nhds (by simp : ‖(0 : Plane)‖ < 1)))
  obtain ⟨b,hb⟩ := eventually_atTop.mp
    (hr.norm.eventually (gt_mem_nhds (by simp : ‖(0 : Plane)‖ < 1)))
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max C 1, fun t => ?_⟩
  rcases le_total t a with ht | ht
  · exact (ha t ht).le.trans (le_max_right _ _)
  rcases le_total b t with hs | hs
  · exact (hb t hs).le.trans (le_max_right _ _)
  exact (hC t ⟨ht,hs⟩).trans (le_max_left _ _)

variable [TopologicalSpace X] {a : X}

/-- Parameter stability reduces to the uniform three-point inequalities
and continuity at each finite sample. The sample times need only cover
both ends with bounded jumps at the base parameter. -/
theorem moving_modal_persists {B : X → ℝ} {H : X → ι → ℝ} {Z : X → State ι} {P : X → ℝ}
    {L R : X → ℕ → ℝ}
    (hn : NoPassiveDecay (B a) (H a) (Z a) (P a))
    (hb₀ : ContinuousAt B a) (hh : ContinuousAt H a) (hz : ContinuousAt Z a) (hp : ContinuousAt P a)
    (hl : ∀ n, ContinuousAt (fun b => L b n) a)
    (hr : ∀ n, ContinuousAt (fun b => R b n) a)
    (hL : Tendsto (L a) atTop atBot) (hR : Tendsto (R a) atTop atTop)
    (bL : ∃ B, ∀ n, |L a (n + 1) - L a n| ≤ B)
    (bR : ∃ B, ∀ n, |R a (n + 1) - R a n| ≤ B)
    (tL : Tail (fun b n => passiveTransfer (B b) (H b) (Z b) (P b) (L b n)) a)
    (tR : Tail (fun b n => passiveTransfer (B b) (H b) (Z b) (P b) (R b n)) a) :
    ∀ᶠ b in 𝓝 a, NoPassiveDecay (B b) (H b) (Z b) (P b) := by
  have hk := persists tL tR
    (fun n => transfer_limit hb₀ hh hz hp (hl n)) (fun n => transfer_limit hb₀ hh hz hp (hr n))
    (at_base hn hL hR bL bR)
  filter_upwards [hk] with b hb
  intro v hx hy
  have hc : Continuous (fun t => passiveTransfer (B b) (H b) (Z b) (P b) t v) :=
    (continuous_passiveTransfer_comp continuous_const continuous_const
      continuous_const continuous_const continuous_id).clm_apply continuous_const
  obtain ⟨C, hC⟩ := bounded_column hc hx hy
  exact hb v ⟨C, fun n => hC _⟩ ⟨C, fun n => hC _⟩

/-- Specialization to the original stiffness and energy slice. -/
theorem modal_persists {H : X → ι → ℝ} {Z : X → State ι} {P : X → ℝ}
    {L R : X → ℕ → ℝ}
    (hn : NoPassiveDecay β (H a) (Z a) (P a))
    (hh : ContinuousAt H a) (hz : ContinuousAt Z a) (hp : ContinuousAt P a)
    (hl : ∀ n, ContinuousAt (fun b => L b n) a)
    (hr : ∀ n, ContinuousAt (fun b => R b n) a)
    (hL : Tendsto (L a) atTop atBot) (hR : Tendsto (R a) atTop atTop)
    (bL : ∃ B, ∀ n, |L a (n + 1) - L a n| ≤ B)
    (bR : ∃ B, ∀ n, |R a (n + 1) - R a n| ≤ B)
    (tL : Tail (fun b n => passiveTransfer β (H b) (Z b) (P b) (L b n)) a)
    (tR : Tail (fun b n => passiveTransfer β (H b) (Z b) (P b) (R b n)) a) :
    ∀ᶠ b in 𝓝 a, NoPassiveDecay β (H b) (Z b) (P b) :=
  moving_modal_persists (B := fun _ => β) hn continuousAt_const hh hz hp hl hr hL hR bL bR tL tR

end Kirchhoff.Weights.CutOpen
