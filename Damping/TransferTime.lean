module

public import Damping.TransferFactory
public import Weights.OldCutReadings

@[expose] public section

/-!
# Uniform control of the moving comparison clock
-/

noncomputable section
namespace Damping.Transfer.Modal

open Kirchhoff.Cascade Kirchhoff.Cascade.Factors Kirchhoff.Cascade.MarkTemplates
open Kirchhoff.Weights.CutReference Kirchhoff.Weights.Old
open Set Metric Filter

variable {ι : Type*} {Q : Set (ℝ × ℝ)}
variable {a f g β E D δ C T J : ℝ} {V : Set Key} {B : Fin 4 → MarkTemplates.Return}
    {y : Key → MarkTemplates.Pair} {L : Key → ℝ} {m : MovingMarks β E B V y L}
    {P : CutAssembly.System a f g β E y L} {Z : Four m P}

theorem fromCut_duration (Z : Four m P) (d : Fin 4) (z : Profile.Quad)
    (j : Fin (modes d) ↪ ι) {e : Fin (modes d) → ℝ}
    (he : ∀ i, e i ^ 2 = 1) (hl : e (CutFrame.r d) = 1) (hu : e (CutFrame.k d) = 1)
    (hf : ∀ v, ‖(P d).b.frame v‖ = ‖v‖) (n : ℤ) (q : ℝ × ℝ) :
    (fromCut Z d z j he hl hu hf n).time q =
      (visitPeriod Z d (q,rates a f g d z) n).duration := by
  rw [visitPeriod,duration_cut]
  exact (P d).b.signed_time_path he hl hu hf _ _ _

theorem fromCut_lip {d : Fin 4} (h : BranchReadings Z d δ J)
    {z : Profile.Quad} (hz : z ∈ closedBall 1 δ)
    (j : Fin (modes d) ↪ ι) {e : Fin (modes d) → ℝ}
    (he : ∀ i, e i ^ 2 = 1) (hl : e (CutFrame.r d) = 1) (hu : e (CutFrame.k d) = 1)
    (hf : ∀ v, ‖(P d).b.frame v‖ = ‖v‖) (n : ℤ) {q q' : ℝ × ℝ}
    (hq : q ∈ closedBall (β,E) δ) (hq' : q' ∈ closedBall (β,E) δ) :
    let w := fromCut Z d z j he hl hu hf n
    |w.time q - w.time q'| ≤ J * dist q q' := by
  have hm (u) (h : u ∈ closedBall (β,E) δ) :
      (u,rates a f g d z) ∈ inputs a f g β E d δ := ⟨(u,z),⟨h,hz⟩,rfl⟩
  dsimp only
  rw [fromCut_duration,fromCut_duration]
  have hd := (h _ (hm q hq) _ (hm q' hq') n).1
  rwa [Prod.dist_eq,dist_self,max_eq_left dist_nonneg] at hd


structure Calibrated (Z : Four m P) (δ D C T J : ℝ) : Prop where
  room : Room Z δ D
  margin : Reserve P δ D C T J
  time : ∀ d, BranchReadings Z d δ J
  one : 1 ≤ J
  error : 1+C^2*T ≤ J
  radical : 2 ≤ C*δ

theorem calibrated (h : Room Z δ D) (ht : D < T) :
    ∀ᶠ C : ℝ in atTop, ∀ᶠ J : ℝ in atTop, Calibrated Z δ D C T J := by
  filter_upwards [reserve h ht,eventually_ge_atTop (2/δ)] with C hc hc'
  filter_upwards [hc,all_branch_readings h,eventually_ge_atTop 1,
    eventually_ge_atTop (1+C^2*T)] with J hj hr ho he
  exact ⟨h,hj,hr,ho,he,(div_le_iff₀ h.positive).mp hc'⟩

theorem Calibrated.basin (h : Calibrated Z δ D C T J) :
    ∃ d : ℝ, 0 < d ∧ d ≤ δ ∧ J*d ≤ δ/4 := by
  have hp := h.room.positive
  have hj := zero_lt_one.trans_le h.one
  exact ⟨min δ (δ/4/J),by positivity,min_le_left _ _,
    by rw [mul_comm]; exact (le_div_iff₀ hj).mp (min_le_right _ _)⟩

theorem Calibrated.speed (h : Calibrated Z δ D C T J) {u : ℝ} (hu : δ^2/2 ≤ u) :
    1 ≤ C * Real.sqrt u := by
  have hc := zero_le_one.trans (h.margin.boxes 0).one
  have he : δ/2 ≤ Real.sqrt u := by
    refine Real.le_sqrt_of_sq_le ?_
    linarith only [hu,sq_nonneg δ]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left he hc)
  linarith only [h.radical]

end Damping.Transfer.Modal

