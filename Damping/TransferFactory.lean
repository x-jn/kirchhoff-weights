module

public import Damping.TransferRow
public import Weights.OldCutScale
public import Kirchhoff.Cascade.SignedWindows

@[expose] public section

/-!
# The four moving cuts give frozen rows

The constants are chosen before the length of any edge. In particular
the lower velocity reserve and the ordinary Lipschitz bound do not use
the number of visits to the cut.
-/

noncomputable section
namespace Damping.Transfer.Modal

open Kirchhoff.Cascade Kirchhoff.Cascade.Factors Kirchhoff.Cascade.MarkTemplates
open Kirchhoff.Weights.CutReference Kirchhoff.Weights.Old
open Filter Set Metric

variable {ι : Type*} {Q : Set (ℝ × ℝ)}
variable {a f g β E D δ C T J : ℝ} {V : Set Key} {B : Fin 4 → MarkTemplates.Return}
    {y : Key → MarkTemplates.Pair} {L : Key → ℝ} {m : MovingMarks β E B V y L}
    {P : CutAssembly.System a f g β E y L} {Z : Four m P}

def fromCut (Z : Four m P) (d : Fin 4) (z : Profile.Quad)
    (j : Fin (modes d) ↪ ι) {e : Fin (modes d) → ℝ}
    (he : ∀ i, e i ^ 2 = 1) (hl : e (CutFrame.r d) = 1) (hu : e (CutFrame.k d) = 1)
    (hf : ∀ v, ‖(P d).b.frame v‖ = ‖v‖) (n : ℤ) : Row ι where
  size := modes d
  left := CutFrame.r d
  right := CutFrame.k d
  cut := (P d).b.signed he hl hu
  place := j
  h := rates a f g d z
  x q := (P d).b.signedPath he hf ((Z d).x (q,rates a f g d z))
  index := n

structure Reserve (P : CutAssembly.System a f g β E y L) (δ D C T J : ℝ) : Prop where
  time : D < T
  lower : 1 ≤ C * (2*δ)
  root : rootPrice C ≤ J
  lip : D ≤ J
  boxes : ∀ d, EdgeBounds P d δ C

theorem reserve (h : Room Z δ D) (ht : D < T) :
    ∀ᶠ C : ℝ in atTop, ∀ᶠ J : ℝ in atTop, Reserve P δ D C T J := by
  have hd : 0 < 2*δ := by have := h.positive; positivity
  filter_upwards [all_edge_bounds h,eventually_ge_atTop (1/(2*δ))] with C hb hc
  filter_upwards [eventually_ge_atTop (rootPrice C),eventually_ge_atTop D] with J hr hj
  exact ⟨ht,(div_le_iff₀ hd).mp hc,hr,hj,hb⟩


theorem fromCut_regular (h : Room Z δ D) (hr : Reserve P δ D C T J)
    (hq : Q ⊆ closedBall (β,E) δ) (d : Fin 4) {z : Profile.Quad} (hz : z ∈ closedBall 1 δ)
    (j : Fin (modes d) ↪ ι) {e : Fin (modes d) → ℝ}
    (he : ∀ i, e i ^ 2 = 1) (hl : e (CutFrame.r d) = 1) (hu : e (CutFrame.k d) = 1)
    (hf : ∀ v, ‖(P d).b.frame v‖ = ‖v‖) (n : ℤ) :
    (fromCut Z d z j he hl hu hf n).Regular Q C T J (C⁻¹*δ/2) D δ := by
  let p (q : ℝ × ℝ) := (q,rates a f g d z)
  have hx (q) (hq' : q ∈ Q) : p q ∈ inputs a f g β E d δ := ⟨(q,z),⟨hq hq',hz⟩,rfl⟩
  have hi q hq' := inputs_inside h d (hx q hq')
  have hb := hr.boxes d
  have hc := zero_lt_one.trans_le hb.one
  have hd := h.positive
  refine ⟨hd,hr.time,by positivity,?_,hr.lower,hr.root,?_,?_,hf,?_,?_,fun q hq' =>
    hb.energy _ (hx q hq')⟩
  · rw [show 2 * (C⁻¹*δ/2) = C⁻¹*δ by ring]
    have h₀ : p (β,E) ∈ inputs a f g β E d δ :=
      ⟨((β,E),z),⟨mem_closedBall_self hd.le,hz⟩,rfl⟩
    exact mul_le_mul_of_nonneg_right (hb.low _ h₀ (n+1)) hd.le
  · intro q hq'
    exact ((Z d).continued _ (hi q hq')).toOrbit.signed he hl hu hf
  · intro q hq'
    exact (h.windows d q (hq hq') z hz).signed he hl hu hf
  · intro q hq' q' hq''
    change ‖(P d).b.signedPath he hf ((Z d).x (p q)) -
      (P d).b.signedPath he hf ((Z d).x (p q'))‖ ≤ _
    rw [← dist_eq_norm, ((P d).b.signedPath_isometry he hf).dist_eq, dist_eq_norm]
    refine ((Z d).control.ordinary _ (hi q hq') _ (hi q' hq'')).trans ?_
    rw [← dist_eq_norm, show dist (p q) (p q') = dist q q' by
      dsimp only [p]
      rw [Prod.dist_eq,dist_self,max_eq_left dist_nonneg]]
    exact mul_le_mul_of_nonneg_right ((h.bounds d).1.trans hr.lip) dist_nonneg
  · intro q hq'
    have hu' := hb.beta _ (hx q hq')
    refine ⟨hb.one,(h.bound.trans hr.time).le,inputs_positive h d _ (hx q hq'),hu'.2,?_,
      hb.rate _ (hx q hq'),hb.square _ (hx q hq')⟩
    rw [mul_comm]
    exact (inv_le_iff_one_le_mul₀ hc).mp hu'.1

end Damping.Transfer.Modal

