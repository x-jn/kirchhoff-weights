module

public import Weights.CutCommon
public import Weights.CutJointGap
public import Weights.CutJointFree
public import Weights.FactorsNominal
public import Weights.CutOpen

@[expose] public section

/-!
# One joint parameter neighborhood for the certified slow chain

Both extra hyperbolic traces, the elliptic trace, and the full passive
exclusion use the same references, while the scalar parameters and the
four frequency factors vary independently.
-/

noncomputable section

namespace Kirchhoff.Weights.CutReference

open Filter Set Metric Modal Modal.Mark Cascade Cascade.MarkTemplates Cascade.Factors CutAssembly
open scoped Topology ContDiff

variable {a f g β E : ℝ} {V : Set Key} {B : Fin 4 → Return}
    {y : Key → Pair} {T : Key → ℝ} {m : MovingMarks β E B V y T}
    {P : System a f g β E y T} {X : Four m P} {δ δ' D : ℝ}

theorem Room.shrink (H : Room X δ D) (h : 0 < δ') (hle : δ' ≤ δ) :
    Room X δ' D := by
  have hq := closedBall_subset_closedBall (x := (β,E)) hle
  have hz := closedBall_subset_closedBall (x := (1 : Profile.Quad)) hle
  exact ⟨h,H.bound,hle.trans_lt H.small,hle.trans_lt H.beta,hle.trans_lt H.energy,
    fun r => hle.trans (H.rates r), H.bounds,
    fun r q hq' z hz' => H.inside r q (hq hq') z (hz hz'),
    fun r z hz' => H.slice r z (hz hz'),
    fun r q hq' z hz' => (H.windows r q (hq hq') z (hz hz')).mono
      le_rfl h.le hle hle hle hle⟩

def Free (X : Four m P) (s : Parameters) : Prop :=
  let p := input a f g 0 s
  NoPassiveDecay p.1.1 p.2 (start (p,(X 0).x p 0)) (a*g*s.2 3)

theorem free_near (X : Four m P) (ha : 0 < a)
    (ht : Coupled.TraceTests a f g β y T (fun _ => 1))
    (hn : NoPassiveDecay β (triple (Profile.nominal a f g 0))
      (CutAssembly.w P (Profile.nominal a f g 0)) (a*g)) :
    ∀ᶠ s in 𝓝 (center β E), Free X s := by
  let e := Profile.nominal a f g 0
  have hv := NoPassiveDecay.of_lift (placement e.1)
    (H := triple e) (h := active e)
    (z := Cut.initial β E (active e) ((P e.1).x (active e)))
    (fun i => congrFun (placement_active e) i) hn
  have hh (d : Bool) : 2 < m.score a 0 (nominalRates a f g 0) d
      (((β,E),nominalRates a f g 0),a*g) := by
    change 2 < value m a f g 0 d (center β E) (a*g)
    rw [value_center ha ((X 0).anchors d)]
    cases d
    · simpa only [mul_one,Profile.nominal] using ht.left
    · simpa only [mul_one,Profile.nominal] using ht.right
  have hu := (X 0).free_near hh hv
  have hc : Continuous (fun s : Parameters => (input a f g 0 s,a*g*s.2 3)) :=
    (input_smooth a f g 0).continuous.prodMk
      (continuous_const.mul ((continuous_apply _).comp continuous_snd))
  have hs := hc.tendsto (center β E)
  change Tendsto _ _ (𝓝 (((β,E),nominalRates a f g 0),a*g*1)) at hs
  rw [mul_one] at hs
  exact hs.eventually hu

/-- The same normalized two-mode return chart is valid at each
endpoint throughout the common neighborhood. -/
def MarkChecks (m : MovingMarks β E B V y T) (a f g : ℝ) (s : Parameters) : Prop :=
  ∀ r d,
    let k := anchor a r (pair r) d (nominalRates a f g r)
    let w := normalized a r (pair r) d (input a f g r s)
    ContDiffAt ℝ ∞ (m.state k) w ∧ ContDiffAt ℝ ∞ (m.period k) w ∧
      MarkAt (B k.1) w (m.state k w) (m.period k w) ∧
      m.state k ((β,E),w.2) = y (k.1,w.2) ∧ m.period k ((β,E),w.2) = T (k.1,w.2)

theorem marks_near (X : Four m P) :
    ∀ᶠ s in 𝓝 (center β E), MarkChecks m a f g s := by
  refine eventually_all.mpr fun r => eventually_all.mpr fun d => ?_
  let k := anchor a r (pair r) d (nominalRates a f g r)
  let w := normalized a r (pair r) d ∘ input a f g r
  have hk : k ∈ V := (X r).anchors d
  have hw : Tendsto w (𝓝 (center β E)) (𝓝 ((β,E),k.2)) :=
    ((smooth_normalized a r (pair r) d).continuous.comp (input_smooth a f g r).continuous).tendsto _
  filter_upwards [hw.eventually (m.local_return _ hk),hw.snd_nhds.eventually (m.agree _ hk)]
    with s h₁ h₂
  exact ⟨h₁.1,h₁.2.1,h₁.2.2,h₂⟩

structure JointRoom (X : Four m P) (δ D : ℝ) : Prop extends Room X δ D where
  marks : ∀ q ∈ closedBall (β,E) δ, ∀ z ∈ closedBall (1 : Profile.Quad) δ,
    MarkChecks m a f g (q,z)
  tests : ∀ q ∈ closedBall (β,E) δ, ∀ z ∈ closedBall (1 : Profile.Quad) δ,
    Tests m a f g (q,z) δ
  free : ∀ q ∈ closedBall (β,E) δ, ∀ z ∈ closedBall (1 : Profile.Quad) δ,
    Free X (q,z)

theorem joint_room_with (H : Room X δ D) (ha : 0 < a)
    (ht : Coupled.TraceTests a f g β y T (fun _ => 1))
    (hn : NoPassiveDecay β (triple (Profile.nominal a f g 0))
      (CutAssembly.w P (Profile.nominal a f g 0)) (a*g))
    {Q : Parameters → ℝ → Prop}
    (h₀ : ∀ᶠ w : Parameters × ℝ in 𝓝 (center β E,0), Q w.1 w.2) :
    ∃ η, 0 < η ∧ η ≤ δ ∧ JointRoom X η D ∧
      ∀ q ∈ closedBall (β,E) η, ∀ z ∈ closedBall (1 : Profile.Quad) η, Q (q,z) η := by
  have h₁ := tests_near m ha (fun r => (X r).anchors) ht
  have h₂ := (continuous_fst.tendsto (center β E,(0:ℝ))).eventually (free_near X ha ht hn)
  have h₃ := (continuous_fst.tendsto (center β E,(0:ℝ))).eventually (marks_near X)
  obtain ⟨d,hd,hs⟩ := nhds_basis_closedBall.eventually_iff.mp (h₀.and (h₃.and (h₁.and h₂)))
  let η := min d δ
  have hη : 0 < η := lt_min hd H.positive
  have good (q) (hq : q ∈ closedBall (β,E) η) (z) (hz : z ∈ closedBall (1 : Profile.Quad) η) :
      Q (q,z) η ∧ MarkChecks m a f g (q,z) ∧ Tests m a f g (q,z) η ∧ Free X (q,z) := by
    have hw : ((q,z),η) ∈ closedBall (center β E,(0:ℝ)) d := by
      rw [mem_closedBall, Prod.dist_eq,center, Prod.dist_eq, dist_zero_right, Real.norm_eq_abs,
        abs_of_pos hη]
      exact (max_le (max_le (mem_closedBall.mp hq) (mem_closedBall.mp hz)) le_rfl).trans
        (min_le_left _ _)
    exact hs hw
  refine ⟨η,hη,min_le_right _ _,⟨H.shrink hη (min_le_right _ _),?_,?_,?_⟩,?_⟩
  · exact fun q hq z hz => (good q hq z hz).2.1
  · exact fun q hq z hz => (good q hq z hz).2.2.1
  · exact fun q hq z hz => (good q hq z hz).2.2.2
  · exact fun q hq z hz => (good q hq z hz).1

theorem joint_room (H : Room X δ D) (ha : 0 < a)
    (ht : Coupled.TraceTests a f g β y T (fun _ => 1))
    (hn : NoPassiveDecay β (triple (Profile.nominal a f g 0))
      (CutAssembly.w P (Profile.nominal a f g 0)) (a*g)) :
    ∃ η, 0 < η ∧ η ≤ δ ∧ JointRoom X η D := by
  obtain ⟨η,h,h',hJ,_⟩ := joint_room_with H ha ht hn (Q := fun _ _ => True) (Eventually.of_forall fun _ => trivial)
  exact ⟨η,h,h',hJ⟩

open Slow Slow.Chain Slow.Chain.Pattern Certificate.Symbolic

/-- One choice of continued cut and one positive compact radius carry
all seven strict trace tests and the passive exclusion on the F switch. -/
theorem chain_tests {w : AllRows} {ε : ℝ} {L : Paired w ε}
    (M : Marks w ε L.endpoints)
    (P : System (dilation ε) 1 (18/5) (1/2000) (1001/2000) M.y M.T)
    (ht : NominalTests M P) :
    ∃ m : MovingMarks (1/2000) (1001/2000) M.B M.V M.y M.T, ∃ X : Four m P,
      ∃ η D, JointRoom X η D := by
  obtain ⟨m,X,δ,D,h⟩ := chain_room M P
  obtain ⟨η,_,_,hη⟩ := joint_room h (zero_lt_one.trans L.choices.grows)
    (Coupled.nominal_traces M ht) ht.free
  exact ⟨m,X,η,D,hη⟩

end Kirchhoff.Weights.CutReference
