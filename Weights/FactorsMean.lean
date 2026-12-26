module

public import Weights.FactorsLong
public import Weights.FactorsRegularity
public import Weights.FactorsChain

@[expose] public section

/-!
# Common mean at the ideal long marks

For each admissible pair of stiffness and energy parameters, the entire
normalized curve of the coefficient is independent of the generation.
At the nominal physical parameters this is the curve of the original
two-mode mark and of the actual continued piece used by the passive
itinerary. Rounding is not involved in these identities.
-/

noncomputable section
namespace Kirchhoff.Weights.Coupled

open Slow Slow.Chain Slow.Chain.Pattern Cascade Certificate.Symbolic
open Cascade.Factors Cascade.MarkTemplates Filter Topology Modal Modal.Mark
open Set Metric Homogeneous

variable {w : AllRows} {ε : ℝ} {D : Paired w ε} {M : Marks w ε D.endpoints}
  {Q : Set Physical} {X : Set ℝ} {F : (M.B 0).Family}
  {p : ℕ} [NeZero p] {z : Param p}

/-- Coefficient on the undilated reference orbit. -/
def common {b : Return} (F : b.Family) (q : Physical) (v : ℝ) : Old.Period :=
  orbit F (longData q v)

/-- Return in the generation time unit. -/
def longPeriod {b : Return} (F : b.Family) (q : Physical) (z : Param p) (j : ℕ) : Old.Period :=
  orbit F (dilate (longData q (Real.exp (z none))) (χ z j))

theorem LongFamily.returns (H : LongFamily M F Q X) {q : Physical} (hq : q ∈ Q)
    {v d : ℝ} (hv : v ∈ X) (hd : d ∈ X) :
    let y := dilate (longData q v) d
    state F y ∈ sectionSet q.1 q.2 0 ∧ 0 < period F y ∧
      Function.Periodic (flow q.1 (d • longRate 1 (18/5) v) (state F y)) (period F y) := by
  intro y
  obtain ⟨h,hp,h',hw⟩ := H.scale q hq v hv d hd
  have he := (retime F h (H.pos d hd) h' hw).2
  have hs : F.point y ∈ Modal.Mark.domain q.1 q.2 0 := (M.B 0).valid (F.source h')
  refine ⟨lift_mem_section hs, he.symm ▸ div_pos hp (H.pos d hd), ?_⟩
  exact periodic_of_return (F.periodic h')

theorem LongFamily.curve (H : LongFamily M F Q X) {q : Physical} (hq : q ∈ Q)
    (hv : Real.exp (z none) ∈ X) (j : ℕ) (hj : χ z j ∈ X) :
    (longPeriod F q z j).curve = (common F q (Real.exp (z none))).curve := by
  obtain ⟨h,_,h',hw⟩ := H.scale q hq _ hv _ hj
  exact Homogeneous.curve F h (H.pos _ hj) h' hw

theorem LongFamily.mean (H : LongFamily M F Q X) {q : Physical} (hq : q ∈ Q)
    (hv : Real.exp (z none) ∈ X) (j : ℕ) (hj : χ z j ∈ X) :
    (longPeriod F q z j).meanValue = (common F q (Real.exp (z none))).meanValue :=
  congrArg Old.mean (H.curve hq hv j hj)

theorem LongFamily.lipschitz (H : LongFamily M F Q X) :
    ∃ C : ℝ, 0 < C ∧ ∀ v ∈ X, ∀ q ∈ Q, ∀ q' ∈ Q,
      (∀ u ∈ Icc (0:ℝ) 1, |(common F q v).curve u - (common F q' v).curve u| ≤
        C * dist q q') ∧
      |(common F q v).meanValue - (common F q' v).meanValue| ≤ C * dist q q' := by
  let S := (fun w : Physical × ℝ => longData w.1 w.2) '' (Q ×ˢ X)
  have hs : IsCompact S := (H.compact.prod H.compact_factors).image continuous_longData
  have hS : S ⊆ F.base := by
    rintro _ ⟨⟨q,v⟩,⟨hq,hv⟩,rfl⟩
    exact (H.scale q hq v hv 1 (mem_of_mem_nhds H.factors)).1
  obtain ⟨C,hC,h⟩ := Homogeneous.lipschitz F hs hS
  refine ⟨C,hC,fun v hv q hq q' hq' => ?_⟩
  have hm (u : Physical) (hu : u ∈ Q) : longData u v ∈ S := ⟨(u,v),⟨hu,hv⟩,rfl⟩
  have he : dist (longData q v) (longData q' v) = dist q q' := by
    simp [longData, Prod.dist_eq]
  simpa only [he, common] using h _ (hm q hq) _ (hm q' hq')

theorem LongFamily.original_curve (H : LongFamily M F Q X)
    (hv : Real.exp (z none) ∈ X) (j : ℕ) (hj : χ z j ∈ X) :
    let h := χ z j • longRate 1 (18/5) (Real.exp (z none))
    (Old.modalPeriod (1/2000) h (M.y (0,h)) (M.T (0,h))).curve =
      (common F anchor (Real.exp (z none))).curve := by
  intro h
  obtain ⟨_,hs,ht⟩ := H.original _ hv _ hj
  rw [← hs, ← ht]
  exact H.curve (mem_of_mem_nhds H.physical) hv j hj

theorem LongFamily.physical_curve (H : LongFamily M F Q X)
    (hv : Real.exp (z none) ∈ X) (j : ℕ) (hj : χ z j ∈ X) :
    let a := dilation ε
    let b := Coupled.factors z
    (Old.Period.ofPhysical (coeffAt (1/2000) a 1 (18/5) b M.y (4*j))
      (physicalDuration a 1 (18/5) b M.T (4*j))).curve =
        (common F anchor (Real.exp (z none))).curve := by
  intro a b
  have ha : 0 < a := zero_lt_one.trans D.choices.grows
  let h := χ z j • longRate 1 (18/5) (Real.exp (z none))
  have hω : markFreq a 1 (18/5) b (4*j) = a^j • h := by
    rw [longFreq, mul_smul]
  have he : MarkTemplates.atMark a 1 (18/5) b (4*j) = (0,h) :=
    longKey ha 1 (18/5) z j
  have hc : profile (1/2000) (a^j • h) (M.y (0,h)) =
      fun t => Hill.profile (1/2000) h (M.y (0,h)) (a^j*t) := by
    funext t
    rw [profile, Hill.profile, flow_dilate]
  rw [coeffAt, markProfiles, Function.comp_apply, physicalDuration,
    show 4*j/4 = j by omega, he, hω, hc, Old.Period.retime_curve _ _ (pow_pos ha _)]
  exact H.original_curve hv j hj

theorem path_curve {a f g β E : ℝ} {y : Key → Pair} {T : Key → ℝ}
    (P : CutAssembly.System a f g β E y T) (ha : 0 < a) (b : Values p) (m : ℕ) :
    (Old.Period.ofPhysical (path P b m).P (path P b m).S).curve =
      (Old.Period.ofPhysical (coeffAt β a f g b y m) (physicalDuration a f g b T m)).curve := by
  have hs := source (β := β) (b := b) (f := f) (g := g) (y := y) (T := T)
    (v := fun _ : Unit => fun _ _ => 1) (fun _ => CutAssembly.w P)
    (fun _ => CutAssembly.L P) (fun _ => CutAssembly.R P) (fun _ => ()) ha (by simp) m
  have hc : (path P b m).P = fun t => coeffAt β a f g b y m (t / a^(m/4)) := hs.1
  have ht : (path P b m).S = a^(m/4) * physicalDuration a f g b T m := hs.2
  rw [hc, ht]
  funext u
  simp only [Old.Period.ofPhysical, mul_assoc, mul_div_cancel_left₀ _ (pow_pos ha _).ne']

/-- The actual incident piece, in generation time units. -/
theorem LongFamily.piece_curve (H : LongFamily M F Q X)
    (P : CutAssembly.System (dilation ε) 1 (18/5) (1/2000) (1001/2000) M.y M.T)
    (hv : Real.exp (z none) ∈ X) (j : ℕ) (hj : χ z j ∈ X) :
    let e := path P (Coupled.factors z) (4*j)
    (Old.Period.ofPhysical e.P e.S).curve =
      (common F anchor (Real.exp (z none))).curve :=
  (path_curve P (zero_lt_one.trans D.choices.grows) _ _).trans (H.physical_curve hv j hj)

/-- The common mean as a physical integral. Integrability and positivity
of the period are explicit. -/
theorem LongFamily.integral (H : LongFamily M F Q X) {q : Physical} (hq : q ∈ Q)
    (hv : Real.exp (z none) ∈ X) (j : ℕ) (hj : χ z j ∈ X) :
    let x := dilate (longData q (Real.exp (z none))) (χ z j)
    let c := Hill.profile q.1 x.2 (state F x)
    let T := period F x
    0 < T ∧ IntervalIntegrable c MeasureTheory.volume 0 T ∧
    (∫ t in (0:ℝ)..T, c t) / T = (common F q (Real.exp (z none))).meanValue := by
  intro x c T
  have ht : 0 < T := (H.returns hq hv hj).2.1
  have hc : Continuous c := Hill.profile_continuous _ _ _
  refine ⟨ht,hc.intervalIntegrable _ _,?_⟩
  rw [← Old.Period.mean_physical c ht]
  exact H.mean hq hv j hj

end Kirchhoff.Weights.Coupled
