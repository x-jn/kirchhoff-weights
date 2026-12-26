module

public import Kirchhoff.Slow.Generation

@[expose] public section

/-!
# A marked cut on the original first switching orbit

The signed matching argument selects a partition and samples the original
orbit. Here we retain the equality of the zero-th cut with a translated
point of *that* orbit. This allows a passive-oscillator test on the
elementary orbit to be used at the marked cut of the continued system.

The sampling and marking arguments adapt the corresponding constructions
in Jianuo Xu's `Kirchhoff.Slow.SampledCut`, `TripleGrid`, `TripleMarks`,
`NominalSwitches` and `Generation` (CC BY 4.0).
-/

noncomputable section

namespace Kirchhoff.Weights

open Filter Topology BoundedContinuousFunction
open Slow Slow.Matching Slow.TailCuts Modal Modal.Mark Cascade

section Sampling

variable {ι E : Type} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {r k : ι} {p : Cut.Base ι} {F : ℤ → E → E} {y : ℤ → E}
    {X : ℤ → E → State ι} {τ : ℤ → E → ℝ}
    {XL XR : E → State ι} {u v : E} {φ ψ : E → ℝ}
    {bL : Branch r r} {bR : Branch k k} {K R : ℝ} {z : State ι}

/-- Keep the phase shift of the sampled middle hit, using the landing
condition for the same partition as the inverse and return estimates. -/
theorem sampled_on_orbit (g : Grid)
    (hp : Tendsto (fun i => y (g.left i)) atBot (𝓝 u))
    (hq : Tendsto (fun i => y (g.right i)) atTop (𝓝 v))
    (hX : ∀ᶠ i in atBot, X (g.left i) = XL)
    (hY : ∀ᶠ i in atTop, X (g.right i) = XR)
    (hl : TailCuts.Endpoint p XL φ u bL) (hr : TailCuts.Endpoint p XR ψ v bR)
    (hτ : ∀ i, 0 < τ i (y i))
    (hL : Tendsto (fun j => elapsed (durations τ y) (g.left j) g.l)
      atBot (𝓝 (bL.time (p,land p XL φ r u))))
    (hR : Tendsto (fun j => elapsed (durations τ y) (g.right j) g.r)
      atTop (𝓝 (bR.time (p,land p XR ψ k v))))
    (ha : HitGerms p.1.1 p.2 F y X τ)
    (hd : ∀ i, DifferentiableAt ℝ (F i) (y i))
    (hi : Bilateral.HasInverse (fun i => fderiv ℝ (F i) (y i)) (fun _ => 1) K)
    (hb : ∀ i, ‖fderiv ℝ (F i) (y i)‖ ≤ R)
    (hk : 0 < p.2 k) (frame : Coords k ≃L[ℝ] Coords r)
    (hz : ∀ n, ∃ t, X n (y n) = flow p.1.1 p.2 z t) :
    ∃ fly : Branch r k, ∃ x : ℤ →ᵇ Coords r,
      (Cut.mk bL fly bR frame).Nominal p x (land p XL φ r u) (frame (land p XR ψ k v)) ∧
      ∃ t, start (p,x 0) = flow p.1.1 p.2 z t := by
  obtain ⟨s, hs⟩ := g.choose hp hq hX hY hl hr hτ hL hR
  obtain ⟨N,hN⟩ := hs.bound
  obtain ⟨fly,x,hx,hpoint⟩ := Cut.nominal_of_landings (p := p) (bL := bL) (bR := bR)
    (y := y ∘ s.start) (F := s.flights F) (T := HitGerms.time s F τ)
    frame (ha.grouped s).advances
    (fun i => (s.grouped_derivative ha.advances hd i).differentiableAt)
    (s.sampled_inverse ha.advances hd hi hb hN) hs.past hs.future
    hl.landing hr.landing
    (fun i hi => (hs.left i hi).2.1) (fun i hi => (hs.right i hi).2.1)
    hl.rank hr.rank
    (fun i hi => (hs.left i hi).2.2.1) (fun i hi => (hs.right i hi).2.2.1)
    (ha.grouped s).duration (hs.left_germ ha) (hs.middle_germ ha) (hs.right_germ ha)
    (hs.left_times ha) (hs.right_times ha) (hs.middle_time ha) hk
    ⟨hl.source, hl.positive, hl.fixed⟩ ⟨hr.source, hr.positive, hr.fixed⟩
  obtain ⟨t,ht⟩ := hz (s.start 0)
  have hn := hs.left 0 le_rfl
  rw [hn.1] at ht
  refine ⟨fly,x,hx,t + φ (y (s.start 0)),?_⟩
  rw [hpoint 0, ite_eq_left le_rfl, flow_add, ← ht]
  exact lift_read hn.2.1.meets.self_of_nhds

end Sampling

open Slow.Chain Slow.Chain.Pattern Slow.Chain.Pattern.Paired
open Certificate.Symbolic
open RawOrbit (Space)

set_option maxRecDepth 4096

variable {w : AllRows} {ε : ℝ} (D : Paired w ε)

section Triple

variable {r k : Fin 3} {bL : Branch r r} {bR : Branch k k} {φ ψ : Space → ℝ}

/-- The signed hit coordinates of the first switch are those of the
unreflected physical trajectory at the signed itinerary clock. -/
theorem grid_on_F
    (hl : TailCuts.Endpoint (signedBase .F (ordering .F) ε)
      (signed w ε .F .issuer (stageSign w ε 0) 0) φ (D.value .F .issuer 0) bL)
    (hr : TailCuts.Endpoint (signedBase .F (ordering .F) ε)
      (signed w ε .F .receiver (nextSign w ε .F (stageSign w ε 0)) 0)
        ψ (D.value .F .receiver 0) bR)
    (htl : bL.time (signedBase .F (ordering .F) ε,
      land (signedBase .F (ordering .F) ε) (signed w ε .F .issuer (stageSign w ε 0) 0)
        φ r (D.value .F .issuer 0)) =
        fullTime (before (dilation ε) .F) (D.point .F .issuer) (pastHits .F))
    (htr : bR.time (signedBase .F (ordering .F) ε,
      land (signedBase .F (ordering .F) ε)
        (signed w ε .F .receiver (nextSign w ε .F (stageSign w ε 0)) 0)
          ψ k (D.value .F .receiver 0)) =
        fullTime (after (dilation ε) .F) (D.point .F .receiver) (futureHits w ε .F))
    (frame : Coords k ≃L[ℝ] Coords r) :
    ∃ fly : Branch r k, ∃ x : ℤ →ᵇ Coords r,
      (Cut.mk bL fly bR frame).Nominal (signedBase .F (ordering .F) ε) x
        (land (signedBase .F (ordering .F) ε) (signed w ε .F .issuer (stageSign w ε 0) 0)
          φ r (D.value .F .issuer 0))
        (frame (land (signedBase .F (ordering .F) ε)
          (signed w ε .F .receiver (nextSign w ε .F (stageSign w ε 0)) 0)
            ψ k (D.value .F .receiver 0))) ∧
      ∃ t, start (signedBase .F (ordering .F) ε,x 0) =
        flow Flight.β (TripleFlight.freq (ordering .F) (ArcWord.side .F) (offset .F) ε)
          (TripleFlight.initial (ordering .F) (ArcWord.side .F) ε (D.value .F .connecting 0)) t := by
  obtain ⟨_,hi⟩ := D.inverse .F .connecting
  obtain ⟨_,hb⟩ := WordSolvers.physical_bounded (D.solution .F) .connecting
  have he := liftSign_sq .F (stageSign_sq w ε 0)
  have hs := D.hitGerms .F .connecting (ordering .F) he
  have ht := fun i => SignedGerms.duration_pos (D.good .F .connecting i)
  have hd := WordSolvers.physical_differentiable (D.solution .F) .connecting
  refine sampled_on_orbit (D.grid .F) (y := D.value .F .connecting)
    (X := signed w ε .F .connecting (stageSign w ε 0))
    (τ := fun _ => SignedGerms.τ (ArcWord.side .F) (offset .F) ε)
    ?_ ?_ ?_ ?_ hl hr ht ?_ ?_ hs hd hi hb (signedBase_pos .F (ordering .F) ε k) frame ?_
  · simpa only [add_zero] using! D.issuer_window .F 0
  · simpa only [add_zero] using! D.receiver_window .F 0
  · filter_upwards [eventually_le_atBot (0:ℤ)] with n hn
    exact D.incoming_signed .F _ hn
  · filter_upwards [eventually_ge_atTop (0:ℤ)] with n hn
    exact D.outgoing_signed .F _ hn
  · rw [htl]
    exact D.issuer_elapsed .F
  · rw [htr]
    exact D.receiver_elapsed .F
  · intro n
    have h := D.signedChart_flow .F .connecting (ordering .F) he n
    have plain (z : State (Fin 3)) : reflectPairs (liftSign .F (stageSign w ε 0)) z = z := by
      change reflectPairs 1 z = z
      ext i <;> simp [reflectPairs]
    rw [plain] at h
    exact ⟨_,h.symm⟩

end Triple

/-- Both endpoint periods and the crossing of the connecting orbit are
realized together. There is no second selection of an orbit. -/
theorem grid_marks_on_F (M : Marks w ε D.endpoints) (he : M.e = stageSign w ε) :
    ∃ b : Cut (signedSupport .F false 0) (signedSupport .F true 0),
      ∃ x : ℤ →ᵇ Coords (signedSupport .F false 0), ∃ l u,
      b.Nominal (signedBase .F (ordering .F) ε) x l u ∧
      start (signedBase .F (ordering .F) ε,l) = liftState (signedSupport .F false) (M.physical 0) ∧
      start (b.target (signedBase .F (ordering .F) ε,u)) =
        liftState (signedSupport .F true) (M.physical 1) ∧
      b.time 0 (signedBase .F (ordering .F) ε,l) =
        fullTime (before (dilation ε) .F) (D.point .F .issuer) (pastHits .F) ∧
      b.time 2 (signedBase .F (ordering .F) ε,u) =
        fullTime (after (dilation ε) .F) (D.point .F .receiver) (futureHits w ε .F) ∧
      b.frame = tripleFrame .F ∧
      ∃ t, start (signedBase .F (ordering .F) ε,x 0) =
        flow Flight.β (TripleFlight.freq (ordering .F) (ArcWord.side .F) (offset .F) ε)
          (TripleFlight.initial (ordering .F) (ArcWord.side .F) ε (D.value .F .connecting 0)) t := by
  have hv := M.stage he 1
  rw [← stageSign_F] at hv
  obtain ⟨hl,hpl⟩ := D.issuer_flow_period .F (ordering .F)
  obtain ⟨hr,hpr⟩ := D.receiver_flow_period .F (ordering .F)
  have hsg := stageSign_sq w ε 0
  have hsg' := nextSign_sq (w := w) (ε := ε) (j := .F) hsg
  obtain ⟨φ,bL,hL,htl,hs⟩ :=
    (D.exists_landing_issuer .F hsg (M.phaseTime 0) (M.stage he 0)
      (M.physical_mem 0)).periodic_branch (M.physical_mem 0) hsg hl hpl
  obtain ⟨ψ,bR,hR,htr,ht⟩ :=
    (D.exists_landing_receiver .F hsg' (M.phaseTime 1) hv
      (M.physical_mem 1)).periodic_branch (M.physical_mem 1) hsg' hr hpr
  obtain ⟨fly,x,hx,hz⟩ := grid_on_F D hL hR htl htr (tripleFrame .F)
  refine ⟨⟨bL,fly,bR,tripleFrame .F⟩,x,_,_,hx,hs,?_,htl,?_,rfl,hz⟩
  · simpa only [Cut.target, ContinuousLinearEquiv.symm_apply_apply] using! ht
  · simpa only [Cut.time, Function.comp_apply, Cut.target,
      ContinuousLinearEquiv.symm_apply_apply] using! htr

/-- The zero-th point of the F-cut is a time translate of the original
unreflected three-mode switch from the matched solution. -/
theorem switch_on_F (M : Marks w ε D.endpoints) (he : M.e = stageSign w ε) :
    ∃ N : CutAssembly.NominalEdge (dilation ε) 1 (18/5) (1/2000) (1001/2000) M.y M.T 0,
      N.v = linkSign w ε 0 ∧ N.b.frame = CutFrame.frame 0 ∧
      ∃ t, start (Cut.params (1/2000) (1001/2000) (rates ε 0), N.x 0) =
        flow Flight.β (TripleFlight.freq (ordering .F) (ArcWord.side .F) (offset .F) ε)
          (TripleFlight.initial (ordering .F) (ArcWord.side .F) ε (D.value .F .connecting 0)) t := by
  obtain ⟨b,z,l,t,hn,hl,ht,hL,hR,hf,hz⟩ := grid_marks_on_F D M he
  rw [switchBase_F] at hn hl ht hL hR hz
  refine ⟨M.nominalEdge D.choices 0 b z l t hn ?_ ?_ ?_ ?_, rfl, hf, hz⟩
  · rw [M.localState_left]
    exact hl.trans (congrArg (fun a => liftState a (M.physical 0)) (support_F false))
  · rw [M.localState_right _ (by decide)]
    exact ht.trans (congrArg (fun a => liftState a (M.physical 1)) (support_F true))
  · rw [localPeriod_left]
    exact hL
  · rw [localPeriod_right _ _ _ _ (by decide)]
    exact hR

/-- Choose all four cuts at the same marks, keeping the first switch. -/
theorem nominal_edges_on_F :
    ∃ M : Marks w ε D.endpoints,
    ∃ N : (r : Fin 4) → CutAssembly.NominalEdge
      (dilation ε) 1 (18/5) (1/2000) (1001/2000) M.y M.T r,
      M.e = stageSign w ε ∧
      (∀ r, (N r).v = linkSign w ε r) ∧
      (∀ r, (N r).b.frame = CutFrame.frame r) ∧
      ∃ t, start (Cut.params (1/2000) (1001/2000) (rates ε 0), (N 0).x 0) =
        flow Flight.β (TripleFlight.freq (ordering .F) (ArcWord.side .F) (offset .F) ε)
          (TripleFlight.initial (ordering .F) (ArcWord.side .F) ε (D.value .F .connecting 0)) t := by
  obtain ⟨M,he⟩ := D.vertices.stage_marks D.choices
  obtain ⟨N₀,hs₀,hf₀,hz⟩ := switch_on_F D M he
  choose N hs hf using fun r => (show ∃ N : CutAssembly.NominalEdge
    (dilation ε) 1 (18/5) (1/2000) (1001/2000) M.y M.T r,
    N.v = linkSign w ε r ∧ N.b.frame = CutFrame.frame r from D.edges M he r)
  refine ⟨M,Function.update N 0 N₀,he,?_,?_,?_⟩
  · intro r
    by_cases hr : r = 0
    · subst r
      rw [Function.update_self]
      exact hs₀
    · rw [Function.update_of_ne hr]
      exact hs r
  · intro r
    by_cases hr : r = 0
    · subst r
      rw [Function.update_self]
      exact hf₀
    · rw [Function.update_of_ne hr]
      exact hf r
  · rw [Function.update_self]
    exact hz

/-- Continuation preserves the nominal cut, including its choice of
the three-mode trajectory at the first switch. -/
theorem continued_on_F :
    ∃ M : Marks w ε D.endpoints,
    ∃ N : (r : Fin 4) → CutAssembly.NominalEdge
      (dilation ε) 1 (18/5) (1/2000) (1001/2000) M.y M.T r,
    ∃ P : CutAssembly.System (dilation ε) 1 (18/5) (1/2000) (1001/2000) M.y M.T,
      M.e = stageSign w ε ∧
      (∀ r, (N r).v = linkSign w ε r) ∧
      (∀ r, (N r).b.frame = CutFrame.frame r) ∧ CutAssembly.Extends P N ∧
      ∃ t, start (Cut.params (1/2000) (1001/2000) (rates ε 0), (N 0).x 0) =
        flow Flight.β (TripleFlight.freq (ordering .F) (ArcWord.side .F) (offset .F) ε)
          (TripleFlight.initial (ordering .F) (ArcWord.side .F) ε (D.value .F .connecting 0)) t := by
  obtain ⟨M,N,he,hn,hf,hz⟩ := nominal_edges_on_F D
  obtain ⟨P,hP⟩ := M.continue_system D.choices N
  exact ⟨M,N,P,he,hn,hf,hP,hz⟩


section Passive

variable {ι : Type*} [Fintype ι] {β ρ : ℝ} {h : ι → ℝ} {z : State ι}

/-- Only the zero passive phase can tend to zero in both time directions. -/
def NoPassiveDecay (β : ℝ) (h : ι → ℝ) (z : State ι) (ρ : ℝ) : Prop :=
  ∀ v : ℝ × ℝ, Tendsto (fun t => passiveTransfer β h z ρ t v) atBot (𝓝 0) →
    Tendsto (fun t => passiveTransfer β h z ρ t v) atTop (𝓝 0) → v = 0

/-- Pull the entire column back to the old time origin. Both limits of
the shifted column are limits at the corresponding ends of the same orbit. -/
theorem NoPassiveDecay.shift (hz : NoPassiveDecay β h z ρ) (s : ℝ) :
    NoPassiveDecay β h (flow β h z s) ρ := by
  intro v hl hr
  let u := passiveTransfer β h (flow β h z s) ρ (-s) v
  have hb : passiveTransfer β h z ρ s u = v := by
    simpa only [flow_neg, neg_neg] using
      passiveTransfer_reverse β h (flow β h z s) ρ (-s) v
  have hid : (fun t => passiveTransfer β h z ρ t u) =
      (fun t => passiveTransfer β h (flow β h z s) ρ t v) ∘ (fun t => -s + t) := by
    funext t
    rw [Function.comp_apply, passiveTransfer_add, ContinuousLinearMap.comp_apply, flow_neg]
  have hu : u = 0 := by
    apply hz
    · rw [hid]
      exact hl.comp (tendsto_atBot_add_const_left _ (-s) tendsto_id)
    · rw [hid]
      exact hr.comp (tendsto_atTop_add_const_left _ (-s) tendsto_id)
  rw [hu, map_zero] at hb
  exact hb.symm

/-- A zero extension leaves every passive column unchanged. -/
theorem NoPassiveDecay.lift {κ : Type*} [Fintype κ] (hz : NoPassiveDecay β h z ρ)
    (j : ι ↪ κ) {H : κ → ℝ} (hh : ∀ i, H (j i) = h i) :
    NoPassiveDecay β H (liftState j z) ρ := by
  intro v hl hr
  simp only [passiveTransfer_lift j hh] at hl hr
  exact hz v hl hr

/-- Reflections of complete active pairs leave the coefficient unchanged. -/
theorem NoPassiveDecay.reflect (hz : NoPassiveDecay β h z ρ) {e : ι → ℝ}
    (he : ∀ i, e i ^ 2 = 1) : NoPassiveDecay β h (reflectPairs e z) ρ := by
  intro v hl hr
  simp only [passiveTransfer_reflect he] at hl hr
  exact hz v hl hr

/-- The transfer test rules out any physical solution with both limits
zero. No rate of decay is required. -/
theorem NoPassiveDecay.solves (hz : NoPassiveDecay β h z ρ) {x v : ℝ → ℝ}
    (hs : BoundStates.Solves (Factors.profile β h z) ρ x v)
    (hl : Tendsto (fun t => (x t, v t)) atBot (𝓝 0))
    (hr : Tendsto (fun t => (x t, v t)) atTop (𝓝 0)) :
    ∀ t, x t = 0 ∧ v t = 0 := by
  have he : (fun t => passiveTransfer β h z ρ t (x 0, v 0)) = fun t => (x t, v t) := by
    funext t
    rw [passiveTransfer_apply]
    have hu : Passive.Solves ρ (Factors.profile β h z) x v 0 t := fun u _ => hs u
    have hsame := (passiveColumn_solves β h z ρ (x 0, v 0) 0 t).unique hu
      (Factors.profile_continuous β h z).continuousOn
      (by rw [passiveColumn_zero]) (by rw [passiveColumn_zero]) t Set.right_mem_uIcc
    exact Prod.ext hsame.1 hsame.2
  have hzero := hz (x 0, v 0) (he.symm ▸ hl) (he.symm ▸ hr)
  intro t
  have hev := congrFun he t
  change passiveTransfer β h z ρ t (x 0,v 0) = (x t,v t) at hev
  rw [hzero, map_zero] at hev
  exact ⟨congrArg Prod.fst hev.symm, congrArg Prod.snd hev.symm⟩

/-- In particular this test excludes the polynomially decaying solutions
used in the exceptional frequency set for the band construction. -/
theorem NoPassiveDecay.not_exceptional (hz : NoPassiveDecay β h z ρ) :
    ρ ∉ BoundStates.exceptional (Factors.profile β h z) := by
  rintro ⟨_, x, v, hs, hx, hv, t, ht⟩
  have hl := (hx.tendsto_zero tendsto_abs_atBot_atTop).prodMk_nhds
    (hv.tendsto_zero tendsto_abs_atBot_atTop)
  have hr := (hx.tendsto_zero tendsto_abs_atTop_atTop).prodMk_nhds
    (hv.tendsto_zero tendsto_abs_atTop_atTop)
  exact ht (hz.solves hs hl hr t).1

end Passive

/-- Apply the no-decay test on the original F switch to the *actual*
nominal point of the continued family. The frequencies are expressed
in the active-union order of the edge. -/
theorem continued_noDecay_on_F
    {M : Marks w ε D.endpoints}
    {N : (r : Fin 4) → CutAssembly.NominalEdge
      (dilation ε) 1 (18/5) (1/2000) (1001/2000) M.y M.T r}
    {P : CutAssembly.System (dilation ε) 1 (18/5) (1/2000) (1001/2000) M.y M.T}
    (hP : CutAssembly.Extends P N) {s : ℝ}
    (heq : start (Cut.params (1/2000) (1001/2000) (rates ε 0), (N 0).x 0) =
        flow Flight.β (TripleFlight.freq (ordering .F) (ArcWord.side .F) (offset .F) ε)
          (TripleFlight.initial (ordering .F) (ArcWord.side .F) ε (D.value .F .connecting 0)) s)
    (h : NoPassiveDecay Flight.β
        (TripleFlight.freq (ordering .F) (ArcWord.side .F) (offset .F) ε)
        (TripleFlight.initial (ordering .F) (ArcWord.side .F) ε (D.value .F .connecting 0))
        (dilation ε * (18/5))) :
    let e := Factors.Profile.nominal (dilation ε) 1 (18/5) 0
    NoPassiveDecay (1/2000) (Factors.triple e) (CutAssembly.w P e) (dilation ε * (18/5)) := by
  intro e
  have hf : ∀ i, Factors.triple e (MarkTemplates.placement 0 i) =
      TripleFlight.freq (ordering .F) (ArcWord.side .F) (offset .F) ε i := by
    intro i
    change rates ε 0 i = (signedBase .F (ordering .F) ε).2 i
    rw [switchBase_F]
    rfl
  have hw := (hP.nominal_data 0).1
  change CutAssembly.w P e = liftState (MarkTemplates.placement 0)
    (start (Cut.params (1/2000) (1001/2000) (rates ε 0), (N 0).x 0)) at hw
  rw [hw, heq]
  exact (h.shift s).lift (MarkTemplates.placement 0) hf

end Kirchhoff.Weights
