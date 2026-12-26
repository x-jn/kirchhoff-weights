module

public import Kirchhoff.Dynamics.SampledInverse
public import Kirchhoff.Dynamics.MarkSampling
public import Kirchhoff.Cascade.CutDecay

@[expose] public section

/-!
# Transferring a matched orbit to the two end marks

A fixed model of coordinates suffices across a flight with different
omitted labels. On the right we apply the target frame *after* the
phase change. The inverse is transferred along the same orbit.
-/

noncomputable section

open Set Filter BoundedContinuousFunction
open scoped Topology ContDiff

namespace Kirchhoff.Cascade.Cut

open Modal Modal.Mark Bilateral

variable {ι E : Type} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {r k : ι} {b : Cut r k} {p : Base ι} {F : ℤ → E → E} {y : ℤ → E} {K : ℝ}
    {zL zR : E} {φ : E → Coords r} {ψ : E → Coords k}

/-- Re-express all right marks in the incoming model of coordinates. -/
def splice (frame : Coords k ≃L[ℝ] Coords r) (φ : E → Coords r) (ψ : E → Coords k)
    (n : ℤ) : E → Coords r := if n ≤ 0 then φ else frame ∘ ψ

omit [CompleteSpace E] in
private lemma right_invertible (frame : Coords k ≃L[ℝ] Coords r) {x : E}
    (h : DifferentiableAt ℝ ψ x) (hi : (fderiv ℝ ψ x).IsInvertible) :
    (fderiv ℝ (frame ∘ ψ) x).IsInvertible := by
  rw [fderiv_comp x frame.differentiableAt h, frame.hasFDerivAt.fderiv]
  exact ContinuousLinearMap.IsInvertible.comp ⟨frame,rfl⟩ hi

private theorem transfer (hy : ∀ n, y (n+1) = F n (y n))
    (hd : ∀ n, DifferentiableAt ℝ (F n) (y n))
    (hi : HasInverse (fun n => fderiv ℝ (F n) (y n)) (fun _ => 1) K)
    (χ : ℤ → E → Coords r) {l u : Coords r} {B D : E →L[ℝ] Coords r}
    (hl : Tendsto (fun n => χ n (y n)) atBot (𝓝 l))
    (hr : Tendsto (fun n => χ n (y n)) atTop (𝓝 u))
    (hB : Tendsto (fun n => fderiv ℝ (χ n) (y n)) atBot (𝓝 B))
    (hD : Tendsto (fun n => fderiv ℝ (χ n) (y n)) atTop (𝓝 D))
    (hBi : B.IsInvertible) (hDi : D.IsInvertible)
    (hχ : ∀ n, DifferentiableAt ℝ (χ n) (y n))
    (hiχ : ∀ n, (fderiv ℝ (χ n) (y n)).IsInvertible)
    (hm : ∀ n, (p,χ n (y n)) ∈ b.source (tag n))
    (he : ∀ n, (fun w => b.map (tag n) (p,w)) ∘ χ n =ᶠ[𝓝 (y n)] χ (n+1) ∘ F n)
    (hL : b.Fixed 0 p l) (hR : b.Fixed 2 p u) :
    ∃ x : ℤ →ᵇ Coords r, b.Nominal p x l u ∧ ∀ n, x n = χ n (y n) := by
  obtain ⟨M,hM⟩ := bound_two_limits hl hr
  let x := ofNormedAddCommGroupDiscrete (fun n => χ n (y n)) M hM
  obtain ⟨C,L,hC,hL'⟩ := frame_bound hB hD hBi hDi
  have hg (n : ℤ) : HasFDerivAt (fun w => b.map (tag n) (p,w))
      (b.matrix p x n) (χ n (y n)) :=
    ((b.smooth_map (hm n)).differentiableAt (by simp)).hasFDerivAt.comp _ (hasFDerivAt_prodMk_right p _)
  have hinv := inverse_of_germs (G := fun n w => b.map (tag n) (p,w))
    hy hd hi χ hχ hiχ hC hL' (fun n => (hg n).differentiableAt) he
  have hD' : (fun n => fderiv ℝ (fun w => b.map (tag n) (p,w)) (χ n (y n))) =
      b.matrix p x := funext fun n => (hg n).fderiv
  rw [hD'] at hinv
  refine ⟨x, ⟨⟨hm,?_⟩,hL,hR,hl,hr,⟨_,hinv⟩⟩,fun _ => rfl⟩
  intro n
  change χ (n+1) (y (n+1)) = _
  rw [hy]
  exact (he n).self_of_nhds.symm

/-- A local chart at each end is sufficient, even with different
omitted modes. Its inverse is estimated only after the end limits are fixed. -/
theorem nominal_of_germs (hy : ∀ n, y (n+1) = F n (y n))
    (hd : ∀ n, DifferentiableAt ℝ (F n) (y n))
    (hi : HasInverse (fun n => fderiv ℝ (F n) (y n)) (fun _ => 1) K)
    (hpast : Tendsto y atBot (𝓝 zL)) (hfuture : Tendsto y atTop (𝓝 zR))
    (hl : ContDiffAt ℝ 1 φ zL) (hr : ContDiffAt ℝ 1 ψ zR)
    (hil : (fderiv ℝ φ zL).IsInvertible) (hir : (fderiv ℝ ψ zR).IsInvertible)
    (hl' : ∀ n, n ≤ 0 → DifferentiableAt ℝ φ (y n) ∧ (fderiv ℝ φ (y n)).IsInvertible)
    (hr' : ∀ n, 0 < n → DifferentiableAt ℝ ψ (y n) ∧ (fderiv ℝ ψ (y n)).IsInvertible)
    (hm : ∀ n, (p,splice b.frame φ ψ n (y n)) ∈ b.source (tag n))
    (he : ∀ n, (fun w => b.map (tag n) (p,w)) ∘ splice b.frame φ ψ n =ᶠ[𝓝 (y n)]
      splice b.frame φ ψ (n+1) ∘ F n)
    (hL : b.Fixed 0 p (φ zL)) (hR : b.Fixed 2 p (b.frame (ψ zR))) :
    ∃ x : ℤ →ᵇ Coords r, b.Nominal p x (φ zL) (b.frame (ψ zR)) ∧
      ∀ n, x n = if n ≤ 0 then φ (y n) else b.frame (ψ (y n)) := by
  have hrf : ContDiffAt ℝ 1 (b.frame ∘ ψ) zR := b.frame.contDiff.contDiffAt.comp zR hr
  have hχl : ∀ᶠ n : ℤ in atBot, splice b.frame φ ψ n = φ :=
    (eventually_le_atBot (0:ℤ)).mono fun n hn => ite_eq_left hn
  have hχr : ∀ᶠ n : ℤ in atTop, splice b.frame φ ψ n = b.frame ∘ ψ :=
    (eventually_gt_atTop (0:ℤ)).mono fun n hn => ite_eq_right hn.not_ge
  have hc (n : ℤ) : DifferentiableAt ℝ (splice b.frame φ ψ n) (y n) ∧
      (fderiv ℝ (splice b.frame φ ψ n) (y n)).IsInvertible := by
    rw [splice]
    split
    · exact hl' n ‹_›
    · obtain ⟨ha,hb⟩ := hr' n (lt_of_not_ge ‹_›)
      exact ⟨b.frame.differentiableAt.comp _ ha,right_invertible _ ha hb⟩
  have h₁ : Tendsto (fun n => splice b.frame φ ψ n (y n)) atBot (𝓝 (φ zL)) := by
    refine (hl.continuousAt.tendsto.comp hpast).congr' ?_
    filter_upwards [hχl] with n hn
    rw [hn]
    rfl
  have h₂ : Tendsto (fun n => splice b.frame φ ψ n (y n)) atTop (𝓝 (b.frame (ψ zR))) := by
    refine (hrf.continuousAt.tendsto.comp hfuture).congr' ?_
    filter_upwards [hχr] with n hn
    rw [hn]
    rfl
  have h₃ : Tendsto (fun n => fderiv ℝ (splice b.frame φ ψ n) (y n)) atBot
      (𝓝 (fderiv ℝ φ zL)) := by
    refine ((hl.continuousAt_fderiv (by simp)).tendsto.comp hpast).congr' ?_
    filter_upwards [hχl] with n hn
    rw [hn]
    rfl
  have h₄ : Tendsto (fun n => fderiv ℝ (splice b.frame φ ψ n) (y n)) atTop
      (𝓝 (fderiv ℝ (b.frame ∘ ψ) zR)) := by
    refine ((hrf.continuousAt_fderiv (by simp)).tendsto.comp hfuture).congr' ?_
    filter_upwards [hχr] with n hn
    rw [hn]
    rfl
  obtain ⟨x,hx,he'⟩ := transfer hy hd hi (splice b.frame φ ψ) h₁ h₂ h₃ h₄ hil
    (right_invertible _ (hr.differentiableAt (by simp)) hir)
    (fun n => (hc n).1) (fun n => (hc n).2) hm he hL hR
  refine ⟨x,hx,fun n => ?_⟩
  rw [he',splice]
  split <;> rfl

variable {X Y : E → State ι} {τ σ : E → ℝ} {T : ℤ → E → ℝ}
    {bL : Branch r r} {bR : Branch k k}

/-- Select the physical central flight from its actual corrected duration.
The two outer branches and their full periods are kept fixed. -/
theorem nominal_of_landings (frame : Coords k ≃L[ℝ] Coords r)
    (hy : ∀ n, y (n+1) = F n (y n))
    (hd : ∀ n, DifferentiableAt ℝ (F n) (y n))
    (hi : HasInverse (fun n => fderiv ℝ (F n) (y n)) (fun _ => 1) K)
    (hpast : Tendsto y atBot (𝓝 zL)) (hfuture : Tendsto y atTop (𝓝 zR))
    (hl : Landing p X τ r zL) (hr : Landing p Y σ k zR)
    (hl' : ∀ n, n ≤ 0 → Landing p X τ r (y n))
    (hr' : ∀ n, 0 < n → Landing p Y σ k (y n))
    (hil : (fderiv ℝ (land p X τ r) zL).IsInvertible)
    (hir : (fderiv ℝ (land p Y σ k) zR).IsInvertible)
    (hil' : ∀ n, n ≤ 0 → (fderiv ℝ (land p X τ r) (y n)).IsInvertible)
    (hir' : ∀ n, 0 < n → (fderiv ℝ (land p Y σ k) (y n)).IsInvertible)
    (ht : ∀ n, ContinuousAt (T n) (y n))
    (hll : ∀ n, n < 0 → ∀ᶠ w in 𝓝 (y n), flow p.1.1 p.2 (X w) (T n w) = X (F n w))
    (hlr : ∀ᶠ w in 𝓝 (y 0), flow p.1.1 p.2 (X w) (T 0 w) = Y (F 0 w))
    (hrr : ∀ n, 0 < n → ∀ᶠ w in 𝓝 (y n), flow p.1.1 p.2 (Y w) (T n w) = Y (F n w))
    (left : ∀ n, n < 0 → (p,land p X τ r (y n)) ∈ bL.source ∧
      0 < T n (y n) + τ (y (n+1)) - τ (y n) ∧
      T n (y n) + τ (y (n+1)) - τ (y n) ∈ bL.window)
    (right : ∀ n, 0 < n → (p,land p Y σ k (y n)) ∈ bR.source ∧
      0 < T n (y n) + σ (y (n+1)) - σ (y n) ∧
      T n (y n) + σ (y (n+1)) - σ (y n) ∈ bR.window)
    (middle : 0 < T 0 (y 0) + σ (y 1) - τ (y 0))
    (hk : 0 < p.2 k)
    (first : (p,land p X τ r zL) ∈ bL.source ∧ 0 < bL.time (p,land p X τ r zL) ∧
      bL.flight p (land p X τ r zL) = land p X τ r zL)
    (last : (p,land p Y σ k zR) ∈ bR.source ∧ 0 < bR.time (p,land p Y σ k zR) ∧
      bR.flight p (land p Y σ k zR) = land p Y σ k zR) :
    ∃ fly : Branch r k, ∃ x : ℤ →ᵇ Coords r,
      (Cut.mk bL fly bR frame).Nominal p x (land p X τ r zL) (frame (land p Y σ k zR)) ∧
      ∀ n, x n = if n ≤ 0 then land p X τ r (y n) else frame (land p Y σ k (y n)) := by
  let φ := land p X τ r
  let ψ := land p Y σ k
  have hlr' : Landing p Y σ k (F 0 (y 0)) := by rw [← hy]; exact hr' _ (by decide)
  obtain ⟨fly,hfly,htime,_,hcenter⟩ := (hl' 0 le_rfl).exists_fly hlr'
    (hd 0).continuousAt (ht 0) hlr hk (by rw [← hy]; exact middle)
  let B := Cut.mk bL fly bR frame
  have fixedL : B.Fixed 0 p (φ zL) :=
    ⟨⟨first.1,first.2.1⟩,first.2.2.symm⟩
  have fixedR : B.Fixed 2 p (frame (ψ zR)) := by
    have hg : B.target (p,frame (ψ zR)) = (p,ψ zR) := by
      simp [target,B]
    constructor
    · change B.target (p,frame (ψ zR)) ∈ bR.source ∧ 0 < bR.time (B.target (p,frame (ψ zR)))
      rw [hg]
      exact ⟨last.1,last.2.1⟩
    · change frame (ψ zR) = frame (bR.map (B.target (p,frame (ψ zR))))
      rw [hg]
      exact congrArg frame last.2.2.symm
  have good (n : ℤ) : (p,splice B.frame φ ψ n (y n)) ∈ B.source (tag n) ∧
      (fun w => B.map (tag n) (p,w)) ∘ splice B.frame φ ψ n =ᶠ[𝓝 (y n)]
        splice B.frame φ ψ (n+1) ∘ F n := by
    rcases lt_trichotomy n 0 with hn | rfl | hn
    · obtain ⟨hm,hpos,hw⟩ := left n hn
      have ha : Landing p X τ r (F n (y n)) := by
        rw [← hy]
        exact hl' _ (by omega)
      rw [hy] at hw hpos
      have hg := (hl' n hn.le).germ ha (hd n).continuousAt (ht n) (hll n hn) hm hw
      rw [tag_left hn]
      simp only [splice,ite_eq_left hn.le,ite_eq_left (show n+1 ≤ 0 by omega)]
      exact ⟨⟨hm,lt_of_lt_of_eq hpos hg.1.symm⟩,hg.2⟩
    · rw [tag_zero]
      have hm : 0 < fly.time (p,φ (y 0)) := by
        dsimp [φ]
        rw [htime,← hy]
        exact middle
      refine ⟨⟨hfly,hm⟩,?_⟩
      filter_upwards [hcenter] with w hw
      exact congrArg frame hw
    · obtain ⟨hm,hpos,hw⟩ := right n hn
      have ha : Landing p Y σ k (F n (y n)) := by
        rw [← hy]
        exact hr' _ (by omega)
      rw [hy] at hw hpos
      have hg := (hr' n hn).germ ha (hd n).continuousAt (ht n) (hrr n hn) hm hw
      rw [tag_right hn]
      simp only [splice,ite_eq_right hn.not_ge,ite_eq_right (show ¬n+1 ≤ 0 by omega)]
      have he (w : E) : B.target (p,frame (ψ w)) = (p,ψ w) := by simp [target,B]
      constructor
      · change B.target (p,frame (ψ (y n))) ∈ bR.source ∧ 0 < bR.time (B.target (p,frame (ψ (y n))))
        rw [he]
        exact ⟨hm,lt_of_lt_of_eq hpos hg.1.symm⟩
      · filter_upwards [hg.2] with w hw
        change frame (bR.map (B.target (p,frame (ψ w)))) = frame (ψ (F n w))
        rw [he]
        exact congrArg frame hw
  exact ⟨fly, nominal_of_germs hy hd hi hpast hfuture hl.contDiff hr.contDiff hil hir
    (fun n hn => ⟨(hl' n hn).contDiff.differentiableAt (by simp),hil' n hn⟩)
    (fun n hn => ⟨(hr' n hn).contDiff.differentiableAt (by simp),hir' n hn⟩)
    (fun n => (good n).1) (fun n => (good n).2) fixedL fixedR⟩

end Kirchhoff.Cascade.Cut
