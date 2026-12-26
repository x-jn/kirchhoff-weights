module

public import Kirchhoff.Slow.EndpointSplit
public import Kirchhoff.Slow.TripleStep
public import Kirchhoff.Cascade.MarkedDiagonal

@[expose] public section

/-!
# The actual passive period at a three-mode endpoint

The third oscillator is absent at the reference motion. Its variation
on each elementary signed hit is the passive transfer with the same
sign as the phase pair. The product over a doubled period therefore
equals the physical passive period transfer. This identifies the
strict trace test at any chosen phase of the marked orbit.
-/

noncomputable section

open Set Filter Function
open scoped ContDiff Topology

namespace Kirchhoff.Modal

open Hyperbolic Cascade

variable {ι : Type*} [Fintype ι] {β : ℝ} {h : ι → ℝ} {z : State ι} {ρ T : ℝ}

/-- Changing the marked phase conjugates the period transfer by the
passive map between the two phases. -/
theorem passiveTransfer_period_conjugate (hp : flow β h z T = z) (ρ t : ℝ) (v : Plane) :
    passiveTransfer β h (flow β h z t) ρ T (passiveTransfer β h z ρ t v) =
      passiveTransfer β h z ρ t (passiveTransfer β h z ρ T v) := by
  rw [← ContinuousLinearMap.comp_apply, ← passiveTransfer_add, add_comm,
    passiveTransfer_add, hp]
  rfl

theorem passiveTransfer_saddle_phase (hp : flow β h z T = z)
    (hs : Saddle (passiveTransfer β h z ρ T)) (t : ℝ) :
    Saddle (passiveTransfer β h (flow β h z t) ρ T) := by
  obtain ⟨s,u,a,b,hw,hp',ha,hb,es,eu⟩ := hs
  refine ⟨passiveTransfer β h z ρ t s,passiveTransfer β h z ρ t u,a,b,
    (passiveTransfer_area _ _ _ _ _ s u).trans hw, hp', ha, hb, ?_, ?_⟩
  · rw [passiveTransfer_period_conjugate hp, es, map_smul]
  · rw [passiveTransfer_period_conjugate hp, eu, map_smul]

theorem passiveTransfer_hyperbolic_trace (hT : 0 ≤ T)
    (hs : Saddle (passiveTransfer β h z ρ T)) :
    2 < |Hill.trace (Hill.profile β h z) T ρ| := by
  rw [← passiveTransfer_trace _ _ _ _ hT]
  exact (passiveTransfer_area _ _ _ _ _).trace_of_saddle hs

/-- A saddle on an extended state gives the strict Hill inequality on the
original state, including arbitrary changes of phase and sign. -/
theorem passiveTransfer_trace_marked {κ : Type*} [Fintype κ] {H : κ → ℝ}
    (j : ι ↪ κ) (hh : ∀ i, H (j i) = h i)
    {Z : State κ} (hZ : Z = liftState j z) (hT : 0 ≤ T)
    (hp : flow β H Z T = Z) (hs : Saddle (passiveTransfer β H Z ρ T))
    {e : ι → ℝ} (he : ∀ i, e i ^ 2 = 1) (t : ℝ) :
    2 < |Hill.trace (Hill.profile β h (reflectPairs e (flow β h z t))) T ρ| := by
  apply passiveTransfer_hyperbolic_trace hT
  rw [passiveTransfer_reflect he]
  have hm := passiveTransfer_saddle_phase hp hs t
  rw [hZ, flow_lift j hh, passiveTransfer_lift j hh] at hm
  exact hm

end Kirchhoff.Modal

namespace Kirchhoff.Slow

open Modal Hyperbolic
open PhysicalLift (Order signs order axis)
open Section (Side)

namespace TripleFlight

variable {σ : Order} {s : Side} {l : ℤ → Itinerary.Node} {β : ℝ} {h : Fin 3 → ℝ}
  {x : ℤ → PhysicalLift.Triple} {τ : ℤ → ℝ} {A : ℤ → Plane → Plane}

/-- The passive product through any number of signed hits. The sign
records exactly the orientations omitted from the physical solution. -/
theorem Signed.passive_advance (hs : Signed σ s l β h x τ)
    (hA : ∀ k v, A k v = signs σ s (l k) 2 •
      passiveTransfer β h (x k) (h 2) (τ k) v) (n : ℕ) (v : Plane) :
    advance A n v = orientation σ s l n 2 •
      passiveTransfer β h (x 0) (h 2) (clock τ n) v := by
  induction n with
  | zero => simp [advance]
  | succ n ih =>
    rw [advance, Function.comp_apply, hA, ih, Nat.cast_succ, orientation_succ,
      Pi.mul_apply, clock_succ, passiveTransfer_add, ContinuousLinearMap.comp_apply,
      hs.lift_hit, passiveTransfer_reflect (orientation_sq _ _ _ _), map_smul,
      smul_smul, mul_comm]

/-- After two copies, every component of the omitted sign squares to one. -/
theorem Signed.passive_square (hs : Signed σ s l β h x τ)
    (hA : ∀ k v, A k v = signs σ s (l k) 2 •
      passiveTransfer β h (x k) (h 2) (τ k) v) {n : ℕ} (hx : x n = x 0) :
    ⇑(passiveTransfer β h (x 0) (h 2) (2 * clock τ n)) = (advance A n)^[2] := by
  funext v
  change passiveTransfer β h (x 0) (h 2) (2 * clock τ n) v =
    advance A n (advance A n v)
  rw [two_mul, passiveTransfer_add, hs.lift_hit, hx,
    passiveTransfer_reflect (orientation_sq _ _ _ _), ContinuousLinearMap.comp_apply,
    hs.passive_advance hA, hs.passive_advance hA, map_smul, smul_smul, ← sq,
    orientation_sq, one_smul]

theorem Signed.passive_saddle (hs : Signed σ s l β h x τ)
    (hA : ∀ k v, A k v = signs σ s (l k) 2 •
      passiveTransfer β h (x k) (h 2) (τ k) v)
    (ha : ∀ k, Area (A k)) {n : ℕ} (hx : x n = x 0)
    (hB : Saddle (advance A n)) :
    Saddle (passiveTransfer β h (x 0) (h 2) (2 * clock τ n)) := by
  rw [hs.passive_square hA hx]
  exact hB.iterate (area_advance ha n) (by decide)

end TripleFlight

namespace Endpoint

private theorem signed_component (β : ℝ) (h e : Frequencies) (χ : Phase → Triple)
    (τ : Phase → ℝ) (x : Phase) :
    (read (hit β h e χ τ x)).2 =
      e 2 • passiveTransfer β h (χ x) (h 2) (τ x) (read (χ x)).2 := by
  change _ = e 2 • passiveTransfer β h (χ x) (h 2) (τ x) ((χ x).1 2, (χ x).2 2)
  rw [passiveTransfer_flow]
  rfl

private theorem transfer_diff {ι : Type*} [Fintype ι] {β : ℝ} {h : ι → ℝ}
    {χ : Phase → State ι} {τ : Phase → ℝ} {x : Phase}
    (hχ : DifferentiableAt ℝ χ x) (hτ : DifferentiableAt ℝ τ x) (ρ : ℝ) :
    DifferentiableAt ℝ (fun y => passiveTransfer β h (χ y) ρ (τ y)) x := by
  let g := fun y => ((((β,h),χ y),ρ),τ y)
  have hg : DifferentiableAt ℝ g x :=
    (((differentiableAt_const _).prodMk hχ).prodMk (differentiableAt_const _)).prodMk hτ
  have hcomp := ((contDiff_passiveTransfer_joint (ι := ι)).differentiable (by simp)
    (g x)).comp x (f := g) hg
  exact hcomp

/-- A missing oscillator enters the endpoint homogeneously in its
own input. The derivative of the varying transfer, including all
clock corrections, is multiplied by that zero input. -/
theorem rebase_absent {β : ℝ} {χ ψ : Phase → Triple} {x : Phase} {p : Plane}
    {h e : Frequencies} {τ : Phase → ℝ} {F : Phase → Phase}
    {J K : Phase ≃L[ℝ] Phase}
    (hχ : DifferentiableAt ℝ χ x) (hτ : DifferentiableAt ℝ τ x)
    (hr : (read ∘ χ) x = (p,0)) (hJ : HasFDerivAt (read ∘ χ) J.toContinuousLinearMap x)
    (hK : HasFDerivAt (read ∘ ψ) K.toContinuousLinearMap (F x))
    (hF : DifferentiableAt ℝ F x) (ha : hit β h e χ τ =ᶠ[𝓝 x] (ψ ∘ F)) (v : Plane) :
    absent (rebase J K (fderiv ℝ F x)) v =
      e 2 • passiveTransfer β h (χ x) (h 2) (τ x) v := by
  let T := fun y => passiveTransfer β h (χ y) (h 2) (τ y)
  have ht : DifferentiableAt ℝ T x := transfer_diff (β := β) (h := h) hχ hτ (h 2)
  have he : (fun y => ((read ∘ ψ) (F y)).2) =ᶠ[𝓝 x]
      e 2 • (fun y => T y ((read ∘ χ) y).2) := by
    filter_upwards [ha] with y hy
    change (read ((ψ ∘ F) y)).2 = _
    rw [← hy]
    exact signed_component β h e χ τ y
  have ha₁ := (hK.comp x hF.hasFDerivAt).snd
  have ha₂ := ((ht.hasFDerivAt.clm_apply hJ.snd).const_smul (e 2)).congr_of_eventuallyEq he
  have hu := DFunLike.congr_fun (ha₁.unique ha₂) (J.symm (0,v))
  change (K (fderiv ℝ F x (J.symm (0,v)))).2 =
    e 2 • (T x (J (J.symm (0,v))).2 +
      fderiv ℝ T x (J.symm (0,v)) ((read ∘ χ) x).2) at hu
  rw [J.apply_symm_apply, hr, map_zero, add_zero] at hu
  exact hu

open TripleFlight (freq times clock initial)
variable {s : Side} {right : Bool} {δ ε : ℝ} {z : Phase}

/-- On the distinguished coordinate plane the absent component of the
rebased hit is the signed passive map. -/
theorem landing_absent {i : Itinerary.Node} {J K : Phase ≃L[ℝ] Phase}
    (hl : ∀ᶠ u in 𝓝 z, Flight.Landing s δ i (ε,u))
    (ha : z.2 = axis right)
    (hJ : HasFDerivAt (read ∘ natural s right ε) J.toContinuousLinearMap z)
    (hK : HasFDerivAt (read ∘ natural s right ε) K.toContinuousLinearMap (nextPoint s δ ε i z))
    (hd : DifferentiableAt ℝ (nextPoint s δ ε i) z) (v : Plane) :
    let h := freq (order s right) s δ ε
    absent (rebase J K (fderiv ℝ (nextPoint s δ ε i) z)) v =
      signs (order s right) s i 2 • passiveTransfer Flight.β h
        (natural s right ε z) (h 2) (Flight.duration s δ (ε,z)) v := by
  have h := hl.self_of_nhds
  have ht : DifferentiableAt ℝ (fun u => Flight.duration s δ (ε,u)) z :=
    (h.timeSmooth.differentiableAt (by simp)).comp z
      ((differentiableAt_const ε).prodMk differentiableAt_id)
  refine rebase_absent ((natural_smooth right h.valid).differentiableAt (by decide)) ht
    (natural_read s ε ha) hJ hK hd ?_ v
  filter_upwards [hl] with u hu
  exact (hu.physical (order s right)).symm

/-- The absence of bounded homogeneous variations for the elementary
recurrence makes the true off-support period a saddle. This argument
uses both the physical placement of the free coordinates and the full
sequence of reset signs. -/
theorem signed_passive_period {c : ℤ → Itinerary.Node} {x : ℤ → Phase}
    (hδ : 0 ≤ δ) (hε : ε ≠ 0) {N : ℕ} (hN : 0 < N)
    (hp : Periodic c (N:ℤ)) (hx : Periodic x (N:ℤ))
    (ha : ∀ i, (x i).2 = axis right)
    (hl : ∀ i, ∀ᶠ u in 𝓝 (x i), Flight.Landing s δ (c i) (ε,u))
    (hr : ∀ i, x (i+1) = nextPoint s δ ε (c i) (x i))
    (hd : ∀ i, DifferentiableAt ℝ (nextPoint s δ ε (c i)) (x i))
    (hk : NoKernel (fun i => fderiv ℝ (nextPoint s δ ε (c i)) (x i))) :
    let h := freq (order s right) s δ ε
    let T := 2 * clock (times s δ ε x) N
    Saddle (passiveTransfer Flight.β h (natural s right ε (x 0)) (h 2) T) := by
  have hv (i : ℤ) : Section.Valid s Flight.β Flight.level (ε,x i) :=
    (hl i).self_of_nhds.valid
  choose J hJ using fun i => natural_coordinate hε (ha i) (hv i)
  have hper : Periodic J (N:ℤ) := by
    intro i
    have h₁ := hJ (i+N)
    rw [hx] at h₁
    exact ContinuousLinearEquiv.ext <| funext fun v => DFunLike.congr_fun (h₁.unique (hJ i)) v
  let A : ℤ → Matrix₄ := fun i => fderiv ℝ (nextPoint s δ ε (c i)) (x i)
  let B := fun i : ℤ => rebase (J i) (J (i+1)) (A i)
  have hB (i : ℤ) : Blocks (B i) := by
    have h₂ := ha (i+1)
    have h₃ := hv (i+1)
    have h₄ := hJ (i+1)
    rw [hr] at h₂ h₃ h₄
    exact landing_blocks hδ (hl i) (ha i) h₂ h₃ (hJ i) h₄ (hd i)
  have hpB : Periodic B (N:ℤ) := by
    intro i
    simp only [B,A, show i + (N:ℤ) + 1 = i + 1 + N by omega,hper i,hper (i+1),hp i,hx i]
  have hc (i : ℤ) (v : Phase) : B i (J i v) = J (i+1) (A i v) :=
    rebase_on _ _ _ _
  have hS := (period_saddles (hk.periodic_conjugate J hN hper hc) hB hN hpB).2
  have ho : TripleFlight.Orbit s δ ε c x := ⟨fun i => (hl i).self_of_nhds, hr⟩
  have h0 : (initial (order s right) s ε ∘ x) N = (initial (order s right) s ε ∘ x) 0 :=
    congrArg (initial (order s right) s ε) hx.eq
  refine (ho.signed (order s right)).passive_saddle ?_
    (fun i => (hB i).absent_area) h0 hS
  intro i v
  have hK := hJ (i+1)
  rw [hr] at hK
  exact landing_absent (hl i) (ha i) (hJ i) hK (hd i) v

end Endpoint

end Kirchhoff.Slow
