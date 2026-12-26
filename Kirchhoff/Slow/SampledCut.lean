module

public import Kirchhoff.Slow.TailCuts
public import Kirchhoff.Dynamics.CutSampling

@[expose] public section

/-!
# From elementary signed hits to marked connections

Use a common positive crossing on each shared support. A change of
phase modifies each flight duration by the difference of the two
endpoint shifts. The limiting periods are unchanged.
-/

noncomputable section

open Filter Topology BoundedContinuousFunction

namespace Kirchhoff.Slow.TailCuts

open Cascade Modal Modal.Mark Matching

variable {ι E : Type} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {r k : ι} {p : Cut.Base ι} {F : ℤ → E → E} {y : ℤ → E}
    {X : ℤ → E → State ι} {τ : ℤ → E → ℝ}
    {XL XR : E → State ι} {u v : E} {φ ψ : E → ℝ}
    {bL : Branch r r} {bR : Branch k k} {K R : ℝ}

/-- The specified branch and the chosen shifted crossing use precisely
the same marked point. -/
structure Endpoint (p : Cut.Base ι) (X : E → State ι) (φ : E → ℝ) (u : E)
    (b : Branch r r) : Prop where
  landing : Landing p X φ r u
  rank : (fderiv ℝ (land p X φ r) u).IsInvertible
  source : (p,land p X φ r u) ∈ b.source
  positive : 0 < b.time (p,land p X φ r u)
  fixed : b.flight p (land p X φ r u) = land p X φ r u

def Near (p : Cut.Base ι) (X : ℤ → E → State ι) (y : ℤ → E)
    (U : E → State ι) (φ : E → ℝ) (b : Branch r r) (i : ℤ) : Prop :=
  X i = U ∧ Landing p U φ r (y i) ∧ (fderiv ℝ (land p U φ r) (y i)).IsInvertible ∧
    (p, land p U φ r (y i)) ∈ b.source


theorem Endpoint.near (hl : Endpoint p XL φ u bL) {d : ℤ → ℤ} {l : Filter ℤ}
    (hy : Tendsto (fun i => y (d i)) l (𝓝 u)) (hX : ∀ᶠ i in l, X (d i) = XL) :
    ∀ᶠ i in l, Near p X y XL φ bL (d i) := by
  have hg : Tendsto (fun w => (p, land p XL φ r w)) (𝓝 u) (𝓝 (p, land p XL φ r u)) :=
    tendsto_const_nhds.prodMk_nhds hl.landing.contDiff.continuousAt
  filter_upwards [hX, hy.eventually (hl.landing.near hl.rank),
    (hg.comp hy).eventually (bL.isOpen_source.eventually_mem hl.source)] with i hi ha hb
  exact ⟨hi,ha.1,ha.2,hb⟩

def durations (τ : ℤ → E → ℝ) (y : ℤ → E) (i : ℤ) : ℝ := τ i (y i)


theorem Grid.choose (g : Grid)
    (hp : Tendsto (fun i => y (g.left i)) atBot (𝓝 u))
    (hq : Tendsto (fun i => y (g.right i)) atTop (𝓝 v))
    (hX : ∀ᶠ i in atBot, X (g.left i) = XL)
    (hY : ∀ᶠ i in atTop, X (g.right i) = XR)
    (hl : Endpoint p XL φ u bL) (hr : Endpoint p XR ψ v bR)
    (hτ : ∀ i, 0 < τ i (y i))
    (hL : Tendsto (fun j => elapsed (durations τ y) (g.left j) g.l)
      atBot (𝓝 (bL.time (p,land p XL φ r u))))
    (hR : Tendsto (fun j => elapsed (durations τ y) (g.right j) g.r)
      atTop (𝓝 (bR.time (p,land p XR ψ k v)))) :
    ∃ s, Prepared g y (durations τ y) u v (Near p X y XL φ bL) (Near p X y XR ψ bR)
      φ ψ bL.window bR.window s :=
  g.prepare hp hq (hl.near hp hX) (hr.near hq hY) hτ hl.positive hr.positive
    hL hR hl.landing.shift.continuousAt hr.landing.shift.continuousAt
    (bL.isOpen_window.mem_nhds (bL.time_mem _ hl.source))
    (bR.isOpen_window.mem_nhds (bR.time_mem _ hr.source))


variable {g : Grid} {s : Partition}

omit [CompleteSpace E] [NormedSpace ℝ E] [DecidableEq ι] in
theorem adjusted_time (ha : HitGerms p.1.1 p.2 F y X τ)
    (s : Partition) (φ ψ : E → ℝ) (j : ℤ) :
    adjusted (durations τ y) y φ ψ (s.start j) (s.length j) =
    HitGerms.time s F τ j (y (s.start j)) + ψ (y (s.start (j+1))) - φ (y (s.start j)) := by
  rw [adjusted, s.at_end, ha.time_eq]
  rfl

variable (hs : Prepared g y (durations τ y) u v (Near p X y XL φ bL)
  (Near p X y XR ψ bR) φ ψ bL.window bR.window s)
  (ha : HitGerms p.1.1 p.2 F y X τ)

include hs ha

omit [CompleteSpace E] in
theorem Prepared.left_times (i : ℤ) (hi : i < 0) :
    (p,land p XL φ r (y (s.start i))) ∈ bL.source ∧
      0 < HitGerms.time s F τ i (y (s.start i)) + φ (y (s.start (i+1))) - φ (y (s.start i)) ∧
      HitGerms.time s F τ i (y (s.start i)) + φ (y (s.start (i+1))) - φ (y (s.start i)) ∈
        bL.window := by
  rw [← adjusted_time ha]
  exact ⟨(hs.left i hi.le).2.2.2, hs.past_time i hi⟩


omit [CompleteSpace E] in
theorem Prepared.right_times (i : ℤ) (hi : 0 < i) :
    (p,land p XR ψ k (y (s.start i))) ∈ bR.source ∧
      0 < HitGerms.time s F τ i (y (s.start i)) + ψ (y (s.start (i+1))) - ψ (y (s.start i)) ∧
      HitGerms.time s F τ i (y (s.start i)) + ψ (y (s.start (i+1))) - ψ (y (s.start i)) ∈
        bR.window := by
  rw [← adjusted_time ha]
  exact ⟨(hs.right i hi).2.2.2, hs.future_time i hi⟩

omit [CompleteSpace E] in
theorem Prepared.middle_time :
    0 < HitGerms.time s F τ 0 (y (s.start 0)) + ψ (y (s.start 1)) - φ (y (s.start 0)) := by
  rw [← zero_add (1:ℤ), ← adjusted_time ha]
  exact hs.middle

omit [CompleteSpace E] in
theorem Prepared.left_germ (i : ℤ) (hi : i < 0) :
    ∀ᶠ w in 𝓝 (y (s.start i)), flow p.1.1 p.2 (XL w) (HitGerms.time s F τ i w) =
      XL (s.flights F i w) := by
  have he := (ha.grouped s).germ i
  simpa only [Function.comp_apply, (hs.left i hi.le).1, (hs.left (i+1) (by omega)).1] using he

omit [CompleteSpace E] in
theorem Prepared.right_germ (i : ℤ) (hi : 0 < i) :
    ∀ᶠ w in 𝓝 (y (s.start i)), flow p.1.1 p.2 (XR w) (HitGerms.time s F τ i w) =
      XR (s.flights F i w) := by
  have he := (ha.grouped s).germ i
  simpa only [Function.comp_apply, (hs.right i hi).1, (hs.right (i+1) (by omega)).1] using he

omit [CompleteSpace E] in
theorem Prepared.middle_germ :
    ∀ᶠ w in 𝓝 (y (s.start 0)), flow p.1.1 p.2 (XL w) (HitGerms.time s F τ 0 w) =
      XR (s.flights F 0 w) := by
  have he := (ha.grouped s).germ 0
  simpa only [Function.comp_apply, (hs.left 0 le_rfl).1, zero_add,
    (hs.right 1 zero_lt_one).1] using he

omit hs ha


/-- All three physical branches are sampled from the same elementary
orbit. This includes the two points on either side of the middle flight. -/
theorem Grid.nominal_at (g : Grid)
    (hp : Tendsto (fun i => y (g.left i)) atBot (𝓝 u))
    (hq : Tendsto (fun i => y (g.right i)) atTop (𝓝 v))
    (hX : ∀ᶠ i in atBot, X (g.left i) = XL)
    (hY : ∀ᶠ i in atTop, X (g.right i) = XR)
    (hl : Endpoint p XL φ u bL) (hr : Endpoint p XR ψ v bR)
    (hτ : ∀ i, 0 < τ i (y i))
    (hL : Tendsto (fun j => elapsed (durations τ y) (g.left j) g.l)
      atBot (𝓝 (bL.time (p,land p XL φ r u))))
    (hR : Tendsto (fun j => elapsed (durations τ y) (g.right j) g.r)
      atTop (𝓝 (bR.time (p,land p XR ψ k v))))
    (ha : HitGerms p.1.1 p.2 F y X τ)
    (hd : ∀ i, DifferentiableAt ℝ (F i) (y i))
    (hi : Bilateral.HasInverse (fun i => fderiv ℝ (F i) (y i)) (fun _ => 1) K)
    (hb : ∀ i, ‖fderiv ℝ (F i) (y i)‖ ≤ R)
    (hk : 0 < p.2 k) (frame : Coords k ≃L[ℝ] Coords r) :
    ∃ s : Partition, ∃ fly : Branch r k, ∃ x : ℤ →ᵇ Coords r,
      (Cut.mk bL fly bR frame).Nominal p x (land p XL φ r u) (frame (land p XR ψ k v)) ∧
      ∀ i, x i = if i ≤ 0 then land p XL φ r (y (s.start i))
        else frame (land p XR ψ k (y (s.start i))) := by
  obtain ⟨s, hs⟩ := g.choose hp hq hX hY hl hr hτ hL hR
  obtain ⟨N,hN⟩ := hs.bound
  refine ⟨s, ?_⟩
  exact Cut.nominal_of_landings (p := p) (bL := bL) (bR := bR)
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


/-- A single marked connection having precisely the prescribed endpoint
branches, positive flight times and the bounded inverse on the full line. -/
theorem Grid.nominal (g : Grid)
    (hp : Tendsto (fun i => y (g.left i)) atBot (𝓝 u))
    (hq : Tendsto (fun i => y (g.right i)) atTop (𝓝 v))
    (hX : ∀ᶠ i in atBot, X (g.left i) = XL)
    (hY : ∀ᶠ i in atTop, X (g.right i) = XR)
    (hl : Endpoint p XL φ u bL) (hr : Endpoint p XR ψ v bR)
    (hτ : ∀ i, 0 < τ i (y i))
    (hL : Tendsto (fun j => elapsed (durations τ y) (g.left j) g.l)
      atBot (𝓝 (bL.time (p,land p XL φ r u))))
    (hR : Tendsto (fun j => elapsed (durations τ y) (g.right j) g.r)
      atTop (𝓝 (bR.time (p,land p XR ψ k v))))
    (ha : HitGerms p.1.1 p.2 F y X τ)
    (hd : ∀ i, DifferentiableAt ℝ (F i) (y i))
    (hi : Bilateral.HasInverse (fun i => fderiv ℝ (F i) (y i)) (fun _ => 1) K)
    (hb : ∀ i, ‖fderiv ℝ (F i) (y i)‖ ≤ R)
    (hk : 0 < p.2 k) (frame : Coords k ≃L[ℝ] Coords r) :
    ∃ fly : Branch r k, ∃ x : ℤ →ᵇ Coords r,
      (Cut.mk bL fly bR frame).Nominal p x (land p XL φ r u) (frame (land p XR ψ k v)) := by
  obtain ⟨_, fly, x, hx, _⟩ := g.nominal_at hp hq hX hY hl hr hτ hL hR ha hd hi hb hk frame
  exact ⟨fly, x, hx⟩

end Kirchhoff.Slow.TailCuts
