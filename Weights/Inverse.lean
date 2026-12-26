module

public import Weights.InverseSystem

@[expose] public section

/-!
# Localized linear inverse for the weight cascade

This proves the finite-dimensional inverse implication of Section 6.
The inputs are section derivatives with trivial bounded kernel and the
marked-return data. The conclusion is in physical coordinates, including
both copies of the internal value at each middle, arbitrary prescribed
jumps and both nonhomogeneous end forms. The theorem does not assume a
solution of the finite system.

The argument extends the layout and weighted-frame lemmas in
Kirchhoff.Cascade.UniformInverse, WeightedProfiles and PhysicalRows by
Jianuo Xu, from x-jn/kirchhoff-gevrey at
ce2beb3e420baa4b9fc26f1520cacfe27ef0c743.
-/

noncomputable section

namespace Kirchhoff.Weights.Inverse

open Cascade.UniformInverse Filter
open Cascade.Wiring (Frames block external finite_frame_bound)

universe v

variable {K : Type*} [Finite K] {S : K → Type*} [∀ k, Fintype (S k)]
    {G α μ : ℝ}

/-- Uniform existence, uniqueness, estimate and continuous dependence.
Use G = a exp α to allow the change of generation at an endpoint.
The function N may be any pointwise upper bound on the three data
norms, and need not itself be continuous. -/
theorem localized_linear_inverse
    (I : ∀ k, S k) (L R : Frames S) (A : ∀ k, ℤ → Operator (S k))
    (ha : 0 ≤ α) (hμ : α + α < μ) (hG : 1 ≤ G)
    (hk : ∀ k, TrivialKernel (A k))
    (hl : ∀ k, Profile.AtMark (A k) (block (L k)) atBot μ)
    (hr : ∀ k, Profile.AtMark (A k) (block (R k)) atTop μ) :
    ∃ κ : ℝ, 0 < κ ∧ ∃ n : ℕ, ∃ C : ℝ, 0 < C ∧
      ∀ (M : ℕ) (m : Layout K (Fin M)), m.Long n → SharedFrames m I L R →
      ∀ w, ItineraryWeight m w (Real.exp α) G →
      ∀ (W : Type v) [TopologicalSpace W] (p : W → Forms m S) (g : W → Fin M → Plane)
        (d : W → m.Ends S) (r : W → m.States S) (N : W → ℝ),
      Continuous p → Continuous g → Continuous d → Continuous r →
      (∀ t, LinesClose m L R (p t) κ) →
      (∀ t, 0 ≤ N t) → (∀ t, JumpBound m w (g t) (N t)) →
      (∀ t, EndBound m I α w (d t) (N t)) →
      (∀ t, StepBound m I α w (r t) (N t)) →
      ∃ u : W → m.States S, Continuous u ∧ ∀ t,
        Equations m I A (p t) (g t) (d t) (r t) (u t) ∧
        NodeBound m I α w (u t) (C * N t) ∧
        ∀ z, Equations m I A (p t) (g t) (d t) (r t) z → z = u t := by
  obtain ⟨H,hH,hL,hR⟩ := finite_frame_bound L R
  have hH₀ := zero_lt_one.trans_le hH
  have hG₀ := zero_lt_one.trans_le hG
  let κ := 1 / (2 * H)
  have hκ : 0 < κ := by unfold κ; positivity
  obtain ⟨n,C,hC,hs⟩ := matching ha ha hμ hG₀.le (external I) hk hl hr
  let D := rhsConstant H G α κ
  have hD : 0 < D := rhsConstant_pos H hG₀ α hκ
  refine ⟨κ,hκ,n,G * H * C * D,by positivity,?_⟩
  intro M m hm hshared w hw W _ p g d r N hp hg hd hrr hclose hN hgb hdb hrb
  have hgap (t : W) : ProjectionGap m L R (p t) κ :=
    (hclose t).gap hH₀ hL hR
  let b (t : W) := boundary m I (kept m w) (slopes m L R (p t))
  let y (t : W) := rhs m I L R α (kept m w) (p t) (g t) (d t) (r t)
  have hb (t : W) : ‖b t‖ ≤ G :=
    boundary_bound I hw hG ((hgap t).slopes_bound hκ)
  have hy (t : W) : ‖y t‖ ≤ D * N t :=
    rhs_bound ha hw hG hH₀.le hL hR (hgap t) hκ (hN t) (hgb t) (hdb t) (hrb t)
  have hbc : Continuous b :=
    (boundary_continuous m I (kept m w)).comp (slopes_continuous hp hκ hgap)
  have hyc : Continuous y := rhs_continuous I α hw.kept_pos hp hg hd hrr hκ hgap
  obtain ⟨x,hx,hsol⟩ := hs _ m hm (kept m w)
    (hw.admissible (Real.one_le_exp_iff.mpr ha)) W b y hb hbc hyc
  refine ⟨fun t => decode m I L R α (kept m w) (x t),
    (decode_continuous m I L R α (kept m w)).comp hx,?_⟩
  intro t
  have heq := system_iff hw.kept_pos hshared α (hgap t) hκ A (g t) (d t)
  obtain ⟨hsys,hxn,hunique⟩ := hsol t
  refine ⟨(heq _ _).mp hsys,?_,?_⟩
  · have hconst : G * H * ‖x t‖ ≤ G * H * C * D * N t := by
      have hx' := hxn.trans (mul_le_mul_of_nonneg_left (hy t) hC.le)
      exact (mul_le_mul_of_nonneg_left hx' (mul_nonneg hG₀.le hH₀.le)).trans_eq (by ring)
    intro e i j
    have hwidth : 0 < width m I α w e i.val j :=
      mul_pos (hw.pos e i.val i.property) (Profile.weight_pos _ _ _ _)
    exact (node_bound I α hw hG hH₀.le hL hR (x t) e i j).trans
      (mul_le_mul_of_nonneg_left hconst hwidth.le)
  · intro z hz
    let v := encode m I L R α (kept m w) z
    have hv : decode m I L R α (kept m w) v = z :=
      decode_encode m I L R α _ hw.kept_pos _
    have hzx : v = x t := hunique v ((heq _ _).mpr (hv.symm ▸ hz))
    exact hv.symm.trans (congrArg (decode m I L R α (kept m w)) hzx)

end Kirchhoff.Weights.Inverse
