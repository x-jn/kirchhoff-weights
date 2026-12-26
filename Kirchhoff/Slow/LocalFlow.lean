module

public import Kirchhoff.Slow.Arc
public import Kirchhoff.Slow.LocalExtension
public import Kirchhoff.Dynamics.SmoothFlow

@[expose] public section

/-!
# Smooth continuation of an elementary lifted flight

A compactly supported extension of the rotating field is used only to obtain
a complete smooth flow. A tube around the original flight stays in the open
set where the cutoff equals one. Varying the terminal time is allowed.

We separate the parameter multiplying the quadratic remainder from the
detuning. In the zero slice of this auxiliary parameter, the projection onto
the two fast pairs satisfies exactly the planar equation for every detuning.
Restricting to the parabola recovers the original lifted equation.
-/

noncomputable section

open Set Filter Real
open scoped ContDiff Topology

namespace Kirchhoff.Slow.LocalFlow

open Coordinates hiding sq
open Rotation

abbrev Params := Pair

def fast (z : State) : Point := (z.1.1, z.2)

/-- The physical choice of parameters is `(ε², ε)`. -/
def augmented (β h g δ : ℝ) (p : Params) (z : State) : State :=
  planar β h g z + p.2 • jet β h z + p.1 • remainder β h g δ p.2 z

def Trajectory (β h g δ : ℝ) (p : Params) (z : ℝ → State) (T : ℝ) : Prop :=
  ∀ t ∈ uIcc 0 T, (p.2, z t) ∈ valid ∧ HasDerivAt z (augmented β h g δ p (z t)) t

variable {β h g δ ε T : ℝ} {z z' : ℝ → State}

theorem augmented_eq (β h g δ ε : ℝ) (w : State) (hw : (ε, w) ∈ valid) :
    augmented β h g δ (ε ^ 2, ε) w = field β h g δ ε w :=
  (field_expand β h g δ ε w hw.1.ne' hw.2.ne').symm

theorem trajectory_iff :
    Trajectory β h g δ (ε ^ 2, ε) z T ↔ Arc.Solves β h g δ ε z T := by
  constructor
  · intro hz t ht
    exact ⟨(hz t ht).1, ((hz t ht).2).congr_deriv (augmented_eq _ _ _ _ _ _ (hz t ht).1)⟩
  · intro hz t ht
    exact ⟨(hz t ht).1, ((hz t ht).2).congr_deriv (augmented_eq _ _ _ _ _ _ (hz t ht).1).symm⟩

theorem augmented_smooth (β h g δ : ℝ) {w : Params × State} (hw : (w.1.2, w.2) ∈ valid) :
    ContDiffAt ℝ ∞ (Function.uncurry (augmented β h g δ)) w := by
  have hp : ContDiffAt ℝ ∞ (fun u : Params × State => planar β h g u.2) w :=
    smooth_planar contDiffAt_const contDiffAt_const contDiffAt_const contDiffAt_snd
  have hj : ContDiffAt ℝ ∞ (fun u : Params × State => jet β h u.2) w :=
    smooth_jet contDiffAt_const contDiffAt_const contDiffAt_snd hw.1.ne'
  have hr : ContDiffAt ℝ ∞ (fun u : Params × State => remainder β h g δ u.1.2 u.2) w :=
    smooth_remainder contDiffAt_const contDiffAt_const contDiffAt_const contDiffAt_const
      contDiffAt_fst.snd contDiffAt_snd hw.1.ne' hw.2.ne'
  exact (hp.add (contDiffAt_fst.snd.smul hj)).add (contDiffAt_fst.fst.smul hr)


/-- Fast equation on the auxiliary zero slice. -/
def fastField (β h g : ℝ) (w : Point) : Point :=
  (osc h (base β w.1 w.2) w.1, osc g (base β w.1 w.2) w.2)

theorem fast_smooth (β h g : ℝ) (n : WithTop ℕ∞) : ContDiff ℝ n (fastField β h g) := by
  unfold fastField osc base
  fun_prop

theorem fast_zero (β h g δ ε : ℝ) (w : State) :
    fast (augmented β h g δ (0, ε) w) = fastField β h g (fast w) := by
  simp [fast, augmented, planar, jet, fastField]

theorem Trajectory.fast_deriv (hz : Trajectory β h g δ (0, ε) z T)
    {t : ℝ} (ht : t ∈ uIcc 0 T) :
    HasDerivAt (fun s => fast (z s)) (fastField β h g (fast (z t))) t := by
  rw [← fast_zero β h g δ ε (z t)]
  have hd := (hz t ht).2
  exact ((ContinuousLinearMap.fst ℝ Pair Pair).hasFDerivAt.comp_hasDerivAt t
    ((ContinuousLinearMap.fst ℝ Point Pair).hasFDerivAt.comp_hasDerivAt t hd)).prodMk
    ((ContinuousLinearMap.snd ℝ Point Pair).hasFDerivAt.comp_hasDerivAt t hd)

/-- With auxiliary parameter zero, the fast path is completely independent of
the detuning and the initial slow coordinates. -/
theorem fast_eq {ε' : ℝ} (hz : Trajectory β h g δ (0, ε) z T)
    (hz' : Trajectory β h g δ (0, ε') z' T)
    (hx : fast (z 0) = fast (z' 0)) :
    EqOn (fun s => fast (z s)) (fun s => fast (z' s)) (uIcc 0 T) :=
  Modal.eqOn_of_locallyLipschitz (fast_smooth β h g 1).locallyLipschitz ordConnected_uIcc
    (fun _ hs => hz.fast_deriv hs) (fun _ hs => hz'.fast_deriv hs) left_mem_uIcc hx

/-! ## Compactly supported extension -/

section Extension

variable {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem exists_compact_extension {K U : Set X} {f : X → E}
    (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) (hf : ContDiffOn ℝ ∞ f U) :
    ∃ G : X → E, ContDiff ℝ ∞ G ∧ HasCompactSupport G ∧
      ∃ W : Set X, IsOpen W ∧ K ⊆ W ∧ W ⊆ U ∧ EqOn G f W := by
  obtain ⟨L, hL, hKL, hLU⟩ := exists_compact_between hK hU hKU
  obtain ⟨χ, hχ, h₁, h₀⟩ := exists_smooth_cutoff hK isOpen_interior hKL
  refine ⟨fun y => χ y • f y, contDiff_iff_contDiffAt.mpr ?_, ?_,
    interior L ∩ interior {x | χ x = 1}, isOpen_interior.inter isOpen_interior, ?_, ?_, ?_⟩
  · intro x
    by_cases hx : x ∈ interior L
    · exact hχ.contDiffAt.smul (hf.contDiffAt (hU.mem_nhds (hLU (interior_subset hx))))
    · apply (contDiffAt_const (c := (0 : E))).congr_of_eventuallyEq
      filter_upwards [h₀ x hx] with y hy
      simp [hy]
  · apply HasCompactSupport.intro' hL hL.isClosed
    intro x hx
    simp [(h₀ x (fun hi => hx (interior_subset hi))).self_of_nhds]
  · exact fun x hx => ⟨hKL hx, mem_interior_iff_mem_nhds.mpr (h₁ x hx)⟩
  · exact fun _ hx => hLU (interior_subset hx.1)
  · intro x hx
    have h : χ x = 1 := interior_subset hx.2
    simp [h]

end Extension


/-! ## Uniform neighborhoods of full arcs -/

/-- Openness of the constraint can be made uniform over the flight.
Both the initial data and the terminal time may move. -/
theorem moving_tube {P E : Type*} [TopologicalSpace P] [TopologicalSpace E]
    {Z : P → E → ℝ → E} {p : P} {x : E} {W : Set (P × E)}
    (hZ : Continuous (fun u : (P × E) × ℝ => Z u.1.1 u.1.2 u.2))
    (hW : IsOpen W) (hw : ∀ t ∈ uIcc 0 T, (p, Z p x t) ∈ W) :
    ∀ᶠ w in 𝓝 (p, x, T), ∀ t ∈ uIcc 0 w.2.2, (w.1, Z w.1 w.2.1 t) ∈ W := by
  let H := fun u : (P × E) × ℝ => (u.1.1, Z u.1.1 u.1.2 u.2)
  have hH : Continuous H := continuous_fst.fst.prodMk hZ
  have hs : {(p, x)} ×ˢ uIcc 0 T ⊆ H ⁻¹' W := by
    rintro ⟨q, t⟩ ⟨hq, ht⟩
    change q = (p, x) at hq
    subst q
    exact hw t ht
  obtain ⟨U, V, hu, hv, hxu, hIV, hUV⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_uIcc (hW.preimage hH) hs
  obtain ⟨r, hr, hrV⟩ := Metric.mem_nhds_iff.mp (hv.mem_nhds (hIV right_mem_uIcc))
  have hx : ContinuousAt (fun w : P × E × ℝ => (w.1, w.2.1)) (p, x, T) :=
    continuousAt_fst.prodMk continuousAt_snd.fst
  have ht : ContinuousAt (fun w : P × E × ℝ => w.2.2) (p, x, T) := continuousAt_snd.snd
  filter_upwards [hx.preimage_mem_nhds (hu.mem_nhds (hxu (mem_singleton _))),
    ht.preimage_mem_nhds (Metric.ball_mem_nhds T hr)] with w hu' hv'
  intro t hwt
  apply hUV (a := ((w.1, w.2.1), t))
  refine ⟨hu', ?_⟩
  rcases (show uIcc 0 w.2.2 ⊆ uIcc 0 T ∪ uIcc T w.2.2 from uIcc_subset_uIcc_union_uIcc)
    hwt with ht' | ht'
  · exact hIV ht'
  · apply hrV
    apply lt_of_le_of_lt (Real.dist_le_of_mem_uIcc ht' left_mem_uIcc)
    rw [dist_comm]
    exact hv'

/-- The domain of the augmented field contains the entire auxiliary
parameter line whenever the rotating chart is valid. -/
def domain : Set (Params × State) := {p | (p.1.2, p.2) ∈ valid}

theorem isOpen_domain : IsOpen domain :=
  isOpen_valid.preimage (continuous_fst.snd.prodMk continuous_snd)


/-- One smooth family suffices for every arc whose image lies in a
prescribed compact set in the chart. No global bound on the original
vector field away from those arcs is needed. -/
theorem exists_family (β h g δ : ℝ) {K : Set (Params × State)}
    (hK : IsCompact K) (hV : K ⊆ domain) :
    ∃ Z : Params → State → ℝ → State,
      ContDiff ℝ ∞ (fun w : (Params × State) × ℝ => Z w.1.1 w.1.2 w.2) ∧
      (∀ p x, Z p x 0 = x) ∧
      (∀ p x s t, Z p x (s + t) = Z p (Z p x s) t) ∧
      ∀ p γ T, Trajectory β h g δ p γ T → (∀ t ∈ uIcc 0 T, (p, γ t) ∈ K) →
        EqOn (Z p (γ 0)) γ (uIcc 0 T) ∧
        ∀ᶠ w in 𝓝 (p, γ 0, T), Trajectory β h g δ w.1 (Z w.1 w.2.1) w.2.2 := by
  have hd : ContDiffOn ℝ ∞ (Function.uncurry (augmented β h g δ)) domain :=
    fun _ hw => (augmented_smooth β h g δ hw).contDiffWithinAt
  obtain ⟨G, hG, hc, W, hW, hKW, hWU, heq⟩ :=
    exists_compact_extension hK isOpen_domain hV hd
  obtain ⟨Z, hZ, hz, hD, ha, hu⟩ := SmoothFlow.exists_flow_of_hasCompactSupport hG hc
  refine ⟨Z, hZ, hz, ha, ?_⟩
  intro p γ T hγ hmem
  have hre : EqOn γ (Z p (γ 0)) (uIcc 0 T) := by
    apply hu p (γ 0) _ γ ordConnected_uIcc left_mem_uIcc rfl
    intro t ht
    exact ((hγ t ht).2).congr_deriv (heq (hKW (hmem t ht))).symm
  refine ⟨hre.symm, ?_⟩
  have hw : ∀ t ∈ uIcc 0 T, (p, Z p (γ 0) t) ∈ W := by
    intro t ht
    rw [← hre ht]
    exact hKW (hmem t ht)
  filter_upwards [moving_tube hZ.continuous hW hw] with w hwt
  intro t ht
  exact ⟨hWU (hwt t ht), (hD _ _ _).congr_deriv (heq (hwt t ht))⟩

theorem exists_lifted {γ : ℝ → State} (hγ : Arc.Solves β h g δ 0 γ T) :
    ∃ Z : Params → State → ℝ → State,
      ContDiff ℝ ∞ (fun w : (Params × State) × ℝ => Z w.1.1 w.1.2 w.2) ∧
      (∀ p x, Z p x 0 = x) ∧
      EqOn (Z (0, 0) (γ 0)) γ (uIcc 0 T) ∧
      ∀ᶠ w in 𝓝 ((0, 0), γ 0, T), Trajectory β h g δ w.1 (Z w.1 w.2.1) w.2.2 := by
  let p : Params := (0, 0)
  let K := (fun t => (p, γ t)) '' uIcc 0 T
  have hc : ContinuousOn γ (uIcc 0 T) :=
    fun _ ht => (hγ _ ht).2.continuousAt.continuousWithinAt
  have hK : IsCompact K := isCompact_uIcc.image_of_continuousOn (continuousOn_const.prodMk hc)
  have hV : K ⊆ domain := by
    rintro _ ⟨t, ht, rfl⟩
    exact (hγ t ht).1
  have hs : Trajectory β h g δ p γ T := by
    simpa [p] using trajectory_iff.mpr hγ
  obtain ⟨Z, hZ, hz, _, hu⟩ := exists_family β h g δ hK hV
  exact ⟨Z, hZ, hz, hu p γ T hs (fun _ ht => mem_image_of_mem _ ht)⟩


/-- On the physical parabola the cutoff flow solves the original modal
system after the coordinate change. -/
theorem Trajectory.physical (hz : Trajectory β h g δ (ε ^ 2, ε) z T) {t : ℝ}
    (ht : t ∈ uIcc 0 T) :
    HasDerivAt (fun s => lift ε (z s)) (Rotation.physical β h g δ ε (lift ε (z t))) t := by
  obtain ⟨hv, hd⟩ := trajectory_iff.mp hz t ht
  exact pushforward hd hv.1.ne' hv.2.ne'

/-- The true nearby equation is attained on a neighborhood of the entire
flight, after substitution of the physical parameters. -/
theorem exists_exact_lifted {γ : ℝ → State} (hγ : Arc.Solves β h g δ 0 γ T) :
    ∃ Z : ℝ → State → ℝ → State,
      ContDiff ℝ ∞ (fun w : (ℝ × State) × ℝ => Z w.1.1 w.1.2 w.2) ∧
      (∀ e x, Z e x 0 = x) ∧
      EqOn (Z 0 (γ 0)) γ (uIcc 0 T) ∧
      ∀ᶠ w in 𝓝 ((0 : ℝ), γ 0, T), Arc.Solves β h g δ w.1 (Z w.1 w.2.1) w.2.2 := by
  obtain ⟨Z, hZ, hz, heq, ht⟩ := exists_lifted hγ
  let A := fun e : ℝ => (e ^ 2, e)
  have ha : ContDiff ℝ ∞ A := by unfold A; fun_prop
  refine ⟨fun e x => Z (A e) x, ?_, fun _ _ => hz _ _, ?_, ?_⟩
  · exact hZ.comp (((ha.comp contDiff_fst.fst).prodMk contDiff_fst.snd).prodMk contDiff_snd)
  · simpa [A] using heq
  · let f := fun x : ℝ × State × ℝ => (A x.1, x.2)
    have hf : Continuous f := (ha.continuous.comp continuous_fst).prodMk continuous_snd
    have h0 : f (0, γ 0, T) = ((0, 0), γ 0, T) := by simp [f, A]
    rw [← h0] at ht
    filter_upwards [(hf.continuousAt.tendsto).eventually ht] with w hw
    exact trajectory_iff.mp hw

/-- The trajectory does not depend on the choice of cutoff. -/
theorem Trajectory.eqOn {p : Params} (hz : Trajectory β h g δ p z T)
    (hy : Trajectory β h g δ p z' T) (hx : z 0 = z' 0) :
    EqOn z z' (uIcc 0 T) := by
  let K := fun γ : ℝ → State => (fun t => (p, γ t)) '' uIcc 0 T
  have aux {γ : ℝ → State} (hγ : Trajectory β h g δ p γ T) :
      IsCompact (K γ) ∧ K γ ⊆ domain := by
    have hc : ContinuousOn γ (uIcc 0 T) :=
      fun _ ht => (hγ _ ht).2.continuousAt.continuousWithinAt
    refine ⟨isCompact_uIcc.image_of_continuousOn (continuousOn_const.prodMk hc), ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    exact (hγ t ht).1
  obtain ⟨Z, _, _, _, hu⟩ := exists_family β h g δ ((aux hz).1.union (aux hy).1)
    (union_subset (aux hz).2 (aux hy).2)
  have h₁ := (hu p z T hz (fun _ ht => Or.inl (mem_image_of_mem _ ht))).1
  have h₂ := (hu p z' T hy (fun _ ht => Or.inr (mem_image_of_mem _ ht))).1
  rw [hx] at h₁
  exact h₁.symm.trans h₂

end Kirchhoff.Slow.LocalFlow

namespace Kirchhoff.Slow.Arc

open Rotation

theorem Solves.eqOn {β h g δ ε T : ℝ} {z y : ℝ → State}
    (hz : Solves β h g δ ε z T) (hy : Solves β h g δ ε y T) (hx : z 0 = y 0) :
    EqOn z y (uIcc 0 T) :=
  (LocalFlow.trajectory_iff.mpr hz).eqOn (LocalFlow.trajectory_iff.mpr hy) hx

end Kirchhoff.Slow.Arc
