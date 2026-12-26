module

public import Kirchhoff.Cascade.PhysicalSelection

@[expose] public section

/-!
# Openness of the additional marked tests

We use the physical Hill trace at the continued marks, including the
change of time unit at the end of a generation. Only continuity on the
actual admissible domain is needed.
-/

noncomputable section
namespace Kirchhoff.Weights.Coupled

open Cascade Cascade.Factors Cascade.PassiveRoute Cascade.MarkTemplates
open Set Filter Function Topology

theorem continuous_trace {X : Type*} [TopologicalSpace X] {P : X → ℝ → ℝ}
    {T ρ : X → ℝ} (hc : Continuous (uncurry P)) (ht : Continuous T)
    (hp : ∀ x, 0 < T x) (hr : Continuous ρ) :
    Continuous (fun x => Hill.trace (P x) (T x) (ρ x)) := by
  let tr : PassiveTransfer.Op →ₗ[ℝ] ℝ :=
    { toFun := Elliptic.tr
      map_add' := fun A B => by simp [Elliptic.tr]
      map_smul' := fun r A => by simp [Elliptic.tr] }
  have H := PassiveTransfer.continuous_transfer hc hr (continuous_const (y := 0)) ht
  exact (tr.continuous_of_finiteDimensional.comp H).congr fun x =>
    PassiveTransfer.trace_transfer (hc.uncurry_left x) (hp x).le (ρ x)

variable {a f g β E : ℝ} {V : Set Key} {y : Key → Pair} {T : Key → ℝ}

/-- Absolute trace in the time units of an edge. -/
def markTrace (a β : ℝ) (y : Key → Pair) (T : Key → ℝ) (d : Bool) (e : EdgeData) (ρ : ℝ) :=
  |Hill.trace (Factors.profile β (endpoint d e) (y (key a d e))) (duration a T d e) ρ|

theorem continuousAt_markTrace (ha : 0 < a) (β : ℝ)
    (hy : ContinuousOn y V) (hT : ContinuousOn T V) (hpos : ∀ k ∈ V, 0 < T k)
    {d : Bool} {e : EdgeData} (hk : V ∈ 𝓝 (key a d e)) (ρ : ℝ) :
    ContinuousAt (fun z : EdgeData × ℝ => markTrace a β y T d z.1 z.2) (e,ρ) := by
  let S := key a d ⁻¹' V
  have hV : MapsTo (key a d) S V := fun _ h => h
  have hS : S ∈ 𝓝 e := (continuous_key a d).continuousAt.preimage_mem_nhds hk
  let A : Set (EdgeData × ℝ) := Prod.fst ⁻¹' S
  have hA : A ∈ 𝓝 (e,ρ) := continuous_fst.continuousAt.preimage_mem_nhds hS
  have he : Continuous (fun z : A => z.val.1) := continuous_fst.comp continuous_subtypeVal
  have hm : MapsTo (fun z : EdgeData × ℝ => z.1) A S := fun _ h => h
  have hc : Continuous (uncurry (fun z : A =>
      profile β (endpoint d z.val.1) (y (key a d z.val.1)))) := by
    refine continuous_profile β ((continuous_endpoint d).comp he) ?_
    exact continuousOn_iff_continuous_domRestrict.mp
      ((hy.comp (continuous_key a d).continuousOn hV).comp continuous_fst.continuousOn hm)
  have ht : Continuous (fun z : A => duration a T d z.val.1) :=
    continuousOn_iff_continuous_domRestrict.mp
      ((continuousOn_duration a hT hV).comp continuous_fst.continuousOn hm)
  have ht' (z : A) : 0 < duration a T d z.val.1 := duration_pos ha hpos z.property
  have H : ContinuousOn (fun z : EdgeData × ℝ => markTrace a β y T d z.1 z.2) A := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact (continuous_trace hc ht ht' (continuous_snd.comp continuous_subtypeVal)).abs
  exact H.continuousAt hA

/-- On the unsigned representative the active period and its transfer
are exactly those used by the trace test. -/
theorem markTrace_pieces {σ : Type*}
    (w : σ → EdgeData → Modal.State (Fin 3)) (L R : σ → EdgeData → ℕ → ℝ)
    (s : σ) (d : Bool) (e : EdgeData) (ρ : ℝ) :
    let X := pieces a β y T w L R s e
    |Hill.trace (X.mark (!d)) (X.period (!d)) ρ| = markTrace a β y T d e ρ := by
  have h (k : Key) : Modal.reflectPairs (fun _ => 1) (y k) = y k := by
    ext <;> simp [Modal.reflectPairs]
  cases d <;> simp [markTrace, pieces, family, Piece.mark, Piece.period, markedCoeffs,
    profiles, branchStates, signedState, branchDurations, h]


/-- The four external blocks at the switching edges, and the three
additional trace tests on the same chain. -/
structure TraceTests (a f g β : ℝ) (y : Key → Pair) (T : Key → ℝ)
    (z : Profile.Quad) : Prop where
  newF : 2 < markTrace a β y T false (Profile.template a f g 0 z) (a*f*z 2)
  oldF : 2 < markTrace a β y T true (Profile.template a f g 0 z) (f*z 0)
  newG : 2 < markTrace a β y T false (Profile.template a f g 2 z) (a*g*z 3)
  oldG : 2 < markTrace a β y T true (Profile.template a f g 2 z) (g*z 1)
  left : 2 < markTrace a β y T false (Profile.template a f g 0 z) (a*g*z 3)
  right : 2 < markTrace a β y T true (Profile.template a f g 0 z) (a*g*z 3)
  elliptic : markTrace a β y T false (Profile.template a f g 2 z) (f*z 0) < 2

theorem traceTests_near (ha : 0 < a)
    (hy : ContinuousOn y V) (hT : ContinuousOn T V) (hpos : ∀ k ∈ V, 0 < T k)
    (hV : ∀ r : Fin 4, V ∈ 𝓝 (key a false (Profile.nominal a f g r)))
    (ht : TraceTests a f g β y T (fun _ => 1)) :
    ∀ᶠ z in 𝓝 (fun _ => 1), TraceTests a f g β y T z := by
  have hk (r : Fin 4) (d : Bool) : V ∈ 𝓝 (key a d (Profile.nominal a f g r)) := by
    cases d
    · exact hV r
    · rw [key_nominal ha]
      exact hV _
  have hc (r : Fin 4) (d : Bool) (ρ : ℝ) (k : Fin 4) : ContinuousAt
      (fun z => markTrace a β y T d (Profile.template a f g r z) (ρ * z k))
      (fun _ => 1) := by
    have h : Continuous (fun z => (Profile.template a f g r z, ρ * z k)) :=
      (Profile.continuous_template a f g r).prodMk (continuous_const.mul (continuous_apply k))
    exact (continuousAt_markTrace ha β hy hT hpos (hk r d) (ρ * 1)).comp
      (f := fun z => (Profile.template a f g r z, ρ * z k)) h.continuousAt
  filter_upwards [(hc 0 false (a*f) 2).eventually (Ioi_mem_nhds ht.newF),
    (hc 0 true f 0).eventually (Ioi_mem_nhds ht.oldF),
    (hc 2 false (a*g) 3).eventually (Ioi_mem_nhds ht.newG),
    (hc 2 true g 1).eventually (Ioi_mem_nhds ht.oldG),
    (hc 0 false (a*g) 3).eventually (Ioi_mem_nhds ht.left),
    (hc 0 true (a*g) 3).eventually (Ioi_mem_nhds ht.right),
    (hc 2 false f 0).eventually (Iio_mem_nhds ht.elliptic)]
    with z hnF hoF hnG hoG hl hr he
  exact ⟨hnF, hoF, hnG, hoG, hl, hr, he⟩

end Kirchhoff.Weights.Coupled
