module

public import Kirchhoff.Slow.EndpointModel
public import Kirchhoff.Slow.GroupInverse

@[expose] public section

/-!
# Tail estimates on the three matched trajectories

First work in the fast frame. The inverse on each repeated background
is already available from the full forced equations. Applying it to
the translated difference gives exponential decay at every hit. Passing
to physical section coordinates only costs the maximum norm of the
finitely many frames. No constant is asserted uniform in the detuning.
-/

noncomputable section

open Filter Function Set
open scoped Topology

namespace Kirchhoff.Slow.Estimate.Route.Input

open Itinerary Certificate.Symbolic Matching Increments Schedule Endpoint

theorem issuer_path (I : Input) (ε : ℝ) :
    ∀ᶠ n in atBot, I.path ε connecting n = I.path ε issuer n := by
  filter_upwards [eventually_lt_atBot (0:ℤ)] with n hn
  exact labels_left _ _ _ _ _ _ _ hn

theorem receiver_path (I : Input) (ε : ℝ) :
    ∀ᶠ n in atTop, I.path ε connecting n =
      I.path ε receiver (n - hitStart I.W I.α I.L I.β I.H I.p ε 1) := by
  let a := hitStart I.W I.α I.L I.β I.H I.p ε 1
  filter_upwards [eventually_ge_atTop a] with n hn
  have h := labels_right I.W I.α I.L I.β I.H I.p ε (sub_nonneg.mpr hn)
  change I.path ε connecting (a + (n-a)) = I.path ε receiver (n-a) at h
  rw [show a + (n-a) = n by omega] at h
  exact h


namespace Prepared

variable {I : Input} {c f : ContDiffBump (0 : ℝ)} {V : FastTable} {T : HitTable}
  {ε m C J : ℝ} (P : I.Prepared c f V T ε m C J)
  (hE : I.G = edge Certificate.Physical.returnMap)
  (hR : I.R = Certificate.Section.radius)
  (ht : Planar.Tested Certificate.Physical.returnMap)

set_option maxRecDepth 4096

theorem jac_inverse (r : Route) :
    ∃ K, Bilateral.HasInverse (P.jac r) (fun _ => 1) K := by
  obtain ⟨K,hK⟩ := P.full_inverse r (P.box r) (P.solves r)
  have he : (fun i => fderiv ℝ ((P.system r).hit ε i)
      ((P.system r).point ε (P.solution r) i)) = P.jac r :=
    funext fun i => ((P.bounds r).jacobian_spec (P.box r) i).fderiv
  rw [he] at hK
  exact ⟨K,hK⟩

private theorem lift_bound :
    ∃ B ≥ 0, ∀ (i : Node) (x y : Four),
      dist (RawOrbit.lift i 0 x) (RawOrbit.lift i 0 y) ≤ B * dist x y := by
  obtain ⟨B,hB⟩ := (finite_range
    (fun i : Node => ‖(RawOrbit.transport i).toContinuousLinearMap‖)).bddAbove
  refine ⟨max B 0, le_max_right _ _, fun i x y => ?_⟩
  rw [dist_eq_norm,dist_eq_norm]
  exact (convex_univ : Convex ℝ (univ : Set Four)).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => (RawOrbit.d_lift i 0 z).differentiableAt)
    (fun z _ => by rw [(RawOrbit.d_lift i 0 z).fderiv]; exact (hB ⟨i,rfl⟩).trans (le_max_left _ _))
    (mem_univ y) (mem_univ x)

include hE hR ht


theorem issuer_jacobian
    (hd : ∀ i, ContDiffAt ℝ 1 ((P.system issuer).hit ε i)
      ((P.system issuer).point ε (P.solution issuer) i)) (i : ℤ) :
    Tendsto (fun k => P.jac connecting ((P.system connecting).blocks.start k + i))
      atBot (𝓝 (P.jac issuer i)) :=
  (P.coded hE hR connecting).issuer_jacobian ht I.connection
    (P.bounds issuer) (P.box connecting) (P.solves connecting)
    (P.solve issuer) (P.box issuer) (P.solves issuer)
    (P.coded hE hR issuer) (P.bounds connecting) hd i

theorem issuer_group_limit
    (hd : ∀ i, ContDiffAt ℝ 1 ((P.system issuer).hit ε i)
      ((P.system issuer).point ε (P.solution issuer) i)) :
    Tendsto (grouped (P.system connecting).blocks (P.jac connecting)) atBot
      (𝓝 (product (P.jac issuer) (hits I.W ε past))) :=
  group_limit (P.coded hE hR connecting).issuer_length (P.issuer_jacobian hE hR ht hd)

theorem receiver_jacobian
    (hd : ∀ i, ContDiffAt ℝ 1 ((P.system receiver).hit ε i)
      ((P.system receiver).point ε (P.solution receiver) i)) (i : ℤ) :
    Tendsto (fun k => P.jac connecting ((P.system connecting).blocks.start k + i))
      atTop (𝓝 (P.jac receiver i)) :=
  (P.coded hE hR connecting).receiver_jacobian ht I.connection
    (P.bounds receiver) (P.box connecting) (P.solves connecting)
    (P.solve receiver) (P.box receiver) (P.solves receiver)
    (P.coded hE hR receiver) (P.bounds connecting) hd i

theorem receiver_group_limit
    (hd : ∀ i, ContDiffAt ℝ 1 ((P.system receiver).hit ε i)
      ((P.system receiver).point ε (P.solution receiver) i)) :
    Tendsto (grouped (P.system connecting).blocks (P.jac connecting)) atTop
      (𝓝 (product (P.jac receiver) (hits I.W ε (future I.α I.L I.β I.H)))) :=
  group_limit (P.coded hE hR connecting).receiver_length (P.receiver_jacobian hE hR ht hd)

theorem grouped_inverse
    (hl : ∀ i, ContDiffAt ℝ 1 ((P.system issuer).hit ε i)
      ((P.system issuer).point ε (P.solution issuer) i))
    (hr : ∀ i, ContDiffAt ℝ 1 ((P.system receiver).hit ε i)
      ((P.system receiver).point ε (P.solution receiver) i))
    (sl : Split (product (P.jac issuer) (hits I.W ε past)))
    (sr : Split (product (P.jac receiver) (hits I.W ε (future I.α I.L I.β I.H)))) :
    ∃ K > 0, Bilateral.HasInverse (grouped (P.system connecting).blocks (P.jac connecting))
      (fun _ => 1) K :=
  (P.kernel connecting).group_inverse (P.coded hE hR connecting).issuer_length
    (P.coded hE hR connecting).receiver_length (P.issuer_jacobian hE hR ht hl)
    (P.receiver_jacobian hE hR ht hr) sl sr


theorem issuer_window (i : ℤ) :
    Tendsto (fun n : ℤ => P.full connecting
      (n * hits I.W ε past + i)) atBot
      (𝓝 (P.full issuer i)) := by
  have h := (P.coded hE hR connecting).issuer_tail ht I.connection
    (P.coded hE hR issuer) (P.solution connecting)
  change (P.system connecting).Tail (P.system issuer) ε (P.solution connecting) atBot
    (fun n => n * hits I.W ε past) _
    (fun n i => (framed (I.path ε connecting) (I.reference ε connecting)
      (n * hits I.W ε past + i) -
      framed (I.path ε issuer) (I.reference ε issuer) i,0)) at h
  rw [I.framed_reference,I.framed_reference] at h
  exact h.full_converges (P.bounds issuer) (P.box connecting) (P.solves connecting)
    (P.solve issuer) (P.box issuer) (P.solves issuer) i

theorem issuer_decay
    (hb : ∀ i z, (P.system issuer).B i (z,Pendulum.left) = 0) :
    ∃ μ > 0, ∃ K ≥ 0, ∀ᶠ n in atBot,
      dist (P.full connecting n) (P.full issuer n) ≤ K * Real.exp (-μ * |(n:ℝ)|) := by
  obtain ⟨hy,hA⟩ := P.repeats hE hR ht issuer (issuer_period I.W ε) (fun _ => rfl) hb
  obtain ⟨_,hi⟩ := P.jac_inverse issuer
  have hp := (P.coded hE hR issuer).toAligned.issuer_positive
  have hg := edges_agree (issuer_labels I.W I.α I.L I.β I.H I.p ε hp)
  have he := (P.centered hE issuer).full_hit (P.solves issuer)
  have hd := (P.centered hE issuer).full_derivative (P.bounds issuer) (P.box issuer)
  have hx := (P.centered hE connecting).translated_hit (P.solves connecting) hg
  have h := Translated.left_exponential_of_inverse (a := 0)
    hp hy hA hd he hi (Eventually.of_forall fun n => by simp) hx (P.issuer_window hE hR ht)
  simpa only [sub_zero] using h

theorem issuer_physical_decay
    (hb : ∀ i z, (P.system issuer).B i (z,Pendulum.left) = 0) :
    ∃ μ > 0, ∃ K ≥ 0, ∀ᶠ n in atBot,
      dist (P.physical connecting n) (P.physical issuer n) ≤
        K * Real.exp (-μ * |(n:ℝ)|) := by
  obtain ⟨μ,hμ,K,hK,h⟩ := P.issuer_decay hE hR ht hb
  obtain ⟨B,hB,hb'⟩ := lift_bound
  refine ⟨μ,hμ,B*K,mul_nonneg hB hK,?_⟩
  filter_upwards [I.issuer_path ε, h] with n hn hn'
  rw [physical_full,physical_full,hn,mul_assoc]
  exact (hb' _ _ _).trans (mul_le_mul_of_nonneg_left hn' hB)

theorem receiver_window (i : ℤ) :
    Tendsto (fun n : ℤ => P.full connecting
      ((hitStart I.W I.α I.L I.β I.H I.p ε 1) + n * hits I.W ε (future I.α I.L I.β I.H) + i)) atTop
      (𝓝 (P.full receiver i)) := by
  have h := (P.coded hE hR connecting).receiver_tail ht I.connection
    (P.coded hE hR receiver) (P.solution connecting)
  change (P.system connecting).Tail (P.system receiver) ε (P.solution connecting) atTop
    (fun n => (hitStart I.W I.α I.L I.β I.H I.p ε 1) + n * hits I.W ε (future I.α I.L I.β I.H)) _
    (fun n i => (framed (I.path ε connecting) (I.reference ε connecting)
      ((hitStart I.W I.α I.L I.β I.H I.p ε 1) + n * hits I.W ε (future I.α I.L I.β I.H) + i) -
      framed (I.path ε receiver) (I.reference ε receiver) i,0)) at h
  rw [I.framed_reference,I.framed_reference] at h
  exact h.full_converges (P.bounds receiver) (P.box connecting) (P.solves connecting)
    (P.solve receiver) (P.box receiver) (P.solves receiver) i

theorem receiver_decay
    (hb : ∀ i z, (P.system receiver).B i (z,0) = 0) :
    ∃ μ > 0, ∃ K ≥ 0, ∀ᶠ n in atTop,
      dist (P.full connecting n) (P.full receiver (n - hitStart I.W I.α I.L I.β I.H I.p ε 1)) ≤ K * Real.exp (-μ * |(n:ℝ)|) := by
  obtain ⟨hy,hA⟩ := P.repeats hE hR ht receiver (periodic_hits I.W I.α I.L I.β I.H ε) (fun _ => rfl) hb
  obtain ⟨_,hi⟩ := P.jac_inverse receiver
  have hp := (P.coded hE hR receiver).toAligned.receiver_positive
  have hg := edges_agree (receiver_labels I.W I.α I.L I.β I.H I.p ε hp)
  have he := (P.centered hE receiver).full_hit (P.solves receiver)
  have hd := (P.centered hE receiver).full_derivative (P.bounds receiver) (P.box receiver)
  have hx := (P.centered hE connecting).translated_hit (P.solves connecting) hg
  have h := Translated.right_exponential_of_inverse (a := (hitStart I.W I.α I.L I.β I.H I.p ε 1))
    hp hy hA hd he hi (Eventually.of_forall fun n => by simp) hx (P.receiver_window hE hR ht)
  exact h

theorem receiver_physical_decay
    (hb : ∀ i z, (P.system receiver).B i (z,0) = 0) :
    ∃ μ > 0, ∃ K ≥ 0, ∀ᶠ n in atTop,
      dist (P.physical connecting n) (P.physical receiver (n - hitStart I.W I.α I.L I.β I.H I.p ε 1)) ≤
        K * Real.exp (-μ * |(n:ℝ)|) := by
  obtain ⟨μ,hμ,K,hK,h⟩ := P.receiver_decay hE hR ht hb
  obtain ⟨B,hB,hb'⟩ := lift_bound
  refine ⟨μ,hμ,B*K,mul_nonneg hB hK,?_⟩
  filter_upwards [I.receiver_path ε, h] with n hn hn'
  rw [physical_full,physical_full,hn,mul_assoc]
  exact (hb' _ _ _).trans (mul_le_mul_of_nonneg_left hn' hB)


omit ht in
theorem issuer_path_block (i : ℤ) :
    ∀ᶠ k in atBot, I.path ε connecting ((P.system connecting).blocks.start k + i) =
      I.path ε issuer i := by
  filter_upwards [(P.coded hE hR connecting).issuer_edges
    (P.coded hE hR issuer) i] with k hk
  exact congrArg Prod.fst hk

theorem issuer_physical_block (i : ℤ) :
    Tendsto (fun k => P.physical connecting ((P.system connecting).blocks.start k + i))
      atBot (𝓝 (P.physical issuer i)) := by
  rw [P.physical_full issuer i]
  have hw := (P.coded hE hR connecting).issuer_translate
    (J := fun j => P.full connecting (j+i)) (P.issuer_window hE hR ht i)
  apply ((RawOrbit.d_lift (I.path ε issuer i) 0 _).continuousAt.tendsto.comp hw).congr'
  filter_upwards [P.issuer_path_block hE hR i] with k hk
  rw [P.physical_full, hk]
  rfl

omit ht in
theorem receiver_path_block (i : ℤ) :
    ∀ᶠ k in atTop, I.path ε connecting ((P.system connecting).blocks.start k + i) =
      I.path ε receiver i := by
  filter_upwards [(P.coded hE hR connecting).receiver_edges
    (P.coded hE hR receiver) i] with k hk
  exact congrArg Prod.fst hk

theorem receiver_physical_block (i : ℤ) :
    Tendsto (fun k => P.physical connecting ((P.system connecting).blocks.start k + i))
      atTop (𝓝 (P.physical receiver i)) := by
  rw [P.physical_full receiver i]
  have hw := (P.coded hE hR connecting).receiver_translate
    (J := fun j => P.full connecting (j+i)) (P.receiver_window hE hR ht i)
  apply ((RawOrbit.d_lift (I.path ε receiver i) 0 _).continuousAt.tendsto.comp hw).congr'
  filter_upwards [P.receiver_path_block hE hR i] with k hk
  rw [P.physical_full, hk]
  rfl

/-- At each node, the connecting orbit can accumulate only on
the two limiting orbits at that same node. -/
theorem physical_closure (j : Node) :
    IsCompact (closure (P.physical connecting '' {n | I.path ε connecting n = j})) ∧
    closure (P.physical connecting '' {n | I.path ε connecting n = j}) ⊆
      P.physical connecting '' {n | I.path ε connecting n = j} ∪
      P.physical issuer '' {n | I.path ε issuer n = j} ∪
      P.physical receiver '' {n | I.path ε receiver n = j} :=
  Translated.closure_fiber (P.coded hE hR connecting).issuer_length
    (P.coded hE hR connecting).receiver_length (P.issuer_physical_block hE hR ht)
    (P.receiver_physical_block hE hR ht) (P.issuer_path_block hE hR)
    (P.receiver_path_block hE hR) j

/-- Sufficient domain test for continuation with constant parameters,
or any other continuous change of variables. -/
theorem physical_closure_subset {E : Type*} [TopologicalSpace E] [T2Space E]
    {g : RawOrbit.Space → E} {U : Node → Set E} (hg : Continuous g)
    (hu : ∀ r n, g (P.physical r n) ∈ U (I.path ε r n)) (j : Node) :
    closure ((fun n => g (P.physical connecting n)) '' {n | I.path ε connecting n = j}) ⊆
      U j := by
  obtain ⟨hk,hsub⟩ := P.physical_closure hE hR ht j
  have hh (r : Route) : g '' (P.physical r '' {n | I.path ε r n = j}) ⊆ U j := by
    rintro _ ⟨_,⟨n,hn,rfl⟩,rfl⟩
    exact (show I.path ε r n = j from hn) ▸ hu r n
  rw [← image_image]
  refine (closure_minimal (image_mono subset_closure) (hk.image hg).isClosed).trans ?_
  refine (image_mono hsub).trans ?_
  rw [image_union,image_union]
  exact union_subset (union_subset (hh connecting) (hh issuer)) (hh receiver)



/-- Every endpoint mark is approximated by connecting marks of
the very same node. -/
theorem physical_mem_closure (r : Route) (i : ℤ) :
    P.physical r i ∈ closure
      (P.physical connecting '' {n | I.path ε connecting n = I.path ε r i}) := by
  cases r with
  | connecting => exact subset_closure ⟨i,rfl,rfl⟩
  | issuer =>
    apply mem_closure_of_tendsto (P.issuer_physical_block hE hR ht i)
    filter_upwards [P.issuer_path_block hE hR i] with n hn
    exact ⟨_,hn,rfl⟩
  | receiver =>
    apply mem_closure_of_tendsto (P.receiver_physical_block hE hR ht i)
    filter_upwards [P.receiver_path_block hE hR i] with n hn
    exact ⟨_,hn,rfl⟩

/-- The same local domain works on all three routes. -/
theorem physical_all_closure_subset {E : Type*} [TopologicalSpace E] [T2Space E]
    {g : RawOrbit.Space → E} {U : Node → Set E} (hg : Continuous g)
    (hu : ∀ r n, g (P.physical r n) ∈ U (I.path ε r n)) (r : Route) (j : Node) :
    closure ((fun n => g (P.physical r n)) '' {n | I.path ε r n = j}) ⊆ U j := by
  refine Set.Subset.trans ?_ (P.physical_closure_subset hE hR ht hg hu j)
  apply closure_minimal _ isClosed_closure
  rintro _ ⟨n,hn,rfl⟩
  have h := P.physical_mem_closure hE hR ht r n
  rw [show I.path ε r n = j from hn] at h
  rw [← image_image]
  exact image_closure_subset_closure_image hg ⟨_,h,rfl⟩

/-- One bound for every physical hit of the three matched trajectories. -/
theorem physical_all_bound : ∃ B ≥ 0, ∀ r i, ‖P.physical r i‖ ≤ B := by
  have hk : IsCompact (⋃ j : Node, closure
      (P.physical connecting '' {n | I.path ε connecting n = j})) :=
    isCompact_iUnion fun j => (P.physical_closure hE hR ht j).1
  obtain ⟨B,hB⟩ := hk.exists_bound_of_continuousOn
    (continuous_id (X := RawOrbit.Space)).continuousOn
  refine ⟨max B 0,le_max_right _ _,fun r i => ?_⟩
  exact (hB _ (mem_iUnion.mpr
    ⟨I.path ε r i,P.physical_mem_closure hE hR ht r i⟩)).trans (le_max_left _ _)

theorem physical_bound : ∃ B ≥ 0, ∀ i, ‖P.physical connecting i‖ ≤ B := by
  obtain ⟨B,hB,h⟩ := P.physical_all_bound hE hR ht
  exact ⟨B,hB,h connecting⟩

end Prepared

end Kirchhoff.Slow.Estimate.Route.Input
