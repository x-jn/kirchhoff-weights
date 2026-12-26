module

public import Kirchhoff.Slow.Variations
public import Mathlib.Analysis.Normed.Module.FiniteDimension

@[expose] public section

/-!
# Limits of the matched orbit at a repeated code

Only the retained variables have to be compact: the fast corrections at
all hits and the slow corrections at block starts. Their product topology
allows convergence on every fixed window. Induction through each individual
block then recovers all intermediate hits. Recentring is a translation,
so the same comparison gives convergence of the Jacobians.
-/

noncomputable section

open Set Filter BoundedContinuousFunction
open scoped Topology ContDiff

namespace Kirchhoff.Slow.Matching.System

variable {Z V ι : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  {S R : System Z V} {x y : Pair Z V} {ε M C L H T : ℝ}
  {l g : Filter ι} {ρ σ : ι → ℤ} {d : ι → ℤ → Z × V}

/-- A hit from the connecting code at elementary offset `ρ n + i` uses
the same local physical formula as the repeated code at `i`. The vector
`d n i` corrects the origin of the fast coordinates. The shifts `σ` are
measured in blocks, and `ρ` in elementary hits. -/
structure Tail (S R : System Z V) (ε : ℝ) (x : Pair Z V) (l : Filter ι)
    (ρ σ : ι → ℤ) (d : ι → ℤ → Z × V) : Prop where
  align : ∀ k, ∀ᶠ n in l, S.blocks.start (σ n + k) = ρ n + R.blocks.start k
  slow : ∀ k, Tendsto (fun n => S.p (σ n + k)) l (𝓝 (R.p k))
  localize : ∀ i, Tendsto (fun n => d n i) l (𝓝 0)
  agree : ∀ i, ∀ᶠ n in l, ∀ᶠ p in 𝓝 (S.point ε x (ρ n + i)),
    S.hit ε (ρ n + i) p + d n (i + 1) = R.hit ε i (p + d n i)

/-- The translated retained variables are viewed in a product topology,
not in a uniform norm on the whole line. -/
def window (x : Pair Z V) (ρ σ : ι → ℤ) (n : ι) : (ℤ → Z) × (ℤ → V) :=
  (fun i => x.1 (ρ n + i), fun k => x.2 (σ n + k))

def traces (x : Pair Z V) : (ℤ → Z) × (ℤ → V) := (x.1, x.2)

theorem LocalBounds.continuous_hit (h : R.LocalBounds ε M C L H T)
    (i : ℤ) (p : Z × V) (hp : ‖p.1‖ ≤ M * ε ^ 2) : ContinuousAt (R.hit ε i) p := by
  have hA := ((R.A i).comp (ContinuousLinearMap.fst ℝ Z V)).continuous.continuousAt (x := p)
  have hQ := (h.fast_smooth i p.1 hp p.2).continuousAt
  exact (hA.add hQ).prodMk ((h.smooth_step i) p).continuousAt

namespace Tail

variable (h : Tail S R ε x l ρ σ d) (hR : R.LocalBounds ε M C L H T)
  (hx : Box ε M x) (hs : S.Solves ε x)
include h hR hx hs

/-- An arbitrary converging subsequence of a translated point advances
by the limiting hit map. The formulation uses a finer filter so that no
choice of subsequence has to be made. -/
theorem next [g.NeBot] (hg : g ≤ l) (i : ℤ) {p : Z × V}
    (hp : Tendsto (fun n => S.point ε x (ρ n + i)) g (𝓝 p)) :
    Tendsto (fun n => S.point ε x (ρ n + (i + 1))) g (𝓝 (R.hit ε i p)) := by
  have hb : ‖p.1‖ ≤ M * ε ^ 2 :=
    le_of_tendsto hp.fst_nhds.norm <| Eventually.of_forall fun n =>
      (x.1.norm_coe_le_norm (ρ n + i)).trans hx.1
  have hu : Tendsto (fun n => S.point ε x (ρ n + i) + d n i) g (𝓝 p) := by
    simpa only [add_zero] using hp.add ((h.localize i).mono_left hg)
  have hv := ((hR.continuous_hit i p hb).tendsto.comp hu).sub
    ((h.localize (i + 1)).mono_left hg)
  rw [sub_zero] at hv
  refine hv.congr' ?_
  filter_upwards [(h.agree i).filter_mono hg] with n hn
  rw [Function.comp_apply, ← hn.self_of_nhds, add_sub_cancel_right, ← add_assoc,
    (S.solves_iff_hit ε x).mp hs]

/-- Propagate the slow limit inside a fixed block. No bound on intermediate
slow variables over all blocks at once is needed. -/
theorem visit_limit [g.NeBot] (hg : g ≤ l)
    (hw : Tendsto (window x ρ σ) g (𝓝 (traces y))) (k : ℤ) (j : ℕ) :
    Tendsto (fun n => S.slowAt ε x (ρ n + (R.blocks.start k + j))) g
      (𝓝 (R.visit ε y k j)) := by
  induction j with
  | zero =>
    rw [R.visit_zero]
    have hh := ((h.slow k).mono_left hg).add (hw.snd_nhds.apply_nhds k)
    refine hh.congr' ?_
    filter_upwards [(h.align k).filter_mono hg] with n hn
    rw [Nat.cast_zero, add_zero, ← hn, S.at_start]
    rfl
  | succ j ih =>
    have hz := hw.fst_nhds.apply_nhds (R.blocks.start k + j)
    have hp := (h.next hR hx hs hg (R.blocks.start k + j) (hz.prodMk_nhds ih)).snd_nhds
    rw [R.visit_succ, Nat.cast_succ]
    simpa only [add_assoc, point, hit, window, traces] using hp

theorem point_limit [g.NeBot] (hg : g ≤ l)
    (hw : Tendsto (window x ρ σ) g (𝓝 (traces y))) (i : ℤ) :
    Tendsto (fun n => S.point ε x (ρ n + i)) g (𝓝 (R.point ε y i)) := by
  have hv := h.visit_limit hR hx hs hg hw (R.blocks.block i) (R.blocks.offset i)
  rw [R.blocks.at_offset] at hv
  exact (hw.fst_nhds.apply_nhds i).prodMk_nhds hv

/-- All full window limits satisfy both equations of the repeated code. -/
theorem solves [g.NeBot] (hg : g ≤ l)
    (hw : Tendsto (window x ρ σ) g (𝓝 (traces y))) : R.Solves ε y := by
  apply (R.solves_iff_hit ε y).mpr
  intro i
  have hp := h.point_limit hR hx hs hg hw
  exact tendsto_nhds_unique (hp (i + 1)) (h.next hR hx hs hg i (hp i))


omit h hR hx hs in
private theorem compact_paths {W : Type*} [NormedAddCommGroup W] [ProperSpace W] (r : ℝ) :
    IsCompact {f : ℤ → W | ∀ i, ‖f i‖ ≤ r} := by
  simpa only [Metric.mem_closedBall, dist_zero_right] using
    (isCompact_pi_infinite (X := fun _ : ℤ => W) (s := fun _ => Metric.closedBall 0 r)
      (fun _ => isCompact_closedBall _ _))

section Compactness

variable [ProperSpace Z] [ProperSpace V]

/-- Compactness is used for the two sequences separately. The closed
bounds survive in the limit without changing the common ball constant. -/
theorem retained
    (hu : ∃! z, Box ε M z ∧ R.Solves ε z)
    (hy : Box ε M y) (hr : R.Solves ε y) :
    Tendsto (window x ρ σ) l (𝓝 (traces y)) := by
  have hc := (compact_paths (W := Z) (M * ε ^ 2)).prod (compact_paths (W := V) (M * ε))
  apply hc.tendsto_nhds_of_unique_mapClusterPt
  · exact Eventually.of_forall fun n =>
      ⟨fun i => (x.1.norm_coe_le_norm (ρ n + i)).trans hx.1,
        fun k => (x.2.norm_coe_le_norm (σ n + k)).trans hx.2⟩
  rintro ⟨a,b⟩ ⟨ha,hb⟩ hc'
  obtain ⟨u,hul,ht⟩ := mapClusterPt_iff_ultrafilter.mp hc'
  let z : Pair Z V := (ofNormedAddCommGroupDiscrete a _ ha, ofNormedAddCommGroupDiscrete b _ hb)
  have hz : Box ε M z :=
    ⟨norm_le_of_nonempty.mpr ha, norm_le_of_nonempty.mpr hb⟩
  have he : R.Solves ε z := h.solves hR hx hs hul ht
  exact congrArg traces (hu.unique ⟨hz, he⟩ ⟨hy,hr⟩)

/-- Convergence at every fixed elementary offset, including the
intermediate hits of long words. -/
theorem converges [l.NeBot]
    (hu : ∃! z, Box ε M z ∧ R.Solves ε z)
    (hy : Box ε M y) (hr : R.Solves ε y) (i : ℤ) :
    Tendsto (fun n => S.point ε x (ρ n + i)) l (𝓝 (R.point ε y i)) :=
  h.point_limit hR hx hs le_rfl (h.retained hR hx hs hu hy hr) i

end Compactness


/-- Translations of the input and output origins contribute no terms
to the differential. -/
theorem jacobian_limit [ProperSpace Z] [ProperSpace V] [l.NeBot]
    {C' L' H' T' : ℝ} (hS : S.LocalBounds ε M C' L' H' T')
    (hu : ∃! z, Box ε M z ∧ R.Solves ε z)
    (hy : Box ε M y) (hr : R.Solves ε y) (i : ℤ)
    (hc : ContDiffAt ℝ 1 (R.hit ε i) (R.point ε y i)) :
    Tendsto (fun n => S.jacobian ε x (ρ n + i)) l (𝓝 (R.jacobian ε y i)) := by
  have ht := (h.converges hR hx hs hu hy hr i).add (h.localize i)
  rw [add_zero] at ht
  rw [← (hR.jacobian_spec hy i).fderiv]
  apply ((hc.continuousAt_fderiv one_ne_zero).tendsto.comp ht).congr'
  filter_upwards [h.agree i] with n hn
  have he : (fun p => S.hit ε (ρ n + i) p + d n (i + 1)) =ᶠ[𝓝 (S.point ε x (ρ n + i))]
      (fun p => R.hit ε i (p + d n i)) := hn
  have hd := he.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_add_const, fderiv_comp_add_right, (hS.jacobian_spec hx _).fderiv] at hd
  exact hd.symm

end Tail

/-- A single common table of physical hit maps generates the
recentring relation at all coincident labels. -/
def Centered {I : Type*} (S : System Z V) (ε : ℝ) (a : ℤ → Z)
    (c : ℤ → I) (F : I → Z × V → Z × V) : Prop :=
  ∀ i p, S.hit ε i p + (a (i+1), (0:V)) = F (c i) (p + (a i, (0:V)))

theorem Tail.of_centered {I : Type*} {a b : ℤ → Z} {c e : ℤ → I} {F : I → Z × V → Z × V}
    (ha : Centered S ε a c F) (hb : Centered R ε b e F)
    (hstart : ∀ k, ∀ᶠ n in l, S.blocks.start (σ n + k) = ρ n + R.blocks.start k)
    (hp : ∀ k, Tendsto (fun n => S.p (σ n + k)) l (𝓝 (R.p k)))
    (ht : ∀ i, Tendsto (fun n => a (ρ n + i)) l (𝓝 (b i)))
    (he : ∀ i, ∀ᶠ n in l, c (ρ n + i) = e i) :
    Tail S R ε x l ρ σ (fun n i => (a (ρ n + i) - b i, 0)) where
  align := hstart
  slow := hp
  localize i := by
    have hδ := (ht i).sub (tendsto_const_nhds (x := b i))
    rw [sub_self] at hδ
    exact hδ.prodMk_nhds tendsto_const_nhds
  agree i := by
    filter_upwards [he i] with n hn
    refine Eventually.of_forall fun p => ?_
    have h := ha (ρ n + i) p
    rw [hn] at h
    have h' := hb i (p + (a (ρ n + i) - b i, 0))
    rw [add_assoc p, show ((a (ρ n + i) - b i, (0:V)) + (b i, 0)) =
      (a (ρ n + i),0) by simp, ← h] at h'
    rw [← add_assoc (ρ n), show (a (ρ n + i + 1) - b (i + 1), (0:V)) =
      (a (ρ n + i + 1), 0) - (b (i + 1), (0:V)) by simp,
      ← add_sub_assoc, ← h', add_sub_cancel_right]

end Kirchhoff.Slow.Matching.System
