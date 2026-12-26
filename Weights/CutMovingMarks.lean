module

public import Kirchhoff.Slow.MarkedItinerary
public import Kirchhoff.Cascade.CutAssembly

@[expose] public section

/-!
# The four marked returns with varying stiffness and energy

Use the same nondegenerate return branch at each marked frequency pair.
A chart is indexed by the original key of the mark. At a shared key the
two incident edges then use a single chart, including for perturbations
of the energy and the constant term. Uniqueness on the return patch
identifies the entire original fixed-energy germ.
-/

noncomputable section

namespace Kirchhoff.Weights

open Filter Set Modal Modal.Mark Cascade Cascade.MarkTemplates
open scoped ContDiff Topology

namespace CutReference

/-- The original two-dimensional return, including its time window and
its physical representative on the energy section. -/
structure MarkAt (B : Return) (p : Settings (Fin 2)) (z : Pair) (t : ℝ) : Prop where
  positive : 0 < t
  section_mem : z ∈ sectionSet p.1.1 p.1.2 0
  periodic : flow p.1.1 p.2 z t = z
  source : (p,read 0 z) ∈ B.source
  time : B.time (p,read 0 z) = t
  fixed : B.map (p,read 0 z) = read 0 z
  invertible : (B.sectionDerivative (p,read 0 z)).IsInvertible

/-- A local continuation indexed by the original key, shared verbatim
between incident edges. -/
structure MovingMarks (β E : ℝ) (B : Fin 4 → Return) (V : Set Key)
    (y : Key → Pair) (T : Key → ℝ) where
  state : Key → Settings (Fin 2) → Pair
  period : Key → Settings (Fin 2) → ℝ
  local_return : ∀ k ∈ V, ∀ᶠ p in 𝓝 ((β,E),k.2),
    ContDiffAt ℝ ∞ (state k) p ∧ ContDiffAt ℝ ∞ (period k) p ∧
    MarkAt (B k.1) p (state k p) (period k p)
  agree : ∀ k ∈ V, ∀ᶠ h in 𝓝 k.2,
    state k ((β,E),h) = y (k.1,h) ∧ period k ((β,E),h) = T (k.1,h)

variable {β E : ℝ} {B : Fin 4 → Return} {V : Set Key}
    {y : Key → Pair} {T : Key → ℝ}

private theorem mark_chart (ho : IsOpen V) (hy : ContinuousOn y V)
    (hm : ∀ k ∈ V, MarkAt (B k.1) ((β,E),k.2) (y k) (T k))
    (k : Key) (hk : k ∈ V) :
    ∃ (Y : Settings (Fin 2) → Pair) (D : Settings (Fin 2) → ℝ),
      (∀ᶠ p in 𝓝 ((β,E),k.2), ContDiffAt ℝ ∞ Y p ∧ ContDiffAt ℝ ∞ D p ∧
        MarkAt (B k.1) p (Y p) (D p)) ∧
      ∀ᶠ h in 𝓝 k.2, Y ((β,E),h) = y (k.1,h) ∧ D ((β,E),h) = T (k.1,h) := by
  let s := ((β,E),k.2)
  let p : MarkTemplates.Point := (s,read 0 (y k))
  have h := hm k hk
  have hker : ∀ u, fderiv ℝ ((B k.1).flight p.1) p.2 u = u → u = 0 := by
    intro u hu
    apply h.invertible.injective
    rw [map_zero,(B k.1).sectionDerivative_apply h.source]
    exact sub_eq_zero.mpr hu
  obtain ⟨F,hs,hz,he⟩ := Branch.exists_family h.source h.fixed hker
  let c (a : Settings (Fin 2)) : MarkTemplates.Point := (a,F.point a)
  let D := fun a => (B k.1).time (c a)
  have ht : 0 < D s := by
    have hc : c s = p := Prod.ext rfl he
    rw [show D s = (B k.1).time p from congrArg _ hc]
    exact h.time.symm ▸ h.positive
  refine ⟨start ∘ c,D,?_,?_⟩
  · filter_upwards [F.open_base.mem_nhds hs,
      (F.contDiffAt_period hs).continuousAt.eventually (lt_mem_nhds ht)] with a ha hpos
    have hq := F.source ha
    have hv := (B k.1).valid hq
    have hc : ContDiffAt ℝ ∞ c a := contDiffAt_id.prodMk (F.contDiffAt_point ha)
    refine ⟨(contDiffAt_start hv).comp a hc, F.contDiffAt_period ha, hpos, lift_mem_section hv,
      F.periodic ha, ?_, ?_, ?_, ?_⟩
    all_goals simp only [Function.comp_apply, start, read_lift]
    · exact hq
    · rfl
    · exact F.fixed ha
    · exact F.invertible _ ha _ (F.point_mem _ ha)
  · have hj : Tendsto (fun h => (k.1,h)) (𝓝 k.2) (𝓝 k) :=
      tendsto_const_nhds.prodMk_nhds tendsto_id
    have ha : Tendsto (fun h => ((β,E),h)) (𝓝 k.2) (𝓝 s) :=
      tendsto_const_nhds.prodMk_nhds tendsto_id
    have hr := ((contDiff_read (0 : Fin 2) 1).continuous.tendsto (y k)).comp
      ((hy.continuousAt (ho.mem_nhds hk)).tendsto.comp hj)
    filter_upwards [hj.eventually (ho.mem_nhds hk), ha.eventually (F.open_base.mem_nhds hs),
      hr.eventually (F.open_patch.mem_nhds hz)] with h hh hs' hp
    have hh' := hm (k.1,h) hh
    have hid : F.point ((β,E),h) = read 0 (y (k.1,h)) :=
      (F.unique _ hs' _ hp).mp hh'.fixed
    simp only [Function.comp_apply, D, c, hid]
    exact ⟨lift_read hh'.section_mem, hh'.time⟩

/-- Continue every admissible key, with no choice of an arbitrary phase
or of a shorter period. -/
theorem moving_marks (ho : IsOpen V) (hy : ContinuousOn y V)
    (hm : ∀ k ∈ V, MarkAt (B k.1) ((β,E),k.2) (y k) (T k)) :
    Nonempty (MovingMarks β E B V y T) := by
  classical
  choose Y D hx hd using fun k hk => mark_chart ho hy hm k hk
  refine ⟨⟨fun k => if hk : k ∈ V then Y k hk else 0,
    fun k => if hk : k ∈ V then D k hk else 0, ?_, ?_⟩⟩
  · intro k hk
    simpa only [dite_eq_left hk] using hx k hk
  · intro k hk
    simpa only [dite_eq_left hk] using hd k hk

open Slow Slow.Chain Slow.Chain.Pattern Certificate.Symbolic

/-- The verified symbolic chain supplies the nondegenerate branches used
in the moving charts. -/
theorem moving_chain {w : AllRows} {ε : ℝ} {x : Fin 4 → ℤ → Hyperbolic.Plane}
    (M : Marks w ε x) :
    Nonempty (MovingMarks (1/2000) (1001/2000) M.B M.V M.y M.T) := by
  apply moving_marks M.isOpen M.continuous
  intro k hk
  obtain ⟨hs,ht,hf,hi⟩ := M.branch k hk
  exact ⟨M.pos k hk,M.section_mem k hk,M.returns k hk,hs,ht,hf,hi⟩

end CutReference
end Kirchhoff.Weights
