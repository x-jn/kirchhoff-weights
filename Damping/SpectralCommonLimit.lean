module

public import Damping.SpectralCommonThreshold
public import Weights.BoundaryRegularModelGraphNorm

@[expose] public section

/-!
# Terminal statements in the original operator domains

Neither the absence of a strong trace nor the full left limit depends
on how a trajectory is lifted away from its time interval.
-/

noncomputable section
namespace Damping.Spectral.CommonOutcome

open MeasureTheory Set Filter
open Kirchhoff.Weights
open scoped Topology

universe u
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {A : H →ₗ.[ℝ] H} {γ φ : ℝ → ℝ} {hA : IsSelfAdjoint A} {hn : Nonnegative A}
    {T ε q : ℝ} {P Q L D : ℝ → H}

variable (h : CommonOutcome hA hn γ φ ε T P Q L D)
include h

theorem no_graph_limit
    {X : ℝ → powerGraph hA (nonnegative_iff.mp hn) (show (0:ℝ) ≤ 1/2 by norm_num)}
    (hX : EqOn (fun t => (X t).val.fst) P (Ico 0 T)) :
    ∀ x v, ¬ Tendsto (fun t => (X t,Q t)) (𝓝[<] T) (𝓝 (x,v)) := by
  intro x v ht
  let F := (WithLp.sndL 2 ℝ H H).comp
    (powerGraph hA (nonnegative_iff.mp hn) (show (0:ℝ) ≤ 1/2 by norm_num)).subtypeL
  refine h.noTrace (F x) v ⟨((F.continuous.tendsto x).comp ht.fst_nhds).congr' ?_,ht.snd_nhds⟩
  filter_upwards [Ico_mem_nhdsLT h.intrinsic.1] with t h'
  have hz := (mem_powerGraph (show (0:ℝ) ≤ 1/2 by norm_num) _).mp (X t).property
  have he : (X t).val.fst = P t := hX h'
  rw [he] at hz
  exact hz.unique (h.strain t h')

theorem graph_divergence (hq : 0 < q)
    {X : ℝ → powerGraph hA (nonnegative_iff.mp hn)
      (show (0:ℝ) ≤ 1/2+q by positivity)}
    {V : ℝ → powerGraph hA (nonnegative_iff.mp hn) hq.le}
    (hX : EqOn (fun t => (X t).val.fst) P (Ico 0 T))
    (hV : EqOn (fun t => (V t).val.fst) Q (Ico 0 T)) :
    Tendsto (fun t => ‖X t‖^2 + ‖V t‖^2) (𝓝[<] T) atTop := by
  obtain ⟨hT,_,_,_,_,_,_,_,_,_,hb⟩ := h.intrinsic
  obtain ⟨Y,W,hw,hl⟩ := hb.2 q hq
  apply tendsto_atTop.2
  intro b
  filter_upwards [Ico_mem_nhdsLT hT,(tendsto_atTop.1 hl b)] with t ht h'
  have hx := (mem_powerGraph (show (0:ℝ) ≤ 1/2+q by positivity) _).mp (X t).property
  have hv := (mem_powerGraph hq.le _).mp (V t).property
  have he : (X t).val.fst = P t := hX ht
  have hf : (V t).val.fst = Q t := hV ht
  rw [he] at hx
  rw [hf] at hv
  rw [powerGraph_norm_sq _ (X t),powerGraph_norm_sq _ (V t),
    hx.unique (hw t ht).1,hv.unique (hw t ht).2]
  exact h'.trans (add_le_add (le_add_of_nonneg_left (sq_nonneg _))
    (le_add_of_nonneg_left (sq_nonneg _)))

end Damping.Spectral.CommonOutcome
