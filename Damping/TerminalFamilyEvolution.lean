module

public import Damping.TerminalFamilyModel
public import Damping.TerminalFamilyStrong
public import Damping.TerminalFamilyShift
public import Damping.UniquenessEvolution
public import Damping.SpectralEquation

@[expose] public section

/-!
# The strong Dirichlet wave in the onto sine representation

All powers, derivatives, and the two terminal obstructions refer to
the original paths in L². The no-trace conclusion is expressed using
just the differentiated displacement and the velocity.
-/

noncomputable section
namespace Damping.String.StrongWave

open Kirchhoff MeasureTheory Set Filter Damping.Terminal
open scoped Topology

variable {g : ℝ → ℝ} {u : ℝ → ℝ → ℝ} {U V W D : OperatorPath} {T : ℝ}
    (h : StrongWave g u T U V W D)

theorem transformed (P : OperatorPath) (t : ℝ) (n : ℕ) :
    sineModel (P t 0) n = positiveModes (coordinates P) t n :=
  (sineModel_apply _ _).trans (Friction.sineCoord_succ _ _).symm

include h

theorem evolution (hT : 0 < T) :
    Spectral.Evolution sineModel freq (g ∘ freq) (fun r => 1+r) (Ico 0 T)
      (U 0 0) (V 0 0) (fun t => U t 0) (fun t => V t 0) := by
  have hs := h.solves hT
  obtain ⟨hx,hy⟩ := h.fourier (left_mem_Ico.mpr hT)
  rw [hx,hy] at hs
  exact SpectralTail.evolution_of_coordinates (u := positiveModes (coordinates U))
    (v := positiveModes (coordinates V)) sineModel_represents hs.positive
    (fun t _ => Measure.ae_count_iff.mpr fun n =>
      ⟨transformed U t n,transformed V t n⟩) ordConnected_Ico

theorem classical_sine (hT : 0 < T) :
    Spectral.SmoothEvolution (Friction.powerOperator 1) sineModel freq (g ∘ freq) T
      (fun t => U t 0) (fun t => V t 0) := by
  apply (h.evolution hT).smooth_equations sineModel_represents
  · exact ⟨(h.smooth 0 le_rfl).1,fun q hq => ⟨fun t => U t q,(h.smooth q hq).1,
      fun t ht => sineModel_power.mpr ((h.powers t ht).1.2 q hq)⟩⟩
  · exact ⟨(h.smooth 0 le_rfl).2.1,fun q hq => ⟨fun t => V t q,(h.smooth q hq).2.1,
      fun t ht => sineModel_power.mpr ((h.powers t ht).2.1.2 q hq)⟩⟩

theorem graph_trace (hT : 0 < T) {p q : Dirichlet.H}
    (hp : Tendsto (fun t => U t (1/2)) (𝓝[<] T) (𝓝 p))
    (hq : Tendsto (fun t => V t 0) (𝓝[<] T) (𝓝 q)) : Dirichlet.HasGraphTrace T U V := by
  have hn : (0 : ℝ) ≤ 1/2 := by norm_num
  obtain ⟨x,hx,_⟩ := Dirichlet.diagonal_onto sineBasis hn p
  have hz : Tendsto (fun t => U t 0) (𝓝[<] T) (𝓝 x) := by
    rw [tendsto_iff_dist_tendsto_zero]
    apply squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) _
      (tendsto_iff_dist_tendsto_zero.mp hp)
    filter_upwards [Ico_mem_nhdsLT hT] with t ht
    rw [dist_eq_norm,dist_eq_norm]
    exact (((h.powers _ ht).1.2 _ hn).sub hx).norm_le hn
  exact ⟨x,p,q,hx,(hz.prodMk_nhds hp).prodMk_nhds hq⟩

theorem blowup (hT : 0 < T) (hno : ¬ Dirichlet.HasGraphTrace T U V)
    (hdiv : ∀ b : ℝ, 0 < b →
      Tendsto (fun t => ‖U t (1/2+b)‖^2 + ‖V t b‖^2) (𝓝[<] T) atTop) :
    SpectralTail.OperatorBlowup sineModel freq T (fun t => U t 0) (fun t => V t 0) := by
  refine ⟨hT,⟨fun t => U t (1/2),?_,fun _ _ hz => hno (h.graph_trace hT hz.1 hz.2)⟩,
    fun b hb => ⟨fun t => U t (1/2+b),fun t => V t b,?_,hdiv b hb⟩⟩
  · intro t ht
    simpa only [show (2:ℝ) * (1/2) = 1 by norm_num,Real.rpow_one] using
      sineModel_power.mpr ((h.powers t ht).1.2 (1/2) (by norm_num))
  · intro t ht
    exact ⟨sineModel_power.mpr ((h.powers t ht).1.2 _ (by positivity)),
      sineModel_power.mpr ((h.powers t ht).2.1.2 _ hb.le)⟩

end Damping.String.StrongWave
