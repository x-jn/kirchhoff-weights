module

public import Damping.TerminalFamilyStrong
public import Damping.TerminalFamilyMultiplier
public import Damping.LocalConverse

@[expose] public section

/-!
# Maximality for the Dirichlet wave and the graph equation

Initial data of competing strong waves may agree only in real L².
The graph formulation uses the original numbering with a zero slot.
-/

noncomputable section
namespace Damping.Terminal

open Kirchhoff Kirchhoff.Cascade Kirchhoff.Unified.Stage Damping.String Set MeasureTheory Filter

theorem sineCoefficient_congr {f z : ℝ → ℝ} (he : f =ᵐ[stringMeasure] z) :
    sineCoefficient f = sineCoefficient z := by
  funext n
  exact integral_congr_ae (he.mono fun x h => congrArg (· * basis n x) h)

private theorem ae_of_power {f z : ℝ → ℝ} {P Q : ℝ → Dirichlet.H}
    (hp : Dirichlet.PowerFamily f P) (hq : Dirichlet.PowerFamily z Q)
    (he : sineCoefficient f = sineCoefficient z) : f =ᵐ[stringMeasure] z := by
  rw [StrongWave.coordinates_of_power hp,StrongWave.coordinates_of_power hq] at he
  have he' : P 0 = Q 0 := Friction.sineCoord.injective (lp.ext he)
  exact hp.1.symm.trans (he' ▸ hq.1 : ⇑(P 0) =ᵐ[stringMeasure] z)

namespace FamilySolution

variable {a L R A μ C T T' c : ℝ} {ω : Label → ℕ} {H : ℕ → ℝ}
    {g : ℝ → ℝ} {u z : ℝ → ℝ → ℝ} {U V W D : OperatorPath}
    (h : FamilySolution ω R a L A μ C H g T c u)

include h

theorem strong_agree (hg : ∀ n : ℕ, 0 ≤ g n)
    (hw : StrongWave g z T' U V W D)
    (hx : z 0 =ᵐ[stringMeasure] u 0) (hy : velocity z 0 =ᵐ[stringMeasure] velocity u 0)
    {t : ℝ} (ht : t ∈ Ico 0 T ∩ Ico 0 T') :
    z t =ᵐ[stringMeasure] u t ∧ velocity z t =ᵐ[stringMeasure] velocity u t := by
  have hs := hw.solves (ht.2.1.trans_lt ht.2.2)
  rw [sineCoefficient_congr hx,sineCoefficient_congr hy] at hs
  obtain ⟨hx',hy'⟩ := h.agree hg ordConnected_Ico hs ht
  obtain ⟨hx'',hy''⟩ := hw.fourier ht.2
  obtain ⟨P,Q,_,_,hp,_⟩ := h.operator
  exact ⟨ae_of_power (hw.powers _ ht.2).1 (hp.powers _ ht.1).1 (hx''.trans hx'.symm),
    ae_of_power (hw.powers _ ht.2).2.1 (hp.powers _ ht.1).2.1 (hy''.trans hy'.symm)⟩

theorem no_strong_extension (hg : ∀ n : ℕ, 0 ≤ g n) (hT : T < T')
    (hx : z 0 =ᵐ[stringMeasure] u 0) (hy : velocity z 0 =ᵐ[stringMeasure] velocity u 0) :
    ¬ StrongWave g z T' U V W D := by
  intro hw
  have hs := hw.solves (h.physical.time_pos.trans hT)
  rw [sineCoefficient_congr hx,sineCoefficient_congr hy] at hs
  exact h.no_extension hg ordConnected_Ico ⟨h.physical.time_pos.le,hT⟩ ⟨_,_,hs⟩

theorem no_graph_extension (hg : ∀ n : ℕ, 0 ≤ g n)
    {J : Set ℝ} (hJ : J.OrdConnected) (hJ' : J ⊆ Ici 0) (ht : T ∈ J) :
    ¬ ∃ x y, Local.IsGraphSolution Measure.count (fun n : ℕ => (n : ℝ))
      (fun n : ℕ => g n) (fun r => 1+r) J 0
      (sineCoefficient (u 0)) (sineCoefficient (velocity u 0)) x y := by
  rintro ⟨x,y,hg'⟩
  obtain ⟨X,Y,hs,_⟩ := hg'.spectral hJ hJ' Nat.cast_nonneg (measurable_of_countable _)
    hg (measurable_of_countable _) Friction.string_lipschitz.continuous.continuousOn
  exact h.no_extension hg hJ ht
    ⟨X,Y,sineCoefficient_zero _,sineCoefficient_zero _,hs⟩

/-- The graph equation has exactly the same Fourier paths up to time T. -/
theorem graph {θ : ℝ} {M S B : ℝ → ℕ → ℝ}
    (w : WaitFamily a A θ g M S B) (hA : 0 < A) :
    Local.IsGraphSolution Measure.count (fun n : ℕ => (n : ℝ))
      (fun n : ℕ => g n) (fun r => 1+r) (Ico 0 T) 0
      (sineCoefficient (u 0)) (sineCoefficient (velocity u 0))
      (fun t => sineCoefficient (u t)) (fun t => sineCoefficient (velocity u t)) := by
  obtain ⟨G,_,hg⟩ := w.linear_growth hA
  obtain ⟨X,Y,hXY,hs,_⟩ := h.modal
  apply (hs.2.2.graph ordConnected_Ico Nat.cast_nonneg (measurable_of_countable _)
    (fun n => (hg n (Nat.cast_nonneg _)).1) (measurable_of_countable _)
    (fun n => (hg n (Nat.cast_nonneg _)).2)
    Friction.string_lipschitz.continuous.continuousOn).congr
  exact fun _ ht => ⟨EventuallyEq.of_eq (hXY _ ht).1.symm,EventuallyEq.of_eq (hXY _ ht).2.symm⟩

end FamilySolution
end Damping.Terminal
