module

public import Unified.CutUniform
public import Unified.SelectPhysical
public import Damping.TransferTime

@[expose] public section

/-!
# All continued visits and all displaced rates

The period bound only uses the four compact sets of visits.
The approximation of the physical rates uses a single displacement
allowance on the original frequency scale.
-/

noncomputable section
namespace Damping.Sparse

open Kirchhoff.Cascade Kirchhoff.Cascade.Factors Kirchhoff.Cascade.MarkTemplates
open Kirchhoff.Weights.CutReference (MovingMarks Four Room rates)
open Kirchhoff.Weights.Old
open Kirchhoff.Unified.Select (physicalRates active_error actualQuad rates_eq)
open Kirchhoff.Unified.Stage (Schedule)
open Damping.Waits Filter Metric

variable {a f g β E δ D J L R : ℝ} {V : Set Key} {B : Fin 4 → Return}
    {v : Key → MarkTemplates.Pair} {d₀ : Key → ℝ}
    {n : MovingMarks β E B V v d₀} {P : CutAssembly.System a f g β E v d₀}
    {X : Four n P} {p : ℕ} [NeZero p] {b : Values p}
    {ω : Label → ℝ} {U S H : ℕ → ℝ}

def VisitCap (X : Four n P) (δ N : ℝ) : Prop :=
  ∀ d, ∀ u ∈ inputs a f g β E d δ, ∀ i, Period.Valid N (visitPeriod X d u i)

theorem visit_caps (h : Room X δ D) : ∀ᶠ N : ℝ in atTop, VisitCap X δ N := by
  have boxes (d : Fin 4) (j : Fin 3) :
      ∀ᶠ N : ℝ in atTop, UniformPeriod (cutPeriod (P d).b j)
        (Kirchhoff.Unified.CutPeriod.nodes X d δ j) N := by
    obtain ⟨hs,hi,hp⟩ := Kirchhoff.Unified.CutPeriod.nodes_valid h d j
    exact uniform_period hs (fun _ hu => smooth_cut (hi hu))
      (fun z hz => positive_cut (hi hz) (hp z hz))
  filter_upwards [eventually_all.mpr (fun d => eventually_all.mpr (boxes d))] with N hN d u hu i
  exact (hN d (Cut.tag i)).valid _ (visit_mem hu rfl)

theorem displaced_rates (hw : Schedule a R U S H) (hJ : 0 ≤ J)
    (ho : ∀ i, |ω i - R * Ω a f g b i| ≤ J) (M : ℕ) :
    dist (physicalRates ω R a M)
      (rates a f g (Fin.ofNat 4 M) (Profile.factors b (M/4))) ≤ J * err U R a (M/4) := by
  have he := congrArg Prod.snd (Profile.edge_eq hw.apos f g b M)
  have hz : (show CutAssembly.Rates (Fin.ofNat 4 M) from active (edgeData a f g b M)) =
      rates a f g (Fin.ofNat 4 M) (Profile.factors b (M/4)) :=
    congrArg (fun u => (show CutAssembly.Rates (Fin.ofNat 4 M) from
      active (Fin.ofNat 4 M,u))) he
  rw [dist_eq_norm,← hz]
  refine (active_error hw.rpos hw.apos ho M).trans ?_
  rw [err,← mul_div_assoc]
  exact div_le_div_of_nonneg_right (le_mul_of_one_le_right hJ (hw.one _))
    (freq_pos hw.rpos hw.apos _).le

theorem displaced_input (hw : Schedule a R U S H) (hf : 0 < f) (hfg : f < g)
    {M : ℕ} (hz : actualQuad a f g ω R M ∈ closedBall 1 δ)
    {u : ℝ × ℝ} (hu : u ∈ closedBall (β,E) δ) :
    (u,physicalRates ω R a M) ∈ inputs a f g β E (Fin.ofNat 4 M) δ := by
  rw [rates_eq hw.apos hf hfg hw.rpos]
  exact ⟨(u,_),⟨hu,hz⟩,rfl⟩

end Damping.Sparse
