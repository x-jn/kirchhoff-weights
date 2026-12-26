module

public import Weights.GlobalLimitDefectClassical
public import Weights.GlobalLimitDefectNodes

@[expose] public section

/-!
# Recovering the full terminal conclusion from a sequence of packets

Only the quadratic mass of the packet is sampled. No divergence of a
higher norm along a subsequence is taken as a substitute for escape.
-/

noncomputable section
namespace Kirchhoff.Weights

open Filter Set
open scoped Topology

variable {u : ℝ → ℝ → ℝ} {f g φ : ℝ → ℝ} {T c d : ℝ}

namespace ClassicalModes

theorem upgrade (hu : SmoothSolution u T f g) (hT : 0 < T)
    (hf : Defect.Frequent (𝓝[<] T) (displaced u) (speed u) c)
    (hd : (1+doubledEnergy u 0)*d < c) :
    Escape.Escapes (𝓝[<] T) (displaced u) (speed u) d := by
  obtain ⟨a,b,hx,hv⟩ := endpoint hu hT
  refine hf.upgrade ?_ (energy_limit hu hT) hx hv hd
  filter_upwards [Ico_mem_nhdsLT hT] with t ht
  exact finite hu ht

theorem noTrace_iff_frequent (hu : SmoothSolution u T f g) (hT : 0 < T) :
    NoStrongTrace u T ↔ ∃ c > 0, Defect.Frequent (𝓝[<] T) (displaced u) (speed u) c := by
  constructor
  · intro hn
    obtain ⟨c,hc,he⟩ := (noTrace_iff_escape hu hT).mp hn
    exact ⟨c,hc,fun R => (he R).frequently⟩
  · rintro ⟨c,hc,hf⟩
    obtain ⟨a,b,hx,hv⟩ := endpoint hu hT
    have hs : ∀ᶠ t in 𝓝[<] T, Defect.Finite (displaced u t) (speed u t) := by
      filter_upwards [Ico_mem_nhdsLT hT] with t ht
      exact finite hu ht
    have hE := energy_limit hu hT
    have ha := (Defect.lower_semicontinuity hs hE hx hv).1
    exact (noTrace_iff_defect hu hT).mpr ⟨a,b,hx,hv,ha,
      (lt_add_of_pos_right _ hc).trans_le (hf.loss hs ha hE hx hv)⟩

theorem noTrace_of_nodes (hu : SmoothSolution u T f g) (hT : 0 < T)
    {ι : Type*} {l : Filter ι} [l.NeBot] {τ R : ι → ℝ} (hτ : Tendsto τ l (𝓝[<] T))
    (hR : Tendsto R l atTop) (hc : 0 < c)
    (hp : ∀ᶠ j in l, ∃ F : Finset ℕ, (∀ n ∈ F, R j ≤ freq n) ∧
      c ≤ ∑ n ∈ F, ((freq n * coeff (u (τ j)) n)^2 + coeff (velocity u (τ j)) n ^ 2)) :
    NoStrongTrace u T := by
  refine (noTrace_iff_frequent hu hT).mpr ⟨c,hc,Defect.Frequent.of_subsequence hτ ?_⟩
  exact Escape.Escapes.of_moving hR hp

end ClassicalModes

theorem breakdown_of_nodes (hw : IsWeight φ) (hd : AllData φ f g)
    (hu : SmoothSolution u T f g) (hT : 0 < T)
    {ι : Type*} {l : Filter ι} [l.NeBot] {τ R : ι → ℝ} (hτ : Tendsto τ l (𝓝[<] T))
    (hR : Tendsto R l atTop) (hc : 0 < c)
    (hp : ∀ᶠ j in l, ∃ F : Finset ℕ, (∀ n ∈ F, R j ≤ freq n) ∧
      c ≤ ∑ n ∈ F, ((freq n * coeff (u (τ j)) n)^2 + coeff (velocity u (τ j)) n ^ 2)) :
    Breakdown φ :=
  (breakdown_iff_noStrongTrace hw).mpr
    ⟨T,f,g,u,hT,hd,hu,ClassicalModes.noTrace_of_nodes hu hT hτ hR hc hp⟩

end Kirchhoff.Weights

