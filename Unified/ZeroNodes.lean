module

public import Unified.ZeroCriterion
public import Weights.GlobalLimitDefectNodes

@[expose] public section

/-!
# A sampled sufficient condition for the full damped singularity

A lower bound on the quadratic energy of packets whose frequencies go
to infinity suffices at any cofinal family of times approaching T from
the left. The conclusion concerns the entire left neighbourhood, with
the same spectral and physical solutions.
-/

noncomputable section
namespace Kirchhoff.Threshold.StringEndpoint

open Weights Set Filter MeasureTheory
open Damping.String (Solves positiveModes wave PhysicalSingularity SmoothRealization
  Blowup AllWeights damping_bound_of_regular)
open scoped Topology

variable {φ γ : ℝ → ℝ} {T G c d : ℝ} {p q : ℕ → ℝ} {u v : ℝ → ℕ → ℝ}

theorem upgrade (hs : Solves γ (Ico 0 T) p q u v)
    (ha : RapidOn T (positiveModes u)) (hb : RapidOn T (positiveModes v))
    (hG : 0 ≤ G) (hg : ∀ n, |γ (freq n)| ≤ G * freq n)
    (hγ : ∀ n, 0 ≤ γ (freq n))
    (hf : Defect.Frequent (𝓝[<] T) (position u) (positiveModes v) c)
    (hd : (1+remaining γ T u)*d < c) :
    Escape.Escapes (𝓝[<] T) (position u) (positiveModes v) d := by
  obtain ⟨a,b,hx,hv⟩ := limits hs ha hb hG hg hγ
  refine hf.upgrade ?_ (balance hs ha hb hG hg hγ).2 hx hv hd
  filter_upwards [Ico_mem_nhdsLT hs.2.2.start.2] with t ht
  exact finite ha hb ht

theorem noTrace_iff_frequent (hs : Solves γ (Ico 0 T) p q u v)
    (ha : RapidOn T (positiveModes u)) (hb : RapidOn T (positiveModes v))
    (hG : 0 ≤ G) (hg : ∀ n, |γ (freq n)| ≤ G * freq n)
    (hγ : ∀ n, 0 ≤ γ (freq n)) :
    NoStrongTrace (wave u) T ↔
      ∃ c > 0, Defect.Frequent (𝓝[<] T) (position u) (positiveModes v) c := by
  constructor
  · intro hn
    obtain ⟨c,hc,he⟩ := (noTrace_iff_escape hs ha hb hG hg hγ).mp hn
    exact ⟨c,hc,fun R => (he R).frequently⟩
  · rintro ⟨c,hc,hf⟩
    obtain ⟨a,b,hx,hv⟩ := limits hs ha hb hG hg hγ
    have hm : ∀ᶠ t in 𝓝[<] T, Defect.Finite (position u t) (positiveModes v t) := by
      filter_upwards [Ico_mem_nhdsLT hs.2.2.start.2] with t ht
      exact finite ha hb ht
    obtain ⟨hi,hE⟩ := balance hs ha hb hG hg hγ
    have hf' := (Defect.lower_semicontinuity hm hE hx hv).1
    refine (noTrace_iff_defect hs ha hb hG hg hγ).mpr ⟨hi,a,b,hx,hv,hf',lt_sub_iff_add_lt.mp ?_⟩
    exact (lt_add_of_pos_right _ hc).trans_le (hf.loss hm hf' hE hx hv)

theorem terminal_of_nodes (hγ : Damping.RegularDamping γ) (hw : IsWeight φ)
    (hd : AllWeights φ p q) (hs : Solves γ (Ico 0 T) p q u v)
    {ι : Type*} {l : Filter ι} [l.NeBot] {τ R : ι → ℝ} (hτ : Tendsto τ l (𝓝[<] T))
    (hR : Tendsto R l atTop) (hc : 0 < c)
    (hp : ∀ᶠ j in l, ∃ F : Finset ℕ, (∀ n ∈ F, R j ≤ freq n) ∧
      c ≤ ∑ n ∈ F, ((freq n * u (τ j) (n+1)) ^ 2 + v (τ j) (n+1) ^ 2)) :
    SmoothRealization T u v ∧ Blowup T u v ∧
      ∃ d > 0, PhysicalSingularity γ φ T d (wave u) := by
  obtain ⟨ha,hb⟩ := weighted_rapid hγ hw hd hs
  obtain ⟨G,hG,hg⟩ := damping_bound_of_regular hγ
  have h₀ := fun n => hγ.2.1 _ (freq_pos n).le
  refine terminal_of_noTrace hγ hw hd hs
    ((noTrace_iff_frequent hs ha hb hG hg h₀).mpr ⟨c,hc,
      Defect.Frequent.of_subsequence hτ ?_⟩)
  exact Escape.Escapes.of_moving hR hp

end Kirchhoff.Threshold.StringEndpoint

