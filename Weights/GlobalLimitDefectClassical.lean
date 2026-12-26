module

public import Weights.GlobalLimitEndpoint
public import Weights.GlobalLimitDefectTrace

@[expose] public section

/-!
# Characterizing terminal loss of compactness for the string

The energy of the coordinate limits never exceeds the initial energy.
Equality gives a trace in the strong energy topology. A strict deficit
forces a fixed amount of mass above each frequency cutoff at all late
times, and excludes even strong convergence along a subsequence.
-/

noncomputable section
namespace Kirchhoff.Weights

open Filter Set
open scoped Topology

variable {u : ℝ → ℝ → ℝ} {f g φ : ℝ → ℝ} {t T : ℝ}

namespace ClassicalModes

theorem finite (hu : SmoothSolution u T f g) (ht : t ∈ Ico 0 T) :
    Defect.Finite (displaced u t) (speed u t) :=
  ⟨(energy_sums hu ht).1.summable,(energy_sums hu ht).2.summable⟩

theorem energy (hu : SmoothSolution u T f g) (ht : t ∈ Ico 0 T) :
    Defect.total (displaced u t) (speed u t) = doubledEnergy u 0 := by
  obtain ⟨hx,hv⟩ := energy_sums hu ht
  rw [Defect.total,hx.tsum_eq,hv.tsum_eq]
  exact hu.conserved ht

theorem energy_limit (hu : SmoothSolution u T f g) (hT : 0 < T) :
    Tendsto (fun t => Defect.total (displaced u t) (speed u t)) (𝓝[<] T)
      (𝓝 (doubledEnergy u 0)) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [Ico_mem_nhdsLT hT] with t ht
  exact (energy hu ht).symm

theorem alternative (hu : SmoothSolution u T f g) (hT : 0 < T) :
    ∃ a b : ℕ → ℝ, (∀ n, Tendsto (fun t => displaced u t n) (𝓝[<] T) (𝓝 (a n))) ∧
      (∀ n, Tendsto (fun t => speed u t n) (𝓝[<] T) (𝓝 (b n))) ∧
      Defect.Finite a b ∧
      ((Defect.total a b = doubledEnergy u 0 ∧
        Tendsto (fun t => ∑' n, energyDiff u t a b n) (𝓝[<] T) (𝓝 0)) ∨
       (Defect.total a b < doubledEnergy u 0 ∧
        ∃ c > 0, Escape.Escapes (𝓝[<] T) (displaced u) (speed u) c)) := by
  obtain ⟨a,b,hx,hv⟩ := endpoint hu hT
  refine ⟨a,b,hx,hv,Defect.dichotomy ?_ (energy_limit hu hT) hx hv⟩
  filter_upwards [Ico_mem_nhdsLT hT] with t ht
  exact finite hu ht

theorem noTrace_iff_escape (hu : SmoothSolution u T f g) (hT : 0 < T) :
    NoStrongTrace u T ↔ ∃ c > 0, Escape.Escapes (𝓝[<] T) (displaced u) (speed u) c := by
  constructor
  · intro hn
    obtain ⟨a,b,_,_,ha,h⟩ := alternative hu hT
    exact (h.resolve_left fun hl => (hn a b (ha.1.add ha.2)).2 hl.2).2
  · rintro ⟨c,hc,he⟩ a b hab
    exact ⟨fun t ht => summable_energyDiff (hu.energy_domains t ht).1
      (hu.energy_domains t ht).2 hab,Escape.no_strong_subsequence hT hc he
        hu.energy_domains hab tendsto_id⟩

theorem noTrace_iff_defect (hu : SmoothSolution u T f g) (hT : 0 < T) :
    NoStrongTrace u T ↔ ∃ a b : ℕ → ℝ,
      (∀ n, Tendsto (fun t => displaced u t n) (𝓝[<] T) (𝓝 (a n))) ∧
      (∀ n, Tendsto (fun t => speed u t n) (𝓝[<] T) (𝓝 (b n))) ∧
      Defect.Finite a b ∧ Defect.total a b < doubledEnergy u 0 := by
  constructor
  · intro hn
    obtain ⟨a,b,hx,hv,ha,h⟩ := alternative hu hT
    exact ⟨a,b,hx,hv,ha,(h.resolve_left fun hl => (hn a b (ha.1.add ha.2)).2 hl.2).1⟩
  · rintro ⟨a,b,hx,hv,ha,hlt⟩
    apply (noTrace_iff_escape hu hT).mpr
    refine Defect.escape_of_gap ?_ ha (energy_limit hu hT) hx hv hlt
    filter_upwards [Ico_mem_nhdsLT hT] with t ht
    exact finite hu ht

theorem uniform_separation (hu : SmoothSolution u T f g) (hT : 0 < T) (hn : NoStrongTrace u T) :
    ∃ c > 0, ∀ a b : ℕ → ℝ, Summable (fun n => a n ^ 2 + b n ^ 2) →
      ∀ᶠ t in 𝓝[<] T, c ≤ ∑' n, energyDiff u t a b n := by
  obtain ⟨c,hc,he⟩ := (noTrace_iff_escape hu hT).mp hn
  refine ⟨c/4,by positivity,fun a b hab => he.separated hc hab ?_⟩
  filter_upwards [Ico_mem_nhdsLT hT] with t ht
  exact (hn a b hab).1 t ht

theorem no_strong_subsequence (hu : SmoothSolution u T f g) (hT : 0 < T) (hn : NoStrongTrace u T)
    {a b : ℕ → ℝ} (hab : Summable (fun n => a n ^ 2 + b n ^ 2)) {ι : Type*}
    {l : Filter ι} [l.NeBot] {τ : ι → ℝ} (hτ : Tendsto τ l (𝓝[<] T)) :
    ¬ Tendsto (fun i => ∑' n, energyDiff u (τ i) a b n) l (𝓝 0) := by
  obtain ⟨c,hc,he⟩ := (noTrace_iff_escape hu hT).mp hn
  exact Escape.no_strong_subsequence hT hc he hu.energy_domains hab hτ

theorem blowup (hu : SmoothSolution u T f g) (hT : 0 < T) (hn : NoStrongTrace u T)
    (hd : ∀ t ∈ Ico 0 T, ∀ s : ℝ, 0 ≤ s → InDomain s (u t) ∧ InDomain s (velocity u t)) :
    ∀ σ : ℝ, 0 < σ →
      Tendsto (fun t => normSq (1/2+σ) (u t) + normSq σ (velocity u t)) (𝓝[<] T) atTop := by
  obtain ⟨c,hc,he⟩ := (noTrace_iff_escape hu hT).mp hn
  exact (Escape.terminal hT hc he (fun _ _ _ => rfl) (fun _ _ _ => rfl) hd).2

end ClassicalModes

/-- For the classical string, all higher limits follow from loss of
the strong trace. Weighted initial summability provides the required
higher domains at each time strictly before T. -/
theorem breakdown_iff_noStrongTrace (hw : IsWeight φ) :
    Breakdown φ ↔ ∃ (T : ℝ) (f g : ℝ → ℝ) (u : ℝ → ℝ → ℝ),
      0 < T ∧ AllData φ f g ∧ SmoothSolution u T f g ∧ NoStrongTrace u T := by
  constructor
  · rintro ⟨T,f,g,u,hT,hd,hu,_,_,hn,_⟩
    exact ⟨T,f,g,u,hT,hd,hu,hn⟩
  · rintro ⟨T,f,g,u,hT,hd,hu,hn⟩
    have hm (t : ℝ) (ht : t ∈ Ico 0 T) :=
      (hd.propagate hu ht).domains hw (hu.energy_domains t ht).1.1 (hu.energy_domains t ht).2.1
    exact ⟨T,f,g,u,hT,hd,hu,hm,fun _ ht => hu.conserved ht,hn,
      ClassicalModes.blowup hu hT hn hm⟩

theorem breakdown_iff_escape (hw : IsWeight φ) :
    Breakdown φ ↔ ∃ (T : ℝ) (f g : ℝ → ℝ) (u : ℝ → ℝ → ℝ),
      0 < T ∧ AllData φ f g ∧ SmoothSolution u T f g ∧
      ∃ c > 0, Escape.Escapes (𝓝[<] T) (fun t n => freq n * coeff (u t) n)
        (fun t n => coeff (velocity u t) n) c := by
  rw [breakdown_iff_noStrongTrace hw]
  constructor
  · rintro ⟨T,f,g,u,hT,hd,hu,hn⟩
    exact ⟨T,f,g,u,hT,hd,hu,(ClassicalModes.noTrace_iff_escape hu hT).mp hn⟩
  · rintro ⟨T,f,g,u,hT,hd,hu,he⟩
    exact ⟨T,f,g,u,hT,hd,hu,(ClassicalModes.noTrace_iff_escape hu hT).mpr he⟩

end Kirchhoff.Weights

