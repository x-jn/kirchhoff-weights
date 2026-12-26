module

public import Kirchhoff.Gevrey.CausalClipping
public import Kirchhoff.Gevrey.CausalSamples
public import Kirchhoff.Gevrey.ClippingTrial

@[expose] public section

/-!
# Selecting the counts in chronological coordinates

The finite solution type may depend on the entire integer list and the
cutoff. Its members need only provide observed angles and the transfers
in the actual chronological coordinates. The selection guarantees the
original boundary row and propagation on every surviving band and all
its passive continuations, including the step adjacent to the switch.
-/

noncomputable section

namespace Kirchhoff.Gevrey.Causal

open Cascade Cascade.BandLimit Cascade.Directions
open Cascade.Trial (Transfer inward spanLength normal bandProduct move)
open Cascade.Clipping (bandBlock row propagate)
open scoped InnerProduct

/-- Data of one oriented band in the actual chronological coordinates. -/
structure Chronology where
  A : ℕ → Transfer
  g : ℕ → ℝ
  outer : ℕ
  switch : ℕ
  e : Plane

namespace Chronology

variable (P : Chronology) {b τ : ℝ} {M : Model} {K : ℕ} {x : Run} {i : Label} {d : BandSide}

def band : Band := ⟨inward P.A P.outer P.switch, P.g, spanLength P.outer P.switch, P.e⟩

def boundary (b : ℝ) := row b P.A P.g P.outer P.switch P.e

def values (b : ℝ) (v : Directions.Pair) := propagate b P.A P.g P.outer P.switch P.e v

structure Unclipped (b : ℝ) (P : Chronology) : Prop where
  lower : 2*b ≤ ‖((bandBlock P.A P.g P.outer P.switch)†) P.e‖
  boundary : P.boundary b = normal (bandProduct P.A P.outer P.switch) P.e
  propagate : ∀ v, P.boundary b v = 0 → ∀ r, P.values b v r = move P.A P.switch r v
  step : ∀ v, P.boundary b v = 0 → ∀ r, P.A r (P.values b v r) = P.values b v (r+1)

theorem unclipped (hb : 0 < b) (hf : Band.Fits M K x i d τ P.band) (he : Band.Exact b P.band) :
    Unclipped b P := by
  have h : b ≤ ‖((bandBlock P.A P.g P.outer P.switch)†) P.e‖ :=
    (show b ≤ 2*b by linarith).trans he.lower
  have hu : ‖P.e‖ = 1 := hf.unit
  exact ⟨he.lower, Clipping.row_exact hb hu hf.positive h,
    fun _ hv => Clipping.propagate_exact hb hu h hv,
    fun _ hv => Clipping.propagate_step_exact hb hu h hv⟩

end Chronology

universe u

/-- The threshold can be used in constructing the clipped finite solution
spaces. The choice of counts protects every member of each such space. -/
theorem select_trial {M : Model} {K : ℕ} (h : M.FiniteTypes K) :
    ∃ ε τ c b : ℝ, 0 < ε ∧ 0 < τ ∧ 0 < c ∧ 0 < b ∧ b ≤ 1/4 ∧
      ∀ (base : ℕ → ℕ) (X : (ℕ → ℕ) → ℕ → Type u)
        (phase : ∀ n N, X n N → Phases) (N₀ : ℕ)
        (P : ∀ n N, X n N → ∀ i : Label, i.1 ≤ N → BandSide → Chronology),
      (∀ n, Window K base n → ∀ N, N₀ ≤ N → Nonempty (X n N)) →
      StepComparison M K base (observations X phase N₀) ε →
      (∀ n, Window K base n → ∀ N, N₀ ≤ N → ∀ z : X n N,
        ∀ i : Label, ∀ hi : i.1 ≤ N, ∀ d : BandSide,
          Band.Fits M K (observe X phase n N z) i d τ (P n N z i hi d).band) →
      ∃ n : ℕ → ℕ, Window K base n ∧ ∀ N, N₀ ≤ N → Nonempty (X n N) ∧
        ∀ z : X n N,
          (∀ m, ∀ t ∈ finiteTests K N M.H m, Pass M c (observe X phase n N z) m t) ∧
            ∀ i : Label, ∀ hi : i.1 ≤ N, ∀ d : BandSide, (P n N z i hi d).Unclipped b := by
  obtain ⟨ε,τ,c,b,hε,hτ,hc,hb,hb',hs⟩ := select_family.{u} h
  refine ⟨ε,τ,c,b,hε,hτ,hc,hb,hb',?_⟩
  intro base X phase N₀ P hex hcomp hf
  obtain ⟨n,hw,hn⟩ := hs base X phase N₀ hex hcomp.comparison
  refine ⟨n,hw,?_⟩
  intro N hN
  obtain ⟨hex',hp⟩ := hn N hN
  refine ⟨hex',?_⟩
  intro z
  obtain ⟨hpass,he⟩ := hp z
  refine ⟨hpass,?_⟩
  intro i hi d
  have hfit := hf n hw N hN z i hi d
  exact (P n N z i hi d).unclipped hb hfit (he i hi d _ hfit)

end Kirchhoff.Gevrey.Causal
