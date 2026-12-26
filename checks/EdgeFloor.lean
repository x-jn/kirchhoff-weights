module

import Solution

open Kirchhoff Kirchhoff.Cascade Kirchhoff.Weights Kirchhoff.Threshold
open Kirchhoff.Unified Damping.Terminal Filter Set
open scoped Topology

local notation "β₀" => (1/2000 : ℝ)
local notation "E₀" => (1001/2000 : ℝ)

example :
    ∃ a L U A μ : ℝ, 1 < a ∧ a < 2 ∧ 0 < L ∧ L < U ∧ 2 + a * U ≤ A ∧ 0 < μ ∧
      ∀ ϑ : ℝ, ϑ < 1 → ∃ (Ω₀ : Label → ℝ) (d T D : ℝ) (W : ℕ),
      (∀ i, L * a^i.1 ≤ Ω₀ i ∧ Ω₀ i ≤ U * a^i.1) ∧ 0 < d ∧ 0 < T ∧ 0 < D ∧
      ∀ (g : ℝ → ℝ) (V S H : ℝ → ℕ → ℝ), Stage.WaitFamily a A ϑ g V S H →
      ∀ᶠ R : ℝ in atTop, ∃ (e : Label ↪ ℕ) (out : ℕ → ℕ) (Q : Approximation β₀ E₀ g)
        (Z : Q.Trajectory) (τ : ℕ → ℝ),
        Stage.Allowed (S R) (H R) W out ∧
        (∀ i, |freq (e i) - R * Ω₀ i| ≤ 1/2) ∧
        (∀ m i, i ∈ activeAt m → freq (e i) ≤ A * Damping.Waits.freq R a (m/4)) ∧
        Join.EdgeFloor a R d T (L/2) (S R) (H R) out e Z τ ∧
        QuantitativeSolution (fun i => e i + 1) R a L A μ (H R) g
          (T * (Stage.count W * Stage.total a R (V R) (H R)))
          (D * (Stage.count W * Stage.total a R (V R) (H R))) Z.time Z.field :=
  fixed_family_edges

-- Unpack the actual rounded frequencies and both closed endpoints
-- for the same undamped solution that meets the prescribed data test.
example (χ : ℝ → ℝ) (hw : IsWeight χ) (hf : FiniteWeight χ) :
    ∃ (a L : ℝ) (k : ℕ), 1 < a ∧ 0 < L ∧ 1 ≤ k ∧
    ∀ᶠ R : ℝ in atTop, ∃ (e : Label ↪ ℕ) (out : ℕ → ℕ)
      (Q : Approximation β₀ E₀ (fun _ => 0)) (Z : Q.Trajectory) (τ : ℕ → ℝ),
      Damping.String.PhysicalSingularity (fun _ => 0) χ Z.time (1001/2) Z.field ∧
      (∀ t ∈ Ico 0 Z.time, doubledEnergy Z.field t = 2002000) ∧
      StrictMono τ ∧ Tendsto τ atTop (𝓝 Z.T) ∧
      ∀ m, (∀ i ∈ activeAt m, (L/2) * Damping.Waits.freq R a (m/4) ≤ freq (e i)) ∧
        ∀ t ∈ Icc
          (τ (Damping.Waits.middle (Kirchhoff.Weights.Phase.Atomic.rootWait a R)
            (Weights.wait χ a k R) out m))
          (τ (Damping.Waits.middle (Kirchhoff.Weights.Phase.Atomic.rootWait a R)
            (Weights.wait χ a k R) out (m+1))),
          E₀/2 ≤ ∑ i ∈ activeAt m, (Z.x t (e i) ^ 2 + Z.v t (e i) ^ 2) := by
  obtain ⟨a,L,_,_,_,_,_,_,_,ha,_,hL,_,_,_,_,_,_,h⟩ := weighted_family_edges
  obtain ⟨k,hk,hR⟩ := h χ hw hf
  refine ⟨a,L,k,ha,hL,hk,?_⟩
  filter_upwards [hR] with R hsol
  obtain ⟨e,out,Q,Z,τ,_,_,_,d,_,hfield,henergy⟩ := hsol
  exact ⟨e,out,Q,Z,τ,hfield,henergy,d.toEdgeClock.strict,d.toEdgeClock.terminal,
    fun m => ⟨d.frequency m,d.lower m⟩⟩

variable {a R c T β E L : ℝ} {γ : ℝ → ℝ}
    {S H : ℕ → ℝ} {p : ℕ → ℕ} {e : Label ↪ ℕ} {Q : Approximation β E γ}
    {Z : Q.Trajectory} {τ : ℕ → ℝ}

-- Both possibly different active sets at the same switching time.
example (d : Join.EdgeFloor a R c T L S H p e Z τ) (m : ℕ) :
    let t := τ (Damping.Waits.middle S H p (m+1))
    (E/2 ≤ ∑ i ∈ activeAt m, (Z.x t (e i) ^ 2 + Z.v t (e i) ^ 2)) ∧
    (E/2 ≤ ∑ i ∈ activeAt (m+1), (Z.x t (e i) ^ 2 + Z.v t (e i) ^ 2)) := by
  have hm := d.toEdgeClock.edge_strict
  let u := τ (Damping.Waits.middle S H p (m+1))
  have h₁ : u ∈ Join.closedEdge S H p τ m :=
    ⟨(hm (Nat.lt_succ_self m)).le,le_rfl⟩
  have h₂ : u ∈ Join.closedEdge S H p τ (m+1) :=
    ⟨le_rfl,(hm (Nat.lt_succ_self (m+1))).le⟩
  exact ⟨d.lower m u h₁,d.lower (m+1) u h₂⟩

example (d : Join.EdgeFloor a R c T L S H p e Z τ) {t : ℝ} (ht : t ∈ Ico 0 Z.T) :
    ∃! m, t ∈ Ico (τ (Damping.Waits.middle S H p m))
      (τ (Damping.Waits.middle S H p (m+1))) :=
  d.toEdgeClock.partition ht

example (d : Join.EdgeFloor a R c T L S H p e Z τ)
    (hL : 0 ≤ L) (hR : 0 ≤ R) (ha : 0 ≤ a)
    {m : ℕ} {t q : ℝ} (ht : t ∈ Join.closedEdge S H p (fun s => √β * τ s) m) (hq : 0 ≤ q) :
    ((E/2)/β) * (L * Damping.Waits.freq R a (m/4)) ^ (4*q) ≤
      normSq (1/2 + q) (Z.field t) + normSq q (velocity Z.field t) :=
  d.physical_moment hL hR ha ht hq

example (d : Join.EdgeFloor a R c T L S H p e Z τ) (r : ℝ) :
    ∀ᶠ t in 𝓝[<] Z.T,
      Summable (fun n => if r < freq n then Z.x t n ^ 2 + Z.v t n ^ 2 else 0) ∧
      E/2 ≤ ∑' n, if r < freq n then Z.x t n ^ 2 + Z.v t n ^ 2 else 0 :=
  d.tail r

example (d : Join.EdgeFloor a R c T L S H p e Z τ)
    {κ : Type*} {f : κ → ℝ} {l : Filter κ} [l.NeBot]
    (hf : Tendsto f l (𝓝[<] Z.time)) (y : EnergySeq × EnergySeq) :
    ¬ Tendsto (fun i => Z.path (f i)) l (𝓝 y) :=
  d.no_strong_limit hf y

#print axioms Kirchhoff.Unified.Join.FiniteEstimates.finite_edge_floor
#print axioms Kirchhoff.Unified.Join.FiniteEstimates.tailfloor
#print axioms Kirchhoff.Unified.Join.EdgeFloor.moment_limit
#print axioms Kirchhoff.Unified.Join.EdgeFloor.physical_moment
#print axioms Kirchhoff.Unified.Join.EdgeFloor.tail
#print axioms Kirchhoff.Unified.Join.EdgeFloor.no_strong_limit
#print axioms Kirchhoff.Threshold.fixed_family_edges
#print axioms Kirchhoff.Threshold.weighted_family_edges
