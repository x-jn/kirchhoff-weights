module

public import Weights.PhaseSpectralChain
public import Weights.PhaseSpectralPoint
public import Weights.PhaseSpectralLift
public import Weights.PhaseSpectralResponse
public import Damping.SpectralConstruction

@[expose] public section

/-!
# From finite scalar chains to the spectral prefix criterion

All finite prefixes use the same spectral representatives and radii.
Their total physical times and their losses are bounded independently
of the number of completed generations.
-/

noncomputable section
namespace Kirchhoff.Weights.Phase.Atomic

open Cascade Cluster Unified Duration MeasureTheory Set Filter Damping.Clusters
open Damping.Clusters.Narrow
open Damping.Arcs (factor ceiling)
open Unified.Join (Chain boundary envelope)
open ChainBounds

variable {Y F : Type*} [MeasurableSpace Y] {ν : Measure Y}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {U : F ≃ₗᵢ[ℝ] Lp ℝ 2 ν} {ω : Y → ℝ} {γ : ℝ → ℝ} {c r : Label → ℝ}
    {N : Narrow Label U ω γ c r}
    {a R d T L α β E μ : ℝ} {V S H : ℕ → ℝ} {out : ℕ → ℕ} {n W : ℕ}

def horizon (a R T : ℝ) (V H : ℕ → ℝ) (W : ℕ) :=
  T * (Stage.count W * Stage.total a R V H)

def spent (a R L T : ℝ) (V H : ℕ → ℝ) (W : ℕ) :=
  4 * ceiling L * T * (Stage.count W * Stage.total a R V H)

theorem prefix_one (ha : Atoms N) (hβ : β ≤ 1) (hp : 0 < β)
    (hw : Stage.Schedule a R V S H) (ho : Stage.Allowed S H W out)
    (hT : 0 < T) (hl : 0 ≤ L) (hn : 0 < n)
    (hr : NarrowEnough β E (horizon a R T V H W) γ c r (envelope (factor (ceiling L) T) α S))
    {C : Chain β c (fun i => Real.sqrt β * γ (c i)) (boundary S H out n)}
    (g : ChainBounds a R d T L α E μ V S H out n C) :
    ∃ P : N.Prefix hβ N.centre_mem E (spent a R L T V H W) (horizon a R T V H W)
      (fun j => Join.lo R a d (j/4)) (envelope (2 * factor (ceiling L) T) α S) (4*n),
      ∀ i : Label, 1 ≤ i.1 → i ≠ (1,.F) → ∀ hi : i ∈ P.I,
      let z := P.initialPair ⟨i,hi⟩
      z.1 ^ 2 + z.2 ^ 2 ≤ (4 * Real.exp (-μ * H (i.1-1))) ^ 2 := by
  let s := start C.step (boundary S H out n)
  have hs : 0 ≤ s := by
    simpa [s] using Join.start_mono C.step_nn (Nat.zero_le (boundary S H out n))
  have hc : s ≤ horizon a R T V H W := g.end_upper hw ho hT
  have hδ : ∀ i ∈ C.I, 0 ≤ Real.sqrt β * γ (c i) :=
    fun i _ => mul_nonneg (Real.sqrt_nonneg _)
      (N.regular.2.1 _ (zero_le_two.trans (N.high i)))
  have hν : PointLaw (I := C.I) (β := β) (γ := γ) (c := c) (r := r)
      (N.truncatedLaw hβ N.centre_mem C.I) := fun i => ha.marked hβ i.val
  obtain ⟨P,hP,h₀,hm⟩ := hν.lift hp hs hδ C.motion.solves
  have hi : energy (N.truncatedLaw hβ N.centre_mem C.I) β 0 (P 0) = E :=
    (hν.read_energy (W := P) (t := 0) (X := C.motion.X) (V := C.motion.V) (hm 0 (left_mem_Icc.mpr hs))).trans
      ((C.motion.initial_energy (ChainBounds.nonempty hn S H out)).trans (g.initial hn))
  refine ⟨⟨C.I,times S H out C,P,times_zero,fun j hj => g.step_lower hw hj,?_,?_,hi,?_,
    fun i => ⟨_,h₀ i⟩,?_⟩,?_⟩
  · rw [times_end]
    exact hc
  · rw [times_end]
    exact hP
  · rw [times_end,hν.read_energy (W := P) (t := s) (X := C.motion.X) (V := C.motion.V)
      (hm s (right_mem_Icc.mpr hs))]
    unfold spent
    linarith only [g.endpoint hn,g.loss_upper hw ho hl hT]
  · intro j hj t ht i hpass
    have ht' := ChainBounds.within hj ht
    have hz := g.inactive hj ht i.property hpass
    rw [show envelope (2 * factor (ceiling L) T) α S i.val =
        2 * envelope (factor (ceiling L) T) α S i.val by unfold envelope; ring]
    refine hr.bound hp.le hs hc hP (N.dissipative_truncated hβ N.centre_mem C.I zero_le_one)
      hi.le i (h₀ i) ht' ?_
    rw [hm t ht' i]
    exact hz
  intro i hi₁ hi₂ hi
  change i ∈ C.I at hi
  change (P 0 ⟨i,hi⟩ (origin β γ c r i)).1 ^ 2 + (P 0 ⟨i,hi⟩ (origin β γ c r i)).2 ^ 2 ≤ _
  rw [h₀]
  exact g.initial_modes hn hi hi₁ hi₂

theorem prefixes (ha : Atoms N) (hβ : β ≤ 1) (hp : 0 < β)
    (hw : Stage.Schedule a R V S H) (ho : Stage.Allowed S H W out)
    (hd : 0 < d) (hT : 0 < T) (hl : 0 ≤ L) (hμ : 0 < μ)
    (hr : NarrowEnough β E (horizon a R T V H W) γ c r (envelope (factor (ceiling L) T) α S))
    {C : ∀ n, Chain β c (fun i => Real.sqrt β * γ (c i)) (boundary S H out n)}
    (g : ∀ n, ChainBounds a R d T L α E μ V S H out n (C n)) :
    PrefixFamily N hβ E (spent a R L T V H W)
      (envelope (2 * factor (ceiling L) T) α S) H := by
  choose P hP using fun n => prefix_one ha hβ hp hw ho hT hl (Nat.succ_pos n) hr (g (n+1))
  refine ⟨c,N.centre_mem,horizon a R T V H W,fun j => Join.lo R a d (j/4),
    fun j => div_pos hd (Join.freq_positive hw _),P,4,by norm_num,μ,hμ,?_⟩
  intro i hi hn
  exact Eventually.of_forall fun n => hP n i hi hn

end Kirchhoff.Weights.Phase.Atomic
