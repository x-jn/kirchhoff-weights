module

public import Unified.ForecastMoving
public import Unified.ForecastPatches
public import Unified.ForecastKeys

@[expose] public section

/-!
# Uniform marked references at the physical frequencies

The displacement of each frequency can be chosen independently.
Both endpoints of one edge use the same measured factor quadruple.
The last endpoint of a generation is read in its own clock first.
-/

noncomputable section
namespace Kirchhoff.Unified.Forecast.Native

open Cascade (Label)
open Cascade.Factors
open Cascade.MarkTemplates (Key Return key phase)
open Weights.CutReference (MovingMarks)
open Select (scaled actualQuad)
open Set Metric Filter

variable {a f g β E R δ J : ℝ} {B : Fin 4 → Return} {V : Set Key}
    {y : Key → Pair} {T : Key → ℝ} {m : MovingMarks β E B V y T}
    {M : ℕ} {w : Label → ℝ}

def physical (m : MovingMarks β E B V y T) (a f g : ℝ) (w : Label → ℝ)
    (R : ℝ) (n : ℕ) : Parameter → Orbit Label :=
  moving m (vertex a f g (Fin.ofNat 4 n)) n (pairRates w R a n)

/-- Re-indexing a quadruple does not enlarge its sup-norm ball. -/
theorem next_key (ha : 0 < a) (f g : ℝ) (j : Fin 4) {z : Profile.Quad}
    (hz : z ∈ closedBall (1 : Profile.Quad) δ) :
    ∃ z' ∈ closedBall (1 : Profile.Quad) δ,
      key a true (Profile.template a f g j z) =
        key a false (Profile.template a f g (phase true j) z') := by
  by_cases he : j = 3
  · let v : Fin 4 → Fin 4 := fun i => if i = 0 then 2 else 3
    refine ⟨fun i => z (v i),?_,Weights.CutReference.key_join ha f g j z _
      (fun h => False.elim (h he)) (fun _ => ⟨rfl,rfl⟩)⟩
    have hδ := dist_nonneg.trans (mem_closedBall.mp hz)
    rw [mem_closedBall,dist_pi_le_iff hδ] at hz ⊢
    exact fun i => hz (v i)
  · exact ⟨z,hz,Weights.CutReference.key_join ha f g j z z (fun _ => rfl)
      (fun h => False.elim (he h))⟩

theorem physical_point (ha : 0 < a) (hf : 0 < f) (hfg : f < g) (hR : 0 < R)
    (hz : actualQuad a f g w R M ∈ closedBall (1 : Profile.Quad) δ)
    (d : Bool) {q : Parameter} (hq : q ∈ closedBall (β,E) δ) :
    (q,pairRates w R a (M+d.toNat)) ∈ region a f g β E δ (Fin.ofNat 4 (M+d.toNat)) := by
  rw [← key_eq,Select.actual_edge ha hf hfg hR]
  cases d with
  | false =>
    exact ⟨(q,actualQuad a f g w R M),mem_closedBall.mpr (by
      rw [Prod.dist_eq]; exact max_le (mem_closedBall.mp hq) (mem_closedBall.mp hz)),rfl⟩
  | true =>
    obtain ⟨z,hz',he⟩ := next_key ha f g (Fin.ofNat 4 M) hz
    rw [he,phase_eq]
    exact ⟨(q,z),mem_closedBall.mpr (by
      rw [Prod.dist_eq]; exact max_le (mem_closedBall.mp hq) (mem_closedBall.mp hz')),rfl⟩

theorem Patches.both (h : Patches m a f g δ) (ha : 0 < a) (hf : 0 < f) (hfg : f < g) :
    ∀ᶠ J : ℝ in atTop, ∀ w : Label → ℝ, ∀ R : ℝ, ∀ M : ℕ, 0 < R →
      actualQuad a f g w R M ∈ closedBall (1 : Profile.Quad) δ →
      ∀ d : Bool, Marked (physical m a f g w R (M+d.toNat))
        (closedBall (β,E) δ) (M+d.toNat) J J := by
  have ht := eventually_all.mpr (fun j => (h j).on_patch)
  filter_upwards [ht] with J hJ w R M hR hz d
  exact hJ (Fin.ofNat 4 (M+d.toNat)) _ _ _
    (fun _ hq => physical_point ha hf hfg hR hz d hq)

theorem Patches.marked (h : Patches m a f g δ) (ha : 0 < a) (hf : 0 < f) (hfg : f < g) :
    ∀ᶠ J : ℝ in atTop, ∀ w : Label → ℝ, ∀ R : ℝ, ∀ M : ℕ, 0 < R →
      actualQuad a f g w R M ∈ closedBall (1 : Profile.Quad) δ →
      Marked (physical m a f g w R M) (closedBall (β,E) δ) M J J := by
  filter_upwards [h.both ha hf hfg] with J hJ w R M hR hz
  exact hJ w R M hR hz false

theorem physical_period (m : MovingMarks β E B V y T)
    (P : Cascade.CutAssembly.System a f g β E y T) (ha : 0 < a) (hf : 0 < f)
    (hfg : f < g) (hR : 0 < R) (w : Label → ℝ) (M : ℕ) (d : Bool) (q : Parameter) :
    (inClock a M (M+d.toNat) (physical m a f g w R (M+d.toNat)) q).period =
      Weights.Coupled.nativePeriod m P (Fin.ofNat 4 M) d (q,Select.physicalRates w R a M) := by
  rw [inClock,clock_eq,Orbit.period_readAt _ (pow_pos ha _),
    Weights.Coupled.nativePeriod_read m P ha,nominal_key ha,actual_normalized ha hf hfg hR]
  rfl

end Kirchhoff.Unified.Forecast.Native
