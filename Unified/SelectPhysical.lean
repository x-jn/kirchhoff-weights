module

public import Unified.SelectReference
public import Unified.SelectAppend
public import Unified.SelectPreparation

@[expose] public section

/-!
# The chosen path in native physical coordinates

The model uses the same four references as the active equation. The
clock changes at an edge boundary only. Even the first step based at
the shared middle uses the reading of the new edge.
-/

noncomputable section
namespace Kirchhoff.Unified.Select

open Cascade Cascade.Directions Cascade.MarkTemplates Cascade.Factors
open Weights.CutReference Weights.Coupled Weights.Phase Metric Set Modal.Mark
open Forecast (Parameter)

variable {a f g β E lo hi δ D R : ℝ} {V : Set Key} {B : Fin 4 → Return}
    {y : Key → MarkTemplates.Pair} {T : Key → ℝ} {P : CutAssembly.System a f g β E y T}
    {m : MovingMarks β E B V y T} {X : Four m P} {p K M n s t : ℕ} [NeZero p] {z : Param p}
    {U : Label → ℕ → Op} {v : ℕ → ℕ → Parameter} {w : Label → ℝ} {i : Label}

def physicalRates (w : Label → ℝ) (R a : ℝ) (M : ℕ) : CutAssembly.Rates (Fin.ofNat 4 M) :=
  active (Profile.data (scaled w R a) M)

theorem rates_eq (ha : 0 < a) (hf : 0 < f) (hfg : f < g)
    (hR : 0 < R) (w : Label → ℝ) (M : ℕ) :
    physicalRates w R a M = rates a f g (Fin.ofNat 4 M) (actualQuad a f g w R M) := by
  have he := congrArg Prod.snd (actual_edge ha hf hfg hR w M)
  exact congrArg (fun u => (show CutAssembly.Rates (Fin.ofNat 4 M) from
    active (Fin.ofNat 4 M,u))) he

def fill (X : Four m P) (w : Label → ℝ) (R : ℝ) (M s : ℕ) (v : ℕ → ℕ → Parameter) :=
  suffix s (P (Fin.ofNat 4 M)).b (X (Fin.ofNat 4 M)).x (physicalRates w R a M)
    (scaled w R a (M/4)) v

def transfers (X : Four m P) (b : Values p) (w : Label → ℝ) (R : ℝ) (M s : ℕ)
    (U : Label → ℕ → Op) (v : ℕ → ℕ → Parameter) :=
  path s U (physical (models X) a f g b w R M) v (fill X w R M s v)

variable {b : Values p}

theorem transfers_before (ht : t < s) :
    transfers X b w R M s U v n i t = U i t := path_before ht

theorem transfers_after :
    transfers X b w R M s U v n i (s+t) = fill X w R M s v n i (s+t) :=
  append_at

theorem transfers_det (hU : ∀ i t, (U i t).det = 1) :
    ∀ i t, (transfers X b w R M s U v n i t).det = 1 :=
  append_det hU

/-- At every step of the new edge the transfer is the physical
passive propagator on that return or flight. Its duration in edge
units lies in the common compact interval. -/
theorem transfers_clock (H : Room X δ D)
    (ha : 0 < a) (hf : 0 < f) (hfg : f < g) (hR : 0 < R)
    (hz : actualQuad a f g w R M ∈ closedBall (1 : Profile.Quad) δ)
    (hv : ‖v n t - (β,E)‖ ≤ δ) :
    let j := Fin.ofNat 4 M
    let k := (t:ℤ) - n
    let p := (v n t,physicalRates w R a M)
    let x := (X j).x p
    let c := (P j).b
    let ρ := scaled w R a (M/4) i
    transfers X b w R M s U v n i (s+t) =
      PassiveTransfer.euclidean (Factors.profile p.1.1 p.2 (start (p,x 0))) ρ
        (c.clock p x k) (c.clock p x (k+1)) ∧
      c.time (Cut.tag k) (p,x k) ∈ Icc δ D := by
  intro j k p x c ρ
  have hp : v n t ∈ closedBall (β,E) δ :=
    mem_closedBall.mpr ((dist_eq_norm _ _).le.trans hv)
  have he : p = input a f g j (v n t,actualQuad a f g w R M) :=
    Prod.ext rfl (rates_eq ha hf hfg hR w M)
  have hm : p ∈ closedBall ((β,E),nominalRates a f g j) (X j).d := by
    rw [he]
    exact closedBall_subset_closedBall (half_le_self (X j).radius.le)
      (H.inside j (v n t) hp _ hz)
  have ho := ((X j).continued _ hm).toOrbit
  refine ⟨append_clock ho,?_⟩
  unfold x
  rw [he]
  exact H.duration _ hp hz k

end Kirchhoff.Unified.Select
