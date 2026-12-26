module

public import Unified.StageSample
public import Damping.SparseTrace

@[expose] public section

/-!
# The actual stopped period of the appended edge

All recently inserted modes are retained in the nonlinear arc.
They are the complement of the active set and the old labels,
independently of which periodic mark is used at this point.
-/

noncomputable section
namespace Kirchhoff.Unified.Stage.Restore.Clock

open Cascade Damping.Waits Finset Damping.Arcs
open Damping.Sparse (runTrace)
open Forecast (edge leg)

variable {σ : Type} {p M K s : ℕ} [NeZero p] {c : Clock σ p (M+1)}
    {g : Forecast.Start} {a R β H : ℝ} {ω : Label → ℝ} {γ : ℝ → ℝ} {ε : ℕ → ℝ}
    {t : c.Path} {r : Run}

theorem Launched.sample
    (h : c.Launched a R β ω (fun i => Real.sqrt β * γ (ω i)) ε t r)
    (ht : c.Stopped a R ω ε r)
    (hω : ∀ i ∈ support (M+1), 0 < ω i) (hb : g.b = edge a R β ω γ K M)
    (hs : s ∈ Ico (c.center M) c.N)
    (hp : (leg g.b g.P g.Q g.z (c.out M) (s-c.center M)).Regular H)
    (hq : (leg g.b g.P g.Q g.z (c.out M) (s-c.center M)).active ⊆ activeAt M) :
    ∃ x : Loss.New M, c.Sample g a R K (runTrace c β ω γ r) s x ∧ x.H = H := by
  let J := support (M+1) \ (activeAt M ∪ g.b.old)
  have ho : g.b.old = Forecast.oldLabels K M := by rw [hb]; rfl
  have hi : activeAt M ∪ g.b.old ⊆ support (M+1) := by
    rw [ho]
    exact union_subset (active_subset (Nat.lt_succ_self M)) (fun _ => Forecast.old_mem)
  have he : activeAt M ∪ g.b.old ∪ J = support (M+1) := union_sdiff_of_subset hi
  have hu : c.unit a R s = Damping.Waits.freq R a (M/4) := by
    rw [unit,nodeGen_of_edge _ _ _ (mem_Ico.mp hs).1 (mem_Ico.mp hs).2]
  have ha : IsArc (activeAt M ∪ g.b.old ∪ J) g.b.β g.b.ρ g.b.d (r.x s) (r.v s)
      (Set.Icc 0 (r.D s)) := by
    rw [he,hb,edge]
    intro t ht' i hi'
    rw [Forecast.physical_d β _ γ (hω i hi'),← hu]
    exact h.restrict ht (mem_Ico.mp hs).2 t ht' i hi'
  have hb' : Disjoint (activeAt M) g.b.old := by rw [ho]; exact Forecast.old_disjoint ..
  exact ⟨⟨g.b,_,g.state (c.out M) (s-c.center M),J,r.x s,r.v s,r.D s,H,ha,hp,hq,hb',
    disjoint_sdiff⟩,⟨hs,hb,rfl,he,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl⟩

end Kirchhoff.Unified.Stage.Restore.Clock
