module

public import Unified.BootstrapEndpointTrace
public import Unified.BootstrapOrbitStatement
public import Unified.BootstrapNodes

@[expose] public section

/-!
# The same estimate with no extensions as part of the data

At each step the given solution may end precisely at its oriented
crossing. There is just one initial energy condition, imposed on
the physical state. The auxiliary energy coordinate is recovered
from the nonzero initial section velocity.
-/

noncomputable section
namespace Kirchhoff.Unified.Stage.Bootstrap

open Cascade Cascade.EdgeTypes Cascade.EdgeSampling Cascade.Factors Cascade.MarkTemplates
open Cascade.PassiveRoute Weights.Coupled Weights.Phase Weights.CutReference
open Weights.Inverse (OnLines)
open Restore Damping.Sparse
open Damping.Arcs (energy)

variable {p M K : ℕ} [NeZero p] {c : Clock Bool p (M+1)}
    {a f g β E R α d D C level : ℝ}
    {V : Set Key} {B : Fin 4 → Return} {y : Key → Pair} {T₀ : Key → ℝ}
    {n : MovingMarks β E B V y T₀} {P : CutAssembly.System a f g β E y T₀}
    {X : Four n P} {b : Values p} {hf : ∀ v, (P v).b.frame = CutFrame.frame v}
    {ω : Label → ℝ} {γ : ℝ → ℝ} {U : ℕ → ℝ} {e : ℕ → ℕ}

theorem origin_energy {z : c.Path} {r : Restore.Run} {δ : Label → ℝ}
    (h : c.Launched a R β ω δ 1 z r)
    (hv : 0 < r.v 0 (c.omitted 0) 0)
    (he : energy (support (M+1)) β (r.x 0) (r.v 0) 0 = E) :
    z.2.2 0 = E := by
  have hN : 0 < c.N := c.center_zero.symm.trans_lt (c.strict (Nat.succ_pos M))
  have hm : 0 ≤ c.margin β z 0 := by
    have hpair := (h _ hN).2 (c.omitted 0) (c.low_mem_of_step hN).1
    rw [Clock.state,sectionPair,ite_eq_left rfl,Prod.mk.injEq] at hpair
    rw [hpair.2,Pi.one_apply,one_mul] at hv
    exact (Real.sqrt_pos.mp hv).le
  have heq := (h.initial_energy hN abs_one hm).symm.trans he
  rw [c.energyAt_eq z hN.le] at heq
  exact heq

def ClosedApriori (c : Clock Bool p (M+1)) (X : Four n P)
    (b : Values p) (hf : ∀ v, (P v).b.frame = CutFrame.frame v)
    (R α d D C : ℝ) (U : ℕ → ℝ) (K : ℕ) (e : ℕ → ℕ) (level : ℝ)
    (ω : Label → ℝ) (γ : ℝ → ℝ) : Prop :=
  let F := periodTable β E a f g b y B false
  let G := periodTable β E a f g b y B true
  let P₀ := signedTable c.m b X hf
  let δ₁ := dragOf β ω γ
  ∀ (z : c.Path) (r : Restore.Run), c.Equations a R β ω δ₁ z r →
    c.Launched a R β ω δ₁ 1 z r → Crossings c 1 r → OnGate c P b hf d r →
    0 < r.v 0 (c.omitted 0) 0 → energy (support (M+1)) β (r.x 0) (r.v 0) 0 = E →
    c.Small α z →
    RoutePass (itinerary P b) c.short c.long e (c.reduced a R β ω δ₁ r) K (M+1) level →
    OnLines c.m I F G (c.bandsAt a R β ω δ₁ e K r) (target c β 1 z P₀) z.1 →
    (ActiveBound c a R α β U 1 z P₀ D ↔ ActiveBound c a R α β U 1 z P₀ C)

theorem Apriori.closed (h : Apriori c X b hf R α d D C U K e level ω γ)
    (hC : 0 < C) (hD : C ≤ D) (ha : 0 < a) (hR : 0 < R) (hβ : 0 < β)
    (hw : ∀ l ∈ support (M+1), 0 < ω l)
    (hd : ∀ l ∈ support (M+1), 0 ≤ dragOf β ω γ l) :
    ClosedApriori c X b hf R α d D C U K e level ω γ := by
  intro z r heq hl hx hg hv he hs ht ho
  rw [← bound_iff_active,← bound_iff_active]
  refine ⟨?_,fun hy => bound_enlarge hy hC hD⟩
  intro hbound
  obtain ⟨u,hdur,hl',ht',hu⟩ := extend_crossings ha hR hβ hw hd hl hx
  have hy : OnSegments c r u :=
    ⟨hdur,fun s hlt => ⟨(hx s hlt).1.le,(hx s hlt).2.1⟩,hu⟩
  have he' := hy.reduced hl hl' ht'
  have hN : 0 < c.N := c.center_zero.symm.trans_lt (c.strict (Nat.succ_pos M))
  refine h z u (hy.equations heq he') hl' ht' ?_ (origin_energy hl hv he)
    ((hy.initial β hN).symm.trans he) hs ?_ ?_ hbound
  · obtain ⟨τ,hτ,hw⟩ := hg
    exact ⟨τ,hτ,by rw [hdur]; exact hw⟩
  · rw [← he']
    exact ht
  unfold Clock.bandsAt
  rw [← he']
  exact ho

end Kirchhoff.Unified.Stage.Bootstrap
