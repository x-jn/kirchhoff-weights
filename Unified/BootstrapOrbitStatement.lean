module

public import Unified.BootstrapOrbit
public import Unified.InverseReference
public import Unified.RestoreBands
public import Damping.SparseDynamics
public import Weights.FactorsChain

@[expose] public section

/-!
# The a priori assertion in physical coordinates

The first energy is the true energy of the initial state. The
nonnegative radicand follows from it. The prescribed cut windows
supply the common upper bound on the stopping times.
-/

noncomputable section
namespace Kirchhoff.Unified.Stage.Bootstrap

open Cascade Cascade.EdgeTypes Cascade.EdgeSampling Cascade.Factors Cascade.MarkTemplates
open Cascade.PassiveRoute Weights.Coupled Weights.Phase Weights.CutReference
open Weights.Inverse (OnLines)
open Restore Damping.Sparse
open Damping.Arcs (energy)

variable {p M K : ℕ} [NeZero p] {c : Clock Bool p (M+1)}
    {a f g β E R α A F H T d ν δ D₀ μ ξ : ℝ}
    {V : Set Key} {B : Fin 4 → Return} {y : Key → Pair} {T₀ : Key → ℝ}
    {n : MovingMarks β E B V y T₀} {P : CutAssembly.System a f g β E y T₀}
    {X : Four n P} {b : Values p} {hf : ∀ v, (P v).b.frame = CutFrame.frame v}
    {ω : Label → ℝ} {γ : ℝ → ℝ} {U : ℕ → ℝ} {z : c.Path} {r : Restore.Run}

theorem dynamics_of_energy
    (hc : CutAssembly.selectedFamily P B δ D₀ μ b hf)
    (hw : Ideal.Aperture D₀ H T δ d ν ξ)
    (hfreq : FrequencyBox a R β A F H ω γ U c.short c.long)
    (heq : c.Equations a R β ω (dragOf β ω γ) z r)
    (hl : c.Launched a R β ω (dragOf β ω γ) 1 z r)
    (ht : c.Stopped a R ω 1 r) (hg : OnGate c P b hf d r)
    (h₀ : z.2.2 0 = E)
    (hE : energy (support (M+1)) β (r.x 0) (r.v 0) 0 = E)
    (hs : c.Small α z) :
    Dynamics c a R α β E A T U ω (dragOf β ω γ) 1 z r := by
  obtain ⟨hpos,hω,hδ⟩ := hfreq.spectra (M+1)
  refine ⟨heq,hl,ht,hs,hpos,abs_one,?_,h₀,?_,hω,hδ⟩
  · have hN : 0 < c.N := c.center_zero.symm.trans_lt (c.strict (Nat.succ_pos M))
    have hmem : c.omitted 0 ∈ support (M+1) := (c.low_mem_of_step hN).1
    have h := (hl _ hN).2
    have hz := h _ hmem
    rw [Clock.state,sectionPair,ite_eq_left rfl,Prod.mk.injEq] at hz
    have hs := available_eq (β := β) (E := c.energyAt z 0) (y := c.chart z 0)
      hmem hz.1 (fun j hj hn => (h j hj).trans (sectionPair_other hn))
    have he : c.energyAt z 0 = E := by rw [c.energyAt_eq z hN.le]; exact h₀
    rw [Clock.margin,hs,hE,he,sub_self,zero_add]
    exact sq_nonneg _
  · obtain ⟨τ,hτ,hg'⟩ := hg
    intro s hlt
    obtain ⟨e,i,j,rfl,hj⟩ := c.locate hlt
    refine (hg' _ hlt).2.trans ?_
    rw [hτ e i j hj]
    exact (add_le_add_right hw.radius _).trans
      ((Weights.Old.transverse_cut (hc.windows (c.m.kind e)) hw.margin i.val).right.trans hw.time.le)

/-- Improvement of the active estimate for each orbit satisfying
the passive cutoff, all scalar tests and the four boundary conditions. -/
def Apriori (c : Clock Bool p (M+1)) (X : Four n P)
    (b : Values p) (hf : ∀ v, (P v).b.frame = CutFrame.frame v)
    (R α d D C : ℝ) (U : ℕ → ℝ) (K : ℕ) (e : ℕ → ℕ) (level : ℝ)
    (ω : Label → ℝ) (γ : ℝ → ℝ) : Prop :=
  let F := periodTable β E a f g b y B false
  let G := periodTable β E a f g b y B true
  let P₀ := signedTable c.m b X hf
  let δ₁ := dragOf β ω γ
  ∀ (z : c.Path) (r : Restore.Run), c.Equations a R β ω δ₁ z r →
    c.Launched a R β ω δ₁ 1 z r → c.Stopped a R ω 1 r → OnGate c P b hf d r →
    z.2.2 0 = E → energy (support (M+1)) β (r.x 0) (r.v 0) 0 = E →
    c.Small α z →
    RoutePass (itinerary P b) c.short c.long e (c.reduced a R β ω δ₁ r) K (M+1) level →
    OnLines c.m I F G (c.bandsAt a R β ω δ₁ e K r) (target c β 1 z P₀) z.1 →
    bound c a R α β U 1 z P₀ D → bound c a R α β U 1 z P₀ C

end Kirchhoff.Unified.Stage.Bootstrap
