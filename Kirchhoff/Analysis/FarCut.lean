module

public import Kirchhoff.Analysis.FarPhysical
public import Kirchhoff.Cascade.FarFamily
public import Kirchhoff.Cascade.TrialEdgeRoute
public import Kirchhoff.Cascade.FourMargins

@[expose] public section

set_option linter.concreteInstances false

/-!
# Blow-up from the four physical cuts

The neighbourhood carrying the endpoint spectral gaps and the common
flight windows is fixed before any exclusions. A width is chosen for
these bounds. The selected array then supplies the same coefficients,
clock, and signed limiting sections in the finite matching construction.
-/

noncomputable section

namespace Kirchhoff.Cascade.CutAssembly

open Set Filter Factors MarkTemplates Modal Modal.Mark
open scoped Topology

variable {a f g β E d D μ : ℝ} {y : Key → Pair} {T : Key → ℝ}
  {B : Fin 4 → Return} {V : Set Key} {P : System a f g β E y T}

/-- Solve on the actual selected coefficients, retaining the same
frequency domain for every residue and every finite truncation. -/
theorem ReturnsOn.physicalInputs [Kirchhoff.Cascade.Growth] [Kirchhoff.Cascade.Speed a] (h : ReturnsOn a f g β E V y T B)
    (hβ : 0 < β) (hE : 0 ≤ E) (ha : 1 < a) (hf : 0 < f) (hfg : f < g)
    (hframe : ∀ r, (P r).b.frame = CutFrame.frame r)
    (hb : Bounds P d D) (hμ : 0 < μ) (hμ' : ∀ r, μ ≤ (P r).μ) :
    Far.PhysicalInputs a f g β E (domain P B d D μ) V y T (fun _ : Unit => w P)
      (fun _ => L P) (fun _ => R P) := by
  intro lo hi hlo _ hhi S _ hs hV hbox
  have hlog := Real.log_pos ha
  have hκ : 0 < Real.log a / 3 := by positivity
  have hk : Real.log a / 3 = Real.log a / 3 := rfl
  have hα : 0 < μ / 8 := by positivity
  refine ⟨D, μ / 8, Real.log a / 3, zero_lt_one.trans_le hb.large,
    hα, hκ, hk, Eventually.of_forall ?_⟩
  intro K _ p _ _ b hsel
  have hS := hbox p b hsel.1
  have hp := (hsel.2.2.2.2.2 (fun _ => ())).2.2.2.1
  have hF := h.realize hframe (zero_lt_one.trans ha) hμ' hs hS hV hp
  have hL := mul_pos hf hlo
  have hU := mul_pos (hf.trans hfg) (zero_lt_one.trans hhi)
  exact ⟨fun _ => (), EdgeSampling.routeInput hF hβ hE ha hα hκ hk (by linarith)
    hL hU hb.pos hb.pos hb.pos hb.pos hsel.2.2.2.1 K⟩

/-- Only the four nominal connections and their physical marked returns
are needed here. Hyperbolicity is tested at the nominal frequencies. -/
theorem nominal_blowup [Kirchhoff.Cascade.Growth] [Speed a] (hβ : β ∈ Ioc 0 (1/2)) (hE : E ∈ Ioc 0 1)
    (ha : 1 < a) (hf : 0 < f) (hfg : f < g)
    (h : ReturnsOn a f g β E V y T B)
    (N : (r : Fin 4) → NominalEdge a f g β E y T r)
    (hframe : ∀ r, (N r).b.frame = CutFrame.frame r)
    (ho : IsOpen V) (hh : ∀ r d i, (key a d (Profile.nominal a f g r)).2 i ≠ 0)
    (hB : ∀ r d i, MarkedFrames.Block
      (Cut.endpointTable β E a r (pair r) B y d (nominalRates a f g r) i)) :
    GevreyStrengthened β E := by
  have ha' := zero_lt_one.trans ha
  obtain ⟨P,hP⟩ := continue_system N ha' h.near h.continuous h.duration h.section_mem h.returns
  have hframe' : ∀ r, (P r).b.frame = CutFrame.frame r := fun r => by
    rw [(hP r).1, hframe]
  obtain ⟨d,D,hb⟩ := bounds P
  obtain ⟨W,hw,_,_,hm⟩ := spectral_neighborhood P ha' h.near ho h.continuous
    (fun k hk => (h.branch k hk).1) hh hB
  obtain ⟨μ,hμ,hμ',hdom⟩ := hb.domain_near (B := B) hw hm
  exact Far.physical_blowup hβ hE ha hf hfg hdom h.near h.continuous h.duration h.pos
    h.section_mem h.returns (fun _ => (continuousOn_w P).mono domain_subset)
    (fun _ _ he => tails P (domain_subset he))
    (h.physicalInputs hβ.1 hE.1.le ha hf hfg hframe' hb hμ hμ')

end Kirchhoff.Cascade.CutAssembly
