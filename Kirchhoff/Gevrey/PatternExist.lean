module

public import Kirchhoff.Gevrey.Pattern
public import Kirchhoff.Analysis.GenerationBlowup
public import Kirchhoff.CertifiedConnections

@[expose] public section

/-!
# Nonresonant physical patterns at every width

The frequency box and all the constants needed in the far estimates are
fixed before the width. Only frequency selection and the actual four
connections are used from the earlier construction.
-/

noncomputable section
namespace Kirchhoff.Gevrey
open Cascade Cascade.CutAssembly Cascade.Factors Cascade.MarkTemplates
open Modal Modal.Mark Set Filter
open scoped Topology

variable {a f g β E : ℝ} {y : Key → Pair} {T : Key → ℝ}
  {B : Fin 4 → Return} {V : Set Key}

/-- A common coarse box can be used with all band widths. -/
def Supply (p β E : ℝ) :=
  ∃ b : Box, b.β = β ∧ b.E = E ∧ b.shift.p = p ∧ ∀ K : ℕ, 0 < K → Nonempty (Pattern b K)

theorem supply_of_nominal {p : ℝ} (hp : 1 < p) (hu : a < 18/5)
    (hβ : β ∈ Ioc 0 (1/2)) (hE : E ∈ Ioc 0 1)
    (ha : 1 < a) (hf : 0 < f) (hfg : f < g)
    (h : ReturnsOn a f g β E V y T B)
    (N : (r : Fin 4) → NominalEdge a f g β E y T r)
    (hframe : ∀ r, (N r).b.frame = CutFrame.frame r)
    (ho : IsOpen V) (hh : ∀ r d i, (key a d (Profile.nominal a f g r)).2 i ≠ 0)
    (hB : ∀ r d i, MarkedFrames.Block
      (Cut.endpointTable β E a r (pair r) B y d (nominalRates a f g r) i)) :
    Supply p β E := by
  let _ : Growth := Growth.ofBounds ha hu
  let _ : Speed a := ⟨rfl⟩
  have ha' := zero_lt_one.trans ha
  obtain ⟨P,hP⟩ := continue_system N ha' h.near h.continuous h.duration h.section_mem h.returns
  have hframe' : ∀ r, (P r).b.frame = CutFrame.frame r := fun r => by
    rw [(hP r).1, hframe]
  obtain ⟨d,D,hb⟩ := bounds P
  obtain ⟨W,hw,_,_,hm⟩ := spectral_neighborhood P ha' h.near ho h.continuous
    (fun k hk => (h.branch k hk).1) hh hB
  obtain ⟨μ,hμ,hμ',hdom⟩ := hb.domain_near (B := B) hw hm
  obtain ⟨lo,hi,hlo,hl,hh,S,_hc,hs,hkeys,hbox⟩ := compact_box ha' f g hdom h.near
  obtain ⟨shift,hp₀,hshift,hg⟩ := Scale.choose_shift ha hp
  have hL := mul_pos hf hlo
  have hU := mul_pos (hf.trans hfg) (zero_lt_one.trans hh)
  let box₀ : Box := ⟨β,E,a,f,g,f*lo,g*hi,d,D,μ,shift,hβ,hE,ha,hf,hfg,hL,hU,hb.pos,
    zero_lt_one.trans_le hb.large,hμ,hshift,hg⟩
  refine ⟨box₀,rfl,rfl,hp₀,?_⟩
  intro K hK
  let _ : NeZero (2*K+7) := ⟨(Parameters.period K).2.ne'⟩
  have hlog := Real.log_pos ha
  have hκ : 0 < Real.log a / 3 := by positivity
  obtain ⟨b,hsel⟩ := select_box (w := fun _ : Unit => w P)
    (L := fun _ => L P) (R := fun _ => R P)
    (Parameters.period K).1 ha (show 0 < μ / 8 by positivity) hκ rfl hβ.1 hE.1 hf hfg hlo
    (hl.trans hh) (hbox _) hkeys h.continuous h.duration h.pos h.section_mem h.returns
    (fun _ => (continuousOn_w P).mono (hs.trans domain_subset))
    (fun _ i b hb' => tails P (domain_subset (hs (hbox _ b hb' i))))
  obtain ⟨hb',_,_,hfreq,hsep,hroute⟩ := hsel
  obtain ⟨_,hp,_,hU',_⟩ := hroute (fun _ => ())
  have hF := h.realize hframe' ha' hμ' hs (hbox _ b hb') hkeys hU'
  exact ⟨⟨hK,2*K+7,b,_,_,_,_,_,_,_,_,_,_,_,hF,hp,hfreq,hsep⟩⟩

theorem supply {p : ℝ} (hp : 1 < p) : Supply p (1/2000) (1001/2000) := by
  obtain ⟨_, _, h⟩ := Slow.Chain.Pattern.certified_connections
  obtain ⟨ε, _, _, _, D, _, _, M, N, _, _, _, hf, _⟩ := h.exists
  exact supply_of_nominal hp D.choices.below (by norm_num [Set.mem_Ioc]) (by norm_num [Set.mem_Ioc])
    D.choices.grows one_pos (by norm_num) M.returnsOn N hf M.isOpen
    D.choices.endpoint_nonzero (M.endpoint_block D)

end Kirchhoff.Gevrey
