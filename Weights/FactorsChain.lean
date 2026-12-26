module

public import Weights.FactorsBand
public import Weights.FactorsSystem
public import Weights.FactorsNominal
public import Weights.CutOpen

@[expose] public section

/-!
# From one tested chain to the periodic array

The neighborhood is obtained before selecting the band width and the
period. Both the frequencies and the full physical itinerary are then
selected for the same continued cuts.
-/

noncomputable section
namespace Kirchhoff.Weights.Coupled

open Cascade Cascade.Factors Cascade.PassiveRoute Cascade.MarkTemplates
open Set Filter Function Topology

variable {p K : ℕ} [NeZero p] {a f g lo hi β E : ℝ}
  {y : Key → Pair} {T : Key → ℝ} {V : Set Key}
  {P : CutAssembly.System a f g β E y T}

def path (P : CutAssembly.System a f g β E y T) (b : Values p) : ℕ → Piece :=
  sequence (piecesOf P) a f g b (fun _ => ())

def itinerary (P : CutAssembly.System a f g β E y T) (b : Values p) : HalfStay.Route :=
  route a f g b (path P b)

theorem path_joined (P : CutAssembly.System a f g β E y T) (ha : 0 < a) (b : Values p) :
    Joined a (path P b) := by
  unfold path piecesOf pieces
  exact joined _ _ _ _ ha (by simp)

theorem CutBox.select (B : CutBox P V lo hi) (hp : 2*K+6 < p)
    (ha : 1 < a) (hf : 0 < f) (hfg : f < g) (hβ : 0 < β)
    (hy : ContinuousOn y V) (hT : ContinuousOn T V) (hpos : ∀ k ∈ V, 0 < T k)
    (hret : ∀ k ∈ V, Modal.flow β k.2 (y k) (T k) = y k) :
    ∃ z : Param p, Chosen (piecesOf P) a f g lo hi K z := by
  have ha₀ := zero_lt_one.trans ha
  have hc := B.continued (p := p) ha₀ hβ hy hT hpos hret
  exact Coupled.choose hp ha hf hfg B.pos B.lower B.upper hc family_local (B.switches ha₀ hc)

variable {z : Param p}

theorem prepared (H : Chosen (piecesOf P) a f g lo hi K z) :
    Prepared (itinerary P (factors z)) K :=
  H.prepare (fun _ => ()) (path_joined P (zero_lt_one.trans H.grows) _)

theorem CutBox.physical (B : CutBox P V lo hi)
    (H : Chosen (piecesOf P) a f g lo hi K z)
    (hpos : ∀ k ∈ V, 0 < T k)
    (hsec : ∀ k ∈ V, y k ∈ Modal.Mark.sectionSet β E 0)
    (hret : ∀ k ∈ V, Modal.flow β k.2 (y k) (T k) = y k) :
    let b := factors z
    let r := itinerary P b
    let X := path P b
    r.U = physicalPeriods a f g b (coeffAt β a f g b y) (physicalDuration a f g b T) ∧
    Aligned a f g β E b y T (fun m => CutAssembly.w P (edgeData a f g b m))
      (fun m => (X m).L) (fun m => (X m).R) ∧
    ∀ i m j k, r.transfer i (2*m+1) k * r.transfer i (2*m) j =
      PassiveTransfer.euclidean (X m).c (localFreq a f g b m i) ((X m).L j) ((X m).R k) := by
  intro b r X
  have ha := zero_lt_one.trans H.grows
  have he := B.edge ha H.box_mem
  have ht := physicalDuration_pos ha he B.maps hpos
  have hx := fun m => CutAssembly.tails P (he m).1
  refine ⟨?_, ?_, (path_joined P ha b).edge_transfer (fun m => H.regular () m) f g b⟩
  · unfold r itinerary path piecesOf pieces
    exact route_periods _ _ _ _ ha (by simp) ht
  · exact SignLifts.align b (fun m => CutAssembly.w P (edgeData a f g b m))
      (fun m => CutAssembly.L P (edgeData a f g b m))
      (fun m => CutAssembly.R P (edgeData a f g b m))
      (fun m => hsec _ (atMark_mem he B.maps m)) (physical_period he B.maps hret)
      (fun m => (hx m).1) (fun m => (hx m).2)

section Nominal

open Slow Slow.Chain Slow.Chain.Pattern Certificate.Symbolic

variable {w : AllRows} {ε : ℝ} {D : Paired w ε} {M : Marks w ε D.endpoints}
  {P : CutAssembly.System (dilation ε) 1 (18/5) (1/2000) (1001/2000) M.y M.T}

theorem nearby_free (h : NominalTests M P) :
    ∀ᶠ z in 𝓝 (fun _ => 1), freeF P z := by
  let a := dilation ε
  let e := Profile.nominal a 1 (18/5) 0
  have hh (d : Bool) : 2 < markTrace a (1/2000) M.y M.T d e (a * (18/5)) := by
    unfold e a
    rw [trace_nominal M 0 d (by cases d <;> decide)]
    cases d
    · exact h.left
    · exact h.right
  have hn := CutOpen.on_triple P (CutAssembly.nominal_mem P 0) hh h.free
  have hc : Continuous (fun z => (Profile.template a 1 (18/5) 0 z, a * (18/5) * z 3)) :=
    (Profile.continuous_template a 1 (18/5) 0).prodMk (continuous_const.mul (continuous_apply 3))
  have ht := hc.tendsto (fun _ => 1)
  simp only [mul_one] at ht
  exact (ht.eventually hn).mono fun _ hz => hz.not_exceptional

/-- The whole choice uses the additional tests on one single chain. -/
theorem chain_box (h : NominalTests M P) : ∃ lo hi : ℝ, CutBox P M.V lo hi :=
  exists_cutBox (zero_lt_one.trans D.choices.grows) M.near (nearby_traces M h) (nearby_free h)

theorem chain_select (B : CutBox P M.V lo hi) (hp : 2*K+6 < p) :
    ∃ z : Param p, Chosen (piecesOf P) (dilation ε) 1 (18/5) lo hi K z :=
  B.select hp D.choices.grows zero_lt_one (by norm_num) (by norm_num)
    M.continuous M.duration M.pos M.returns

/-- The unreduced quantifier order in the frequency lemma. The final
box can be taken inside any prescribed neighborhood of one. -/
theorem chain_factors (h : NominalTests M P) {X : Set ℝ} (hX : X ∈ 𝓝 (1:ℝ)) :
    ∃ L U lo hi : ℝ, CutBox P M.V L U ∧ CutBox P M.V lo hi ∧ Icc lo hi ⊆ X ∧
      Icc lo hi ⊆ Ioo L U ∧ (∀ x ∈ Icc lo hi, ∀ y ∈ Icc lo hi, x*y ∈ Ioo L U) ∧
      ∀ K (p : ℕ) [NeZero p], 2*K+6 < p → ∃ z : Param p,
        Chosen (piecesOf P) (dilation ε) 1 (18/5) lo hi K z ∧
        Periodic (χ z) p ∧ Real.exp (z none) ∈ X ∧
        (∀ j, χ z j ∈ X ∧ Real.exp (z none) * χ z j ∈ X) ∧
        PassiveRoute.Prepared (itinerary P (factors z)) K := by
  obtain ⟨L,U,B⟩ := chain_box h
  obtain ⟨l,u,B',hx,hl,hm⟩ := B.inner hX
  refine ⟨L,U,l,u,B,B',hx,hl,hm,?_⟩
  intro K p hp hsize
  obtain ⟨z,H⟩ := chain_select B' hsize
  refine ⟨z,H,Coupled.periodic z,hx (Ioo_subset_Icc_self H.ratio),?_,prepared H⟩
  intro j
  have hf : χ z j ∈ Ioo l u := H.box_mem _
  have hg := H.box_mem (Fin.ofNat p j,.G)
  rw [common_ratio] at hg
  exact ⟨hx (Ioo_subset_Icc_self hf),hx (Ioo_subset_Icc_self hg)⟩

end Nominal

end Kirchhoff.Weights.Coupled
