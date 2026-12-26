module

public import Weights.FactorsTrace
public import Weights.FactorsSelection
public import Weights.FactorsDecay
public import Kirchhoff.Cascade.CutAssembly

@[expose] public section

/-!
# A factor box uniform in the band width and the period

The four local templates allow the extra tests to be imposed on a
single fixed box before K and p are chosen. The box controls the two
active pairs and the exact cuts of the continued intersections.
-/

noncomputable section
namespace Kirchhoff.Weights.Coupled

open Cascade Cascade.Factors Cascade.PassiveRoute Cascade.MarkTemplates
open Set Filter Function Topology Metric

variable {p K : ℕ} [NeZero p] {a f g lo hi β E : ℝ}
  {y : Key → Pair} {T : Key → ℝ} {V : Set Key}
  {P : CutAssembly.System a f g β E y T}

def piecesOf (P : CutAssembly.System a f g β E y T) : Family Unit :=
  pieces a β y T (fun _ => CutAssembly.w P) (fun _ => CutAssembly.L P)
    (fun _ => CutAssembly.R P)

def freeF (P : CutAssembly.System a f g β E y T) (z : Profile.Quad) : Prop :=
  let e := Profile.template a f g 0 z
  a*g*z 3 ∉ BoundStates.exceptional (profile β (triple e) (CutAssembly.w P e))

def domain (P : CutAssembly.System a f g β E y T) (V : Set Key) : Set EdgeData :=
  {e | e ∈ CutAssembly.U P ∧ ∀ d, key a d e ∈ V}

/-- All conditions are imposed on closed, four-dimensional factor boxes. -/
structure CutBox (P : CutAssembly.System a f g β E y T) (V : Set Key) (lo hi : ℝ) : Prop where
  pos : 0 < lo
  lower : lo < 1
  upper : 1 < hi
  inside : ∀ z : Profile.Quad, (∀ i, z i ∈ Icc lo hi) →
    ∀ r, Profile.template a f g r z ∈ domain P V
  traces : ∀ z : Profile.Quad, (∀ i, z i ∈ Icc lo hi) → TraceTests a f g β y T z
  free : ∀ z : Profile.Quad, (∀ i, z i ∈ Icc lo hi) → freeF P z

theorem quad_box {Q : Profile.Quad → Prop} (hq : ∀ᶠ z in 𝓝 (fun _ => 1), Q z) :
    ∃ lo hi : ℝ, 0 < lo ∧ lo < 1 ∧ 1 < hi ∧
      ∀ z : Profile.Quad, (∀ i, z i ∈ Icc lo hi) → Q z := by
  obtain ⟨r, hr, h⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hq
  let d := min (1/2) r
  have hd : 0 < d := lt_min (by norm_num) hr
  have hd' : d ≤ 1/2 := min_le_left _ _
  refine ⟨1-d, 1+d, by linarith, by linarith, by linarith, fun z hz => h ?_⟩
  rw [Metric.mem_closedBall, dist_pi_le_iff hr.le]
  intro i
  rw [Real.dist_eq, abs_le]
  have hle : d ≤ r := min_le_right _ _
  constructor <;> linarith [(hz i).1, (hz i).2]

theorem exists_cutBox (ha : 0 < a)
    (hV : ∀ r : Fin 4, V ∈ 𝓝 (key a false (Profile.nominal a f g r)))
    (ht : ∀ᶠ z in 𝓝 (fun _ => 1), TraceTests a f g β y T z)
    (hf : ∀ᶠ z in 𝓝 (fun _ => 1), freeF P z) :
    ∃ lo hi : ℝ, CutBox P V lo hi := by
  have hmem : ∀ᶠ z in 𝓝 (fun _ => 1), ∀ r, Profile.template a f g r z ∈ domain P V := by
    refine eventually_all.mpr fun r => ?_
    have hk (d : Bool) : V ∈ 𝓝 (key a d (Profile.nominal a f g r)) := by
      cases d
      · exact hV r
      · rw [key_nominal ha]
        exact hV _
    have hv : ∀ᶠ z in 𝓝 (fun _ => 1), ∀ d, key a d (Profile.template a f g r z) ∈ V := by
      refine eventually_all.mpr fun d => ?_
      exact ((continuous_key a d).comp (Profile.continuous_template a f g r)).continuousAt
        |>.preimage_mem_nhds (hk d)
    exact (show ∀ᶠ z in 𝓝 (fun _ => 1), Profile.template a f g r z ∈ CutAssembly.U P from
      CutAssembly.template_mem P r).and hv
  obtain ⟨l,u,hl,hl',hu,h⟩ := quad_box (hmem.and (ht.and hf))
  exact ⟨l,u,hl,hl',hu,fun z hz => (h z hz).1,fun z hz => (h z hz).2.1,
    fun z hz => (h z hz).2.2⟩

theorem CutBox.shrink (B : CutBox P V lo hi) {l u : ℝ} (hl : lo ≤ l) (hl' : l < 1)
    (hu : 1 < u) (hu' : u ≤ hi) : CutBox P V l u := by
  have h (z : Profile.Quad) (hz : ∀ i, z i ∈ Icc l u) : ∀ i, z i ∈ Icc lo hi :=
    fun i => Icc_subset_Icc hl hu' (hz i)
  exact ⟨B.pos.trans_le hl, hl', hu, fun z hz => B.inside z (h z hz),
    fun z hz => B.traces z (h z hz), fun z hz => B.free z (h z hz)⟩

/-- The interval for the common ratio and the F factors can lie in
any given neighborhood of one, with its square inside the larger box. -/
theorem CutBox.inner (B : CutBox P V lo hi) {X : Set ℝ} (hX : X ∈ 𝓝 (1:ℝ)) :
    ∃ l u : ℝ, CutBox P V l u ∧ Icc l u ⊆ X ∧ Icc l u ⊆ Ioo lo hi ∧
      ∀ x ∈ Icc l u, ∀ y ∈ Icc l u, x*y ∈ Ioo lo hi := by
  have hh : Ioo lo hi ∈ 𝓝 (1:ℝ) := Ioo_mem_nhds B.lower B.upper
  have h1 : ∀ᶠ z : Profile.Quad in 𝓝 (fun _ => 1), z 0 ∈ X ∩ Ioo lo hi :=
    (continuous_apply (0:Fin 4)).continuousAt.preimage_mem_nhds (inter_mem hX hh)
  have h2 : ∀ᶠ z : Profile.Quad in 𝓝 (fun _ => 1), z 0 * z 1 ∈ Ioo lo hi :=
    ((continuous_apply (0:Fin 4)).mul (continuous_apply 1)).continuousAt.preimage_mem_nhds
      (by simpa using hh)
  obtain ⟨l,u,_,hl,hu,h⟩ := quad_box (h1.and h2)
  have h' : Icc l u ⊆ X ∩ Ioo lo hi := fun x hx => (h (fun _ => x) (fun _ => hx)).1
  have hm := h'.trans inter_subset_right
  have hlu := hl.le.trans hu.le
  refine ⟨l,u,B.shrink (hm (left_mem_Icc.mpr hlu)).1.le hl hu
    (hm (right_mem_Icc.mpr hlu)).2.le, h'.trans inter_subset_left, hm, ?_⟩
  intro x hx y hy
  exact (h ![x,y,x,y] (by intro i; fin_cases i <;> first | exact hx | exact hy)).2

theorem CutBox.maps (_B : CutBox P V lo hi) (d : Bool) : MapsTo (key a d) (domain P V) V :=
  fun _ he => he.2 d

theorem quad_mem {b : Values p} (hb : ∀ i, b i ∈ Icc lo hi) (j : ℕ) :
    ∀ i, Profile.factors b j i ∈ Icc lo hi := by
  intro i
  fin_cases i <;> exact hb _

theorem CutBox.edge (B : CutBox P V lo hi) (ha : 0 < a) {b : Values p}
    (hb : b ∈ box lo hi) (m : ℕ) : edgeData a f g b m ∈ domain P V := by
  rw [Profile.edge_eq ha]
  exact B.inside _ (quad_mem (fun i => Ioo_subset_Icc_self (hb i)) _) _

theorem CutBox.continued (B : CutBox P V lo hi) (ha : 0 < a) (hβ : 0 < β)
    (hy : ContinuousOn y V) (hT : ContinuousOn T V) (hpos : ∀ k ∈ V, 0 < T k)
    (hret : ∀ k ∈ V, Modal.flow β k.2 (y k) (T k) = y k) :
    Continuation (piecesOf P) p a f g lo hi := by
  unfold piecesOf pieces
  refine continuation_of_returns ha hβ (fun b hb => B.edge ha hb) B.maps hy hT hpos hret
    (by simp) (fun _ => (CutAssembly.continuousOn_w P).mono fun _ he => he.1) ?_
  intro s m b hb
  exact (CutAssembly.tails P (B.edge ha hb m).1).1

theorem edge_zero (ha : 0 < a) (f g : ℝ) (b : Values p) (j : ℕ) :
    edgeData a f g b (4*j) = Profile.template a f g 0 (Profile.factors b j) := by
  rw [Profile.edge_eq ha, show 4*j/4 = j by omega,
    show Fin.ofNat 4 (4*j) = 0 from Fin.ext (show 4*j%4 = 0 by omega)]

theorem edge_two (ha : 0 < a) (f g : ℝ) (b : Values p) (j : ℕ) :
    edgeData a f g b (4*j+2) = Profile.template a f g 2 (Profile.factors b j) := by
  rw [Profile.edge_eq ha, show (4*j+2)/4 = j by omega,
    show Fin.ofNat 4 (4*j+2) = 2 from Fin.ext (show (4*j+2)%4 = 2 by omega)]

theorem CutBox.switches (B : CutBox P V lo hi) (ha : 0 < a)
    (hc : Continuation (piecesOf P) p a f g lo hi) :
    SwitchChecks (piecesOf P) p a f g lo hi := by
  intro s b hb j
  have hz := quad_mem (fun i => Ioo_subset_Icc_self (hb i)) j
  constructor
  · have hρ := Profile.localFreq_next ha f g b (4*j) .G
    rw [show 4*j/4 = j by omega] at hρ
    rw [hρ, edge_zero ha]
    exact B.free _ hz
  · have hρ := Profile.localFreq_now ha f g b (4*j+2) .F
    rw [show (4*j+2)/4 = j by omega] at hρ
    apply left_elliptic (hc.regular s _ b hb)
    have h := markTrace_pieces (a := a) (β := β) (y := y) (T := T)
      (fun _ : Unit => CutAssembly.w P) (fun _ => CutAssembly.L P) (fun _ => CutAssembly.R P)
      s false (edgeData a f g b (4*j+2)) (localFreq a f g b (4*j+2) (j,.F))
    apply lt_of_eq_of_lt h
    rw [hρ, edge_two ha]
    exact (B.traces _ hz).elliptic


/-- A compact set of admissible data independent of K, p and the
eventual choice of the periodic factors. -/
theorem CutBox.compact (B : CutBox P V lo hi) (ha : 0 < a) :
    ∃ S : Set EdgeData, IsCompact S ∧ S ⊆ domain P V ∧
      ∀ (p : ℕ) [NeZero p], ∀ b : Values p, (∀ i, b i ∈ Icc lo hi) →
        ∀ m, edgeData a f g b m ∈ S := by
  let C : Set Profile.Quad := Set.Icc (fun _ => lo) (fun _ => hi)
  have hc : IsCompact C := isCompact_Icc
  refine ⟨⋃ r : Fin 4, Profile.template a f g r '' C,
    isCompact_iUnion fun r => hc.image (Profile.continuous_template a f g r), ?_, ?_⟩
  · refine iUnion_subset fun r => ?_
    rintro _ ⟨z,hz,rfl⟩
    exact B.inside z (fun i => ⟨hz.1 i, hz.2 i⟩) r
  · intro p hp b hb m
    rw [Profile.edge_eq ha]
    have hz := quad_mem hb (m/4)
    exact mem_iUnion.mpr ⟨_, _, ⟨fun i => (hz i).1, fun i => (hz i).2⟩, rfl⟩

end Kirchhoff.Weights.Coupled
