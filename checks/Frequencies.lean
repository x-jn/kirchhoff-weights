module

import Solution

/-!
# Frequency selection and physical periods

These tests use one certified chain for the three exclusions. They
also check both cut clocks, the order of the choices and the
specialization of the waiting family to zero damping.
-/

namespace FrequencyChecks

open Kirchhoff Kirchhoff.Weights
open Slow Slow.Chain Slow.Chain.Pattern Cascade Cascade.Factors
open Certificate (allRows)
open Filter Topology Set Coupled

set_option maxRecDepth 4096

/-- The common quotient, relative gap, trace tests and absence of a
nontrivial solution vanishing at both ends hold for one array. The
periods at all long marks have the same normalized mean. -/
theorem band_tests :
    ∃ ε > (0:ℝ), ∃ (D : Paired allRows ε) (M : Marks allRows ε D.endpoints)
      (P : CutAssembly.System (dilation ε) 1 (18/5) (1/2000) (1001/2000) M.y M.T),
      NominalTests M P ∧ ∀ K p : ℕ, ∀ [NeZero p], 2*K+6 < p → ∃ z : Param p,
      let a := dilation ε
      let b := Coupled.factors z
      let A := Ω a 1 (18/5) b
      Function.Periodic (χ z) p ∧
      (∀ l, A (l,.G) / A (l,.F) = Real.exp (z none) * (18/5)) ∧
      (∃ η : ℝ, 0 < η ∧ ∀ i j : Label, i ≠ j → η * A i ≤ |A i - A j|) ∧
      (∀ i s, s/2 ∈ bands K i → ∀ q : ℚ,
        Elliptic.tr ((itinerary P b).U i (halfMark s)) ≠ 2 * Real.cos (Real.pi * q)) ∧
      (∀ i m, m ∈ bands K i → ∀ x v,
        BoundStates.Solves (path P b m).c (A i / a^(m/4)) x v →
        Tendsto (fun t => (x t,v t)) atBot (𝓝 0) →
        Tendsto (fun t => (x t,v t)) atTop (𝓝 0) → ∀ t, x t = 0 ∧ v t = 0) ∧
      ∃ c : ℝ, ∀ j, let e := path P b (4*j)
        (Old.Period.ofPhysical e.P e.S).meanValue = c := by
  obtain ⟨_,_,h⟩ := certified_factors
  obtain ⟨ε,he,_,_,D,_,_,M,_,P,_,_,_,_,ht,F,Q,X,L,_,_,lo,hi,_,B,hX,_⟩ := h.exists
  refine ⟨ε,he,D,M,P,ht,?_⟩
  intro K p hne hp
  obtain ⟨z,_,hper,_,hχ,hsep,hn,hd,_,_,hm⟩ := frequency_lemma B L hX hp
  exact ⟨z,hper,fun j => (hχ j).2.2,hsep,hn,hd,(common F anchor (Real.exp (z none))).meanValue,hm⟩

section
open MarkTemplates Directions
variable {p K : ℕ} [NeZero p] {z : Param p} {a f g β E lo hi : ℝ}
    {T : Key → ℝ} {y : Key → MarkTemplates.Pair} {V : Set Key}
    {P : CutAssembly.System a f g β E y T}

/-- Check both limits and the time orientation of the two half stays. -/
theorem native_endpoints (B : CutBox P V lo hi) (H : Chosen (piecesOf P) a f g lo hi K z)
    (m : ℕ) (i : Label) :
    let e := edgeData a f g (Coupled.factors z) m
    let r := itinerary P (Coupled.factors z)
    let ρ := localFreq a f g (Coupled.factors z) m i
    let s := nativeStep P e ρ
    firstStep P e ρ = (duration a T false e,r.U i m) ∧
    lastStep P e ρ = (duration a T true e,r.U i (m+1)) ∧
    (∀ n : ℕ, s (-((n+1 : ℕ):ℤ)) = adjugate (r.A i (2*m) n)) ∧
    s 0 = r.flight i m ∧ ∀ n : ℕ, s ((n:ℤ)+1) = r.A i (2*m+1) n := by
  have he := (B.edge (zero_lt_one.trans H.grows) H.box_mem m).1
  exact ⟨(itinerary_limits P H he i).1,(itinerary_limits P H he i).2,itinerary_steps P he i⟩

end

section
open MarkTemplates Directions Unified.Select Metric Modal.Mark
open CutReference (Four MovingMarks Room)

variable {a f g β E δ D R : ℝ} {V : Set Key} {B : Fin 4 → Return}
    {y : Key → MarkTemplates.Pair} {T : Key → ℝ} {P : CutAssembly.System a f g β E y T}
    {m : MovingMarks β E B V y T} {X : Four m P} {p M : ℕ} [NeZero p]
    {w : Label → ℝ} {q : ℝ × ℝ}

/-- At a displaced reading both endpoints use the physical frequencies
and the same parameter as the cut. -/
theorem displaced_endpoints (H : Room X δ D)
    (ha : 0 < a) (hf : 0 < f) (hfg : f < g) (hR : 0 < R)
    (hz : actualQuad a f g w R M ∈ closedBall (1 : Profile.Quad) δ)
    (hq : q ∈ closedBall (β,E) δ) (b : Values p) (i : Label) :
    let j := Fin.ofNat 4 M
    let u := (q,physicalRates w R a M)
    let ρ := Unified.Select.scaled w R a (M/4) i
    (Unified.Select.physical (models X) a f g b w R M i).period q =
      ofPairOp ((nativePeriod m P j false u).U ρ) ∧
    (Unified.Select.physical (targetModels X) a f g b w R M i).period q =
      ofPairOp ((nativePeriod m P j true u).U ρ) := by
  have h := cell_periods H ha hf hfg hR hz hq b i
  exact ⟨h.1,h.2.1⟩

end

section
open Metric
open CutReference (MovingMarks rates)

variable {ε : ℝ} {D : Paired allRows ε} {M : Marks allRows ε D.endpoints}
    {P : CutAssembly.System (dilation ε) 1 (18/5) (1/2000) (1001/2000) M.y M.T}

/-- The return chart and a positive rate are fixed before the band width. -/
theorem common_chart (ht : NominalTests M P) (hf : ∀ r, (P r).b.frame = CutFrame.frame r)
    (m : MovingMarks (1/2000) (1001/2000) M.B M.V M.y M.T) {δ : ℝ} (hd : 0 < δ) :
    ∃ F : (M.B 0).Family, ∃ r C d B μ : ℝ, 0 < r ∧ r < δ/2 ∧ 1 < C ∧ 0 < μ ∧
      ∀ K p : ℕ, ∀ [NeZero p], 2*K+6 < p → ∃ z : Param p,
        let a := dilation ε
        let b := Coupled.factors z
        let Q := closedBall anchor r
        let R := reference F Q a z
        R.Regular C ∧ PassiveRoute.Prepared (itinerary P b) K ∧
        (∀ q : Q, ∀ j, let t := Profile.factors b j
          nativePeriod m P 0 false (q.val,rates a 1 (18/5) 0 t) = R.outOrbit j q ∧
          nativePeriod m P 3 true (q.val,rates a 1 (18/5) 3 t) = R.inOrbit j q) ∧
        ∀ ν : ℝ, 0 < ν → ν ≤ μ → CutAssembly.selectedFamily P M.B d B ν b hf := by
  obtain ⟨F,r,C,d,B,μ,lo,hi,hr,hrδ,hC,hμ,_,_,_,_,_,_,hs⟩ := prepared_family ht hf m hd
  refine ⟨F,r,C,d,B,μ,hr,hrδ,hC,hμ,?_⟩
  intro K p hp hsize
  obtain ⟨z,_,hR,hT,hj,_,hs'⟩ := hs K p hsize
  exact ⟨z,hR,hT,hj,hs'⟩

end

section
open Unified.Select

/-- The width precedes the period, the frequency array and the rounding scale.
The very same array admits bounded displacements. -/
def physical_windows (γ φ : ℝ → ℝ) : Prop :=
    ∃ a : ℝ, 1 < a ∧ a < 2 ∧ ∃ A L θ : ℝ, ∃ k : ℕ,
      1 ≤ A ∧ 0 < θ ∧ θ < 1 ∧ 1 ≤ k ∧ A ≤ a ^ (k-1) ∧
      Damping.Waits.Admissible γ φ a A θ k ∧
      ∀ᶠ μ in 𝓝[>] (0:ℝ), 0 < μ ∧
        ∀ Z ρ : ℝ, 0 < Z → ∀ᶠ K : ℕ in atTop,
          Damping.Transfer.Width a L⁻¹ (max A L) Z ρ θ (μ/4) K ∧
          ∀ (p : ℕ) [NeZero p], 2*K+6 < p → ∃ z : Param p,
            let W := Ω a 1 (18/5) (Coupled.factors z)
            Function.Periodic (χ z) p ∧
            (∀ l, W (l,.G) / W (l,.F) = Real.exp (z none) * (18/5)) ∧
            (∀ᶠ N : ℕ in atTop, 1 ≤ (N:ℝ) ∧ ∃ e : Label ↪ ℕ,
              (∀ i, e i = Frequencies.index N W i) ∧
              (∀ i, Kirchhoff.freq (e i) = (Frequencies.ω N W i : ℝ)) ∧
              ReadingBounds γ φ a N A L k (fun i => Kirchhoff.freq (e i))) ∧
            ∀ D : ℝ, ∀ᶠ R : ℝ in atTop, ∀ w : Label → ℝ,
              (∀ i, |w i - R * W i| ≤ D) → ∀ i y, |y - w i| ≤ 1 →
                1 ≤ y ∧ y ≤ A * Damping.Waits.freq R a i.1 ∧
                Damping.Waits.freq R a i.1 ≤ L * y ∧
                ∀ m, i ∈ activeAt m → y ≤ A * Damping.Waits.freq R a (m/4)

theorem schedules {γ φ : ℝ → ℝ} (hγ : Damping.RegularDamping γ) (hφ : Damping.Weight φ)
    (hfin : Damping.Converges γ φ) : physical_windows γ φ := by
  unfold physical_windows
  obtain ⟨ε,_,ha,h₂,D,M,P,_,_,_,hf',m,X,δ,J,H,F,r,C,d,D₀,lo,hi,_,_,_,_,_,_,_,_,
    A,hA,θ,hθ,ht,_,k,hk,hshift,had,hb,hs⟩ :=
      certified_width hγ hφ hfin
  refine ⟨dilation ε,ha,h₂,A,max 1 ((1:ℝ)*lo/2)⁻¹,θ,k,hA,hθ,ht,hk,hshift,had,?_⟩
  filter_upwards [hs] with μ hm
  refine ⟨hm.1,?_⟩
  intro Z ρ hZ
  filter_upwards [hm.2.2 Z ρ hZ] with K hK
  refine ⟨hK.1,?_⟩
  intro p hp hsize
  obtain ⟨z,hz,_⟩ := hK.2 p hsize
  exact ⟨z,Coupled.periodic z,fun l => by simpa only [div_one] using hz.chosen.quotient l,
    hb.rounded hz.chosen,hb.points hz.chosen⟩

theorem undamped_windows {φ : ℝ → ℝ} (hw : IsWeight φ) (hf : FiniteWeight φ) :
    physical_windows (fun _ => 0) φ := by
  have hfin : Damping.Converges (fun _ => 0) φ := by
    rw [Threshold.converges_iff_profile,Threshold.profile_zero]
    exact hf
  exact schedules Threshold.zero_regular (Threshold.weight_iff.mpr hw) hfin

end

#print axioms Kirchhoff.Weights.Coupled.frequency_lemma
#print axioms Kirchhoff.Weights.Coupled.itinerary_limits
#print axioms Kirchhoff.Weights.Coupled.itinerary_steps
#print axioms Kirchhoff.Unified.Select.cell_periods
#print axioms Kirchhoff.Weights.Coupled.prepared_family
#print axioms Kirchhoff.Unified.Select.certified_width
#print axioms band_tests
#print axioms native_endpoints
#print axioms displaced_endpoints
#print axioms common_chart
#print axioms physical_windows
#print axioms schedules
#print axioms undamped_windows

end FrequencyChecks
