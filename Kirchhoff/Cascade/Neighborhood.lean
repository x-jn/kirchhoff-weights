module

public import Kirchhoff.Cascade.Choices
public import Kirchhoff.Cascade.FactorBox
public import Kirchhoff.Dynamics.Lift
public import Kirchhoff.Dynamics.SmoothFlow
public import Mathlib.Tactic.FinCases
public import Mathlib.Topology.Piecewise

@[expose] public section

/-!
# Spectator parameters from active modal trajectories

For a positive offset, the finite-dimensional unforced flow produces positive
bounded coefficients. Smooth dependence gives joint continuity on any region
of continuous initial states and frequencies. These facts supply the analytic
inputs for choosing the periodic factors on all passive bands.
-/

noncomputable section

namespace Kirchhoff.Cascade.Factors

open Modal Set Function Filter
open scoped Topology

variable {ι κ σ A : Type*} [Fintype ι] [Fintype κ]
variable {β a f g lo hi : ℝ} {p K : ℕ} [NeZero p]

/-- Physical coefficient along the finite modal trajectory from `z`. -/
def profile (β : ℝ) (h : ι → ℝ) (z : State ι) (t : ℝ) : ℝ := coeff β (flow β h z t)

theorem profile_continuous (β : ℝ) (h : ι → ℝ) (z : State ι) :
    Continuous (profile β h z) :=
  (contDiff_coeff (ι := ι) β 1).continuous.comp (contDiff_flow β h z).continuous

theorem continuous_profile [TopologicalSpace A] {h : A → ι → ℝ} {z : A → State ι}
    (β : ℝ) (hh : Continuous h) (hz : Continuous z) :
    Continuous (uncurry (fun x => profile β (h x) (z x))) := by
  have hparam : Continuous (fun y : A × ℝ => (((β, h y.1), z y.1), y.2)) :=
    ((continuous_const.prodMk (hh.comp continuous_fst)).prodMk
      (hz.comp continuous_fst)).prodMk continuous_snd
  exact (contDiff_coeff (ι := ι) β 1).continuous.comp
    ((contDiff_flow_joint (ι := ι)).continuous.comp hparam)

theorem profile_pos (hβ : 0 < β) (h : ι → ℝ) (z : State ι) (t : ℝ) :
    0 < profile β h z t := by
  unfold profile coeff
  exact add_pos_of_pos_of_nonneg hβ (Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem profile_bound (hβ : 0 < β) (h : ι → ℝ) (z : State ι) (t : ℝ) :
    |profile β h z t| ≤ β + energy β z / β := by
  rw [abs_of_pos (profile_pos hβ h z t), profile, coeff]
  refine add_le_add le_rfl ((le_div_iff₀ hβ).mpr ?_)
  have he := energy_flow β h z t
  have hv : 0 ≤ ∑ i, (flow β h z t).2 i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hs := sq_nonneg (∑ i, (flow β h z t).1 i ^ 2)
  unfold energy at *
  linarith

theorem profile_of_sign_dilate (β d : ℝ) (h : ι → ℝ) (z : State ι) {e : ι → ℝ}
    (he : ∀ i, e i ^ 2 = 1) :
    profile β (d⁻¹ • h) (reflectPairs e z) = fun t => profile β h z (t / d) := by
  funext t
  rw [profile, profile, flow_reflect he, coeff_reflect he, flow_dilate, inv_mul_eq_div]

/-- The coefficient depends on the profile family only through its active
frequencies and marked initial state. -/
def profiles (β : ℝ) (ω : σ → EdgeData → ι → ℝ) (z : σ → EdgeData → State ι)
    (s : σ) (e : EdgeData) := profile β (ω s e) (z s e)

theorem continuous_on_box [TopologicalSpace A] {S : Set EdgeData} {F : EdgeData → A}
    (hbox : ∀ b : Values p, b ∈ box lo hi → ∀ m, edgeData a f g b m ∈ S)
    (hF : ContinuousOn F S) (m : ℕ) :
    Continuous (fun b : box (p := p) lo hi => F (edgeData a f g b.val m)) :=
  hF.comp_continuous ((continuous_edgeData a f g m).comp continuous_subtypeVal)
    (fun b => hbox b.val b.property m)

theorem continuous_profiles_on_box {S : Set EdgeData}
    {ω : σ → EdgeData → ι → ℝ} {z : σ → EdgeData → State ι} (β : ℝ)
    (hbox : ∀ b : Values p, b ∈ box lo hi → ∀ m, edgeData a f g b m ∈ S)
    (hω : ∀ s, ContinuousOn (ω s) S) (hz : ∀ s, ContinuousOn (z s) S)
    (s : σ) (m : ℕ) :
    Continuous (uncurry (fun b : box (p := p) lo hi =>
      profiles β ω z s (edgeData a f g b.val m))) :=
  continuous_profile β (continuous_on_box hbox (hω s) m) (continuous_on_box hbox (hz s) m)

theorem choose_modal_factors [Finite σ] {S : Set EdgeData}
    (hp : 2 * K + 6 < p) (ha : 1 < a) (hf : 0 < f) (hfg : f < g) (hβ : 0 < β)
    (hlo : 0 < lo) (hhi : lo < hi)
    (hbox : ∀ b : Values p, b ∈ box lo hi → ∀ m, edgeData a f g b m ∈ S)
    (ω : σ → EdgeData → ι → ℝ) (z : σ → EdgeData → State ι) (T : σ → EdgeData → ℝ)
    (ν : σ → EdgeData → κ → ℝ) (w : σ → EdgeData → State κ)
    (hω : ∀ s, ContinuousOn (ω s) S) (hz : ∀ s, ContinuousOn (z s) S)
    (hT : ∀ s, ContinuousOn (T s) S) (hν : ∀ s, ContinuousOn (ν s) S)
    (hw : ∀ s, ContinuousOn (w s) S) (ht : ∀ s e, e ∈ S → 0 < T s e) :
    ∃ b : Values p, b ∈ box lo hi ∧
      Excludes a f g K b (profiles β ω z) T (profiles β ν w) ∧
      Injective (Ω a f g b) ∧
      (∀ i : Label, f * lo * a ^ i.1 ≤ Ω a f g b i ∧ Ω a f g b i ≤ g * hi * a ^ i.1) ∧
      ∃ η : ℝ, 0 < η ∧ ∀ i j : Label, i ≠ j →
        η * max (Ω a f g b i) (Ω a f g b j) ≤ |Ω a f g b i - Ω a f g b j| := by
  exact choose_band_factors hp ha hf hfg hlo hhi (profiles β ω z) T (profiles β ν w)
    (continuous_profiles_on_box β hbox hω hz)
    (fun s => continuous_on_box hbox (hT s))
    (continuous_profiles_on_box β hbox hν hw)
    (fun s m b hb => ht s _ (hbox b hb m))
    (fun _ _ _ _ t _ => profile_pos hβ _ _ t)
    (fun _ _ _ _ t => profile_pos hβ _ _ t)
    (fun s m b _ => ⟨β + energy β (w s (edgeData a f g b m)) / β,
      profile_bound hβ _ _⟩)

open Letter

/-- Ordered frequencies at the source (false) or target (true) of an edge. -/
def endpoint (dst : Bool) (e : EdgeData) : Fin 2 → ℝ :=
  let w := if dst then e.2.2 else e.2.1
  ![w.1, w.2]

/-- Two active source modes, followed by the new mode on a switch. A planar
edge uses the invariant subsystem with last pair identically zero. -/
def triple (e : EdgeData) : Fin 3 → ℝ :=
  ![e.2.1.1, e.2.1.2, if e.1 = 0 then e.2.2.1 else e.2.2.2]

theorem continuous_endpoint (d : Bool) : Continuous (endpoint d) := by
  apply continuous_pi
  intro i
  cases d <;> fin_cases i <;> simp [endpoint] <;> fun_prop

theorem continuous_triple : Continuous triple := by
  apply continuous_pi
  intro i
  fin_cases i
  · exact continuous_snd.fst.fst
  · exact continuous_snd.fst.snd
  · have h : IsClopen {e : EdgeData | e.1 = 0} :=
      (isClopen_discrete ({0} : Set (Fin 4))).preimage continuous_fst
    exact Continuous.if (p := fun e : EdgeData => e.1 = 0)
      (by simp [h.frontier_eq]) continuous_snd.snd.fst continuous_snd.snd.snd

/-- On a planar edge the additional coordinate of `triple` carries no initial
state. The coefficient is exactly that of the two-mode solution. -/
theorem profile_triple_lift (β : ℝ) (e : EdgeData) (z : State (Fin 2)) :
    profile β (triple e) (liftState (Fin.castSuccEmb : Fin 2 ↪ Fin 3) z) =
      profile β (endpoint false e) z := by
  have he : ∀ i : Fin 2, triple e (Fin.castSuccEmb i) = endpoint false e i := by
    intro i
    fin_cases i <;> rfl
  funext t
  rw [profile, profile, flow_lift _ he, coeff_liftState]

/-- Original phase frequencies at mark `m`. -/
def markFreq (a f g : ℝ) (b : Values p) (m : ℕ) : Fin 2 → ℝ :=
  ![Ω a f g b ((m+3)/4,F), Ω a f g b ((m+1)/4,G)]

theorem endpoint_half (a f g : ℝ) (b : Values p) (r : ℕ) :
    endpoint (decide (r % 2 = 1)) (edgeData a f g b (r / 2)) =
      (a ^ (r / 2 / 4))⁻¹ • markFreq a f g b (halfMark r) := by
  by_cases h : r % 2 = 1
  · rw [show halfMark r = r / 2 + 1 by unfold halfMark; omega, decide_eq_true h]
    funext i
    fin_cases i <;> rfl
  · rw [show halfMark r = r / 2 by unfold halfMark; omega, decide_eq_false h]
    funext i
    fin_cases i <;> rfl

/-- Coefficient along the two-mode trajectory through the marked phase. -/
def markProfiles (β a f g : ℝ) (b : Values p) (y : ℕ → State (Fin 2)) (m : ℕ) :=
  profile β (markFreq a f g b m) (y m)

/-- Sign lifts of a common marked phase give precisely the same coefficient.
The normalized physical period is scaled by that edge's time unit. -/
theorem common_modal (β a f g : ℝ) (b : Values p) (dst : σ → Bool)
    (z : σ → EdgeData → State (Fin 2)) (T : σ → EdgeData → ℝ)
    (y : ℕ → State (Fin 2)) (τ : ℕ → ℝ) (ht : ∀ m, 0 < τ m)
    (hmatch : ∀ r : ℕ,
      let e := edgeData a f g b (r / 2)
      ∃ s : σ, dst s = decide (r % 2 = 1) ∧ T s e = a ^ (r / 2 / 4) * τ (halfMark r) ∧
        ∃ v : Fin 2 → ℝ, (∀ j, v j ^ 2 = 1) ∧ z s e = reflectPairs v (y (halfMark r))) :
    (∀ m, Continuous (markProfiles β a f g b y m)) ∧ (∀ m, 0 < τ m) ∧
    ∀ r : ℕ,
      let d := a ^ (r / 2 / 4)
      let e := edgeData a f g b (r / 2)
      ∃ s : σ, profiles β (fun s => endpoint (dst s)) z s e =
        (fun t => markProfiles β a f g b y (halfMark r) (t / d)) ∧
        T s e = d * τ (halfMark r) := by
  refine ⟨fun m => profile_continuous β _ _, ht, fun r => ?_⟩
  obtain ⟨s, hs, hT, v, hv, he⟩ := hmatch r
  refine ⟨s, ?_, hT⟩
  rw [profiles, hs, endpoint_half, he]
  exact profile_of_sign_dilate β _ _ _ hv

theorem markedPeriods_of_modal (β : ℝ) (ha : 0 < a) (f g : ℝ) (b : Values p)
    (dst : σ → Bool) (z : σ → EdgeData → State (Fin 2)) (T : σ → EdgeData → ℝ)
    (y : ℕ → State (Fin 2)) (τ : ℕ → ℝ) (ht : ∀ m, 0 < τ m)
    (hmatch : ∀ r : ℕ,
      let e := edgeData a f g b (r / 2)
      ∃ s : σ, dst s = decide (r % 2 = 1) ∧ T s e = a ^ (r / 2 / 4) * τ (halfMark r) ∧
        ∃ v : Fin 2 → ℝ, (∀ j, v j ^ 2 = 1) ∧ z s e = reflectPairs v (y (halfMark r))) :
    MarkedPeriods a f g K b (profiles β (fun s => endpoint (dst s)) z) T
      (physicalPeriods a f g b (markProfiles β a f g b y) τ) := by
  obtain ⟨hc, ht', he⟩ := common_modal β a f g b dst z T y τ ht hmatch
  exact markedPeriods_of_common ha _ _ hc ht' he

/-- Upper and lower bounds for all local durations are fixed on a compact
set of templates, before the spectator width is chosen. -/
theorem uniform_duration [Finite σ] {S : Set EdgeData} {T : σ → EdgeData → ℝ}
    (hS : IsCompact S) (hT : ∀ s, ContinuousOn (T s) S)
    (ht : ∀ s e, e ∈ S → 0 < T s e) :
    ∃ L M : ℝ, 0 < L ∧ 1 ≤ M ∧ ∀ s e, e ∈ S → L ≤ T s e ∧ T s e ≤ M := by
  have h : IsCompact (⋃ s, T s '' S) :=
    isCompact_iUnion fun s => hS.image_of_continuousOn (hT s)
  have h' : IsCompact (⋃ s, (T s)⁻¹ '' S) :=
    isCompact_iUnion fun s =>
      hS.image_of_continuousOn ((hT s).inv₀ fun e he => (ht s e he).ne')
  obtain ⟨b, hb⟩ := h.bddAbove
  obtain ⟨c, hc⟩ := h'.bddAbove
  refine ⟨(max 1 c)⁻¹, max 1 b, inv_pos.mpr (lt_max_of_lt_left zero_lt_one),
    le_max_left .., fun s e he => ⟨?_, ?_⟩⟩
  · have hu : (T s e)⁻¹ ≤ c := hc (mem_iUnion.mpr ⟨s, e, he, rfl⟩)
    simpa using inv_anti₀ (inv_pos.mpr (ht s e he)) (hu.trans (le_max_right 1 c))
  · exact (hb (mem_iUnion.mpr ⟨s, e, he, rfl⟩)).trans (le_max_right 1 b)

/-- The same compactness gives one bound on every connecting coefficient
for the whole real time axis, by conservation of the modal energy. -/
theorem uniform_profile_bound [Finite σ] {S : Set EdgeData} {z : σ → EdgeData → State ι}
    (hβ : 0 < β) (hS : IsCompact S) (hz : ∀ s, ContinuousOn (z s) S) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ s e, e ∈ S → ∀ h : ι → ℝ, ∀ t : ℝ,
      |profile β h (z s e) t| ≤ M := by
  let F (s : σ) (e : EdgeData) := β + energy β (z s e) / β
  have hc (s : σ) : ContinuousOn (F s) S := continuousOn_const.add
    (((contDiff_energy β 1).continuous.comp_continuousOn (hz s)).div_const _)
  obtain ⟨b, hb⟩ := (isCompact_iUnion (f := fun s => F s '' S)
    (fun s => hS.image_of_continuousOn (hc s))).bddAbove
  refine ⟨max 1 b, le_max_left .., fun s e he h t => ?_⟩
  have hE : F s e ≤ b := hb (mem_iUnion.mpr ⟨s, e, he, rfl⟩)
  exact (profile_bound hβ h (z s e) t).trans (hE.trans (le_max_right 1 b))

/-- The four continuations need only exist on physically attainable edge
data. The same perturbation range and compact set work for every band width.
The labels receive a single periodic array of factors for all truncations. -/
theorem choose_from_continuation [Finite σ] {U : Set EdgeData}
    (ha : 1 < a) (hf : 0 < f) (hfg : f < g) (hβ : 0 < β)
    (hU : ∀ r : Fin 4, Profile.template a f g r ⁻¹' U ∈ 𝓝 (fun _ => 1))
    (dst : σ → Bool) (z : σ → EdgeData → State (Fin 2)) (T : σ → EdgeData → ℝ)
    (w : σ → EdgeData → State (Fin 3))
    (hz : ∀ s, ContinuousOn (z s) U) (hT : ∀ s, ContinuousOn (T s) U)
    (hw : ∀ s, ContinuousOn (w s) U) (ht : ∀ s e, e ∈ U → 0 < T s e) :
    ∃ lo hi : ℝ, 0 < lo ∧ lo < 1 ∧ 1 < hi ∧ ∃ S : Set EdgeData, IsCompact S ∧ S ⊆ U ∧
      (∀ (p : ℕ) [NeZero p], ∀ b : Values p, b ∈ box lo hi → ∀ m, edgeData a f g b m ∈ S) ∧
      ∀ (K p : ℕ) [NeZero p], 2 * K + 6 < p →
        ∃ b : Values p, b ∈ box lo hi ∧
          Excludes a f g K b (profiles β (fun s => endpoint (dst s)) z)
            T (profiles β (fun _ => triple) w) ∧
          Injective (Ω a f g b) ∧
          (∀ i : Label, f * lo * a ^ i.1 ≤ Ω a f g b i ∧ Ω a f g b i ≤ g * hi * a ^ i.1) ∧
          ∃ η : ℝ, 0 < η ∧ ∀ i j : Label, i ≠ j →
            η * max (Ω a f g b i) (Ω a f g b j) ≤ |Ω a f g b i - Ω a f g b j| := by
  obtain ⟨lo, hi, hlo, hl, hh, S, hS, hsub, hbox⟩ :=
    Profile.compact_box_of_preimage (zero_lt_one.trans ha) f g hU
  refine ⟨lo, hi, hlo, hl, hh, S, hS, hsub, hbox, ?_⟩
  intro K p _ hp
  exact choose_modal_factors hp ha hf hfg hβ hlo (hl.trans hh) (hbox p)
    (fun s => endpoint (dst s)) z T (fun _ => triple) w
    (fun s => (continuous_endpoint _).continuousOn) (fun s => (hz s).mono hsub)
    (fun s => (hT s).mono hsub) (fun _ => continuous_triple.continuousOn)
    (fun s => (hw s).mono hsub) (fun s e he => ht s e (hsub he))

/-- The ordered marked pair inside a connection. On switches the arriving
pair uses the new mode in place of the departing F or G mode respectively.
On planar edges both endpoints are represented by the first two modes. -/
def embedPair (dst : Bool) (r : Fin 4) : Fin 2 ↪ Fin 3 :=
  if dst ∧ r = 0 then
    ⟨![2, 1], by
      intro i j hij
      fin_cases i <;> fin_cases j <;> first | rfl | exact absurd hij (by decide)⟩
  else if dst ∧ r = 2 then
    ⟨![0, 2], by
      intro i j hij
      fin_cases i <;> fin_cases j <;> first | rfl | exact absurd hij (by decide)⟩
  else Fin.castSuccEmb

theorem triple_template (a f g : ℝ) (dst : Bool) (r : Fin 4) (v : Profile.Quad) :
    ∀ i, triple (Profile.template a f g r v) (embedPair dst r i) =
      endpoint dst (Profile.template a f g r v) i := by
  intro i
  cases dst <;> fin_cases r <;> fin_cases i <;> rfl

theorem triple_endpoint (ha : 0 < a) (f g : ℝ) (b : Values p) (m : ℕ) (dst : Bool) :
    ∀ i, triple (edgeData a f g b m) (embedPair dst (Fin.ofNat 4 m) i) =
      endpoint dst (edgeData a f g b m) i := by
  rw [Profile.edge_eq ha]
  exact triple_template a f g dst _ _

theorem embedded_period (ha : 0 < a) (f g : ℝ) (b : Values p) (m : ℕ) (dst : Bool)
    {y : State (Fin 2)} {T : ℝ}
    (hy : Periodic (flow β (endpoint dst (edgeData a f g b m)) y) T) :
    Periodic (flow β (triple (edgeData a f g b m))
      (liftState (embedPair dst (Fin.ofNat 4 m)) y)) T :=
  periodic_lift _ (triple_endpoint ha f g b m dst) hy

theorem embedded_profile (ha : 0 < a) (β f g : ℝ) (b : Values p) (m : ℕ) (dst : Bool)
    (y : State (Fin 2)) :
    profile β (triple (edgeData a f g b m)) (liftState (embedPair dst (Fin.ofNat 4 m)) y) =
      profile β (endpoint dst (edgeData a f g b m)) y := by
  funext t
  rw [profile, profile, flow_lift _ (triple_endpoint ha f g b m dst), coeff_liftState]

/-- In either incident section, the passive return on the lifted marked
orbit is the same physical-period matrix. The rescaling uses the generation
of the edge and remains valid across the boundary of two generations. -/
theorem embedded_half_transfer (ha : 0 < a) (β f g : ℝ) (b : Values p) (r : ℕ)
    (y : State (Fin 2)) {v : Fin 2 → ℝ} (hv : ∀ j, v j ^ 2 = 1)
    {T : ℝ} (hT : 0 ≤ T) (ρ : ℝ) :
    let e := edgeData a f g b (r / 2)
    let d := a ^ (r / 2 / 4)
    let j := embedPair (decide (r % 2 = 1)) (Fin.ofNat 4 (r / 2))
    Hill.transfer (profile β (triple e) (liftState j (reflectPairs v y))) (d * T) (ρ / d) =
      Hill.transfer (profile β (markFreq a f g b (halfMark r)) y) T ρ := by
  dsimp only
  rw [embedded_profile ha, endpoint_half, profile_of_sign_dilate β _ _ _ hv]
  exact Hill.transfer_rescale (profile_continuous β _ _).continuousOn hT (pow_pos ha _) ρ

end Kirchhoff.Cascade.Factors
