module

public import Kirchhoff.Analysis.Terminal
public import Kirchhoff.PDE.Defect
public import Kirchhoff.PDE.Reconstruction
public import Kirchhoff.PDE.Topology
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.LocallyConvex.WeakSpace

@[expose] public section

/-!
# Terminal traces and the loss of doubled energy

We compare each fixed mode at varying finite terminal times. The Gaussian
majorant is used only for the terminal coordinates of generations below the
current cutoff. Coordinatewise convergence of the full arrays is combined
with an energy bound to prove convergence in the weak topology.
-/

noncomputable section
namespace Kirchhoff.Trace

open Set Filter Kirchhoff.Terminal
open scoped Topology NNReal RealInnerProductSpace

variable {T : ℝ} {τ : ℕ → ℝ}

/-- A uniform Lipschitz bound allows the finite endpoint to move. The estimate
at each fixed interior time also identifies the full left limit. -/
theorem scalar_endpoint (hT : 0 < T) (hτ : Tendsto τ atTop (𝓝 T))
    {U : ℕ → ℝ → ℝ} {u : ℝ → ℝ} {L : ℝ≥0}
    (hL : ∀ N, LipschitzWith L (U N))
    (hconv : ∀ s ∈ Ico 0 T, Tendsto (fun N => U N s) atTop (𝓝 (u s))) :
    ∃ p, Tendsto (fun N => U N (τ N)) atTop (𝓝 p) ∧
      Tendsto u (𝓝[<] T) (𝓝 p) ∧
      ∀ s ∈ Ico 0 T, dist (u s) p ≤ (L : ℝ) * dist s T := by
  have hleft : Tendsto (fun s : ℝ => s) (𝓝[<] T) (𝓝 T) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hlim : Tendsto (fun s => (L : ℝ) * dist s T) (𝓝[<] T) (𝓝 0) := by
    simpa only [dist_self, mul_zero] using
      (hleft.dist (tendsto_const_nhds (x := T))).const_mul (L : ℝ)
  have hmem : ∀ᶠ s in 𝓝[<] T, s ∈ Ico 0 T := eventually_mem_set.mpr (Ico_mem_nhdsLT hT)
  have hc : CauchySeq (fun N => U N (τ N)) := by
    refine Metric.cauchySeq_iff.mpr fun ε hε => ?_
    obtain ⟨s, hs, hs'⟩ := (hmem.and (hlim.eventually (gt_mem_nhds (half_pos hε)))).exists
    have hbound : ∀ᶠ N in atTop, dist (U N (τ N)) (u s) < ε / 2 := by
      have h := ((hτ.dist (tendsto_const_nhds (x := s))).const_mul (L : ℝ)).add
        ((hconv s hs).dist (tendsto_const_nhds (x := u s)))
      rw [dist_self, add_zero, dist_comm T s] at h
      filter_upwards [h.eventually (gt_mem_nhds hs')] with N hN
      exact (dist_triangle _ (U N s) _).trans_lt
        ((add_le_add_left ((hL N).dist_le_mul (τ N) s) _).trans_lt hN)
    obtain ⟨k, hk⟩ := eventually_atTop.mp hbound
    exact ⟨k, fun i hi j hj => (dist_triangle_right _ _ (u s)).trans_lt
      ((add_lt_add (hk i hi) (hk j hj)).trans_eq (add_halves ε))⟩
  obtain ⟨p, hp⟩ := cauchySeq_tendsto_of_complete hc
  have hclose (s : ℝ) (hs : s ∈ Ico 0 T) : dist (u s) p ≤ (L : ℝ) * dist s T :=
    le_of_tendsto_of_tendsto ((hconv s hs).dist hp)
      (((tendsto_const_nhds (x := s)).dist hτ).const_mul (L : ℝ))
      (Eventually.of_forall fun N => (hL N).dist_le_mul s (τ N))
  refine ⟨p, hp, Metric.tendsto_nhds.mpr ?_, hclose⟩
  intro ε hε
  filter_upwards [hmem, hlim.eventually (gt_mem_nhds hε)] with s hs hεs
  exact (hclose s hs).trans_lt hεs

/-- The finite endpoints converge mode by mode to the same trace as the
infinite evolution. The Lipschitz constant may depend on the mode. -/
theorem endpoint (hT : 0 < T) (hτ : Tendsto τ atTop (𝓝 T))
    {Y : ℕ → ℝ → ℕ → ℝ} {y : ℝ → ℕ → ℝ}
    (hlip : ∀ n, ∃ L : ℝ≥0, ∀ N, LipschitzWith L (fun t => Y N t n))
    (hconv : ∀ s ∈ Ico 0 T, ∀ n, Tendsto (fun N => Y N s n) atTop (𝓝 (y s n))) :
    ∃ p : ℕ → ℝ, (∀ n, Tendsto (fun N => Y N (τ N) n) atTop (𝓝 (p n))) ∧
      ∀ n, Tendsto (fun s => y s n) (𝓝[<] T) (𝓝 (p n)) := by
  have h (n : ℕ) : ∃ p, Tendsto (fun N => Y N (τ N) n) atTop (𝓝 p) ∧
      Tendsto (fun s => y s n) (𝓝[<] T) (𝓝 p) := by
    obtain ⟨L, hL⟩ := hlip n
    obtain ⟨p, hp, hleft, _⟩ := scalar_endpoint hT hτ
      (U := fun N t => Y N t n) (u := fun t => y t n) hL (fun s hs => hconv s hs n)
    exact ⟨p, hp, hleft⟩
  choose p hp using h
  exact ⟨p, fun n => (hp n).1, fun n => (hp n).2⟩

/-- Extend the retained entries by zero at every other positive frequency. -/
def cut (s : Finset ℕ) (z : ℕ → ℝ) (n : ℕ) : ℝ :=
  if n ∈ s then z n else 0

theorem cut_tsum (s : Finset ℕ) (z : ℕ → ℝ) :
    (∑' n, cut s z n ^ 2) = ∑ n ∈ s, z n ^ 2 := by
  rw [tsum_eq_sum (s := s) (fun n hn => by simp [cut, hn])]
  exact Finset.sum_congr rfl fun n hn => by rw [cut, ite_eq_left hn]

variable {slot : ℕ → Finset ℕ} {q : ℕ → ℕ} {Z : ℕ → ℕ → ℝ}
  {a p : ℕ → ℝ} {B : ℝ}

/-- A fixed used frequency is eventually included even along a diagonal
subsequence. Unused frequencies have value zero at every finite stage. -/
theorem cut_eventually (hq : Tendsto q atTop atTop)
    (hoff : ∀ n, (∀ j, n ∉ slot j) → ∀ N, Z N n = 0) (n : ℕ) :
    (fun N => cut (endSet slot (q N)) (Z N) n) =ᶠ[atTop] (fun N => Z N n) := by
  by_cases h : ∃ j, n ∈ slot j
  · obtain ⟨j, hj⟩ := h
    filter_upwards [hq.eventually (eventually_gt_atTop j)] with N hN
    exact ite_eq_left (show n ∈ endSet slot (q N) from
      Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr hN, hj⟩)
  · have hn := not_exists.mp h
    exact Eventually.of_forall fun N => by simp [cut, hoff n hn N]

/-- The majorant applies to the cut array alone. In particular, no smallness
of either terminal active mode is assumed. -/
theorem endpoint_sum (hq : Tendsto q atTop atTop)
    (hoff : ∀ n, (∀ j, n ∉ slot j) → ∀ N, Z N n = 0)
    (ha : Summable (fun n => a n ^ 2))
    (hdom : ∀ N n, n ∈ endSet slot (q N) → |Z N n| ≤ a n)
    (hpoint : ∀ n, Tendsto (fun N => Z N n) atTop (𝓝 (p n)))
    (hsum : Tendsto (fun N => ∑ n ∈ endSet slot (q N), Z N n ^ 2) atTop (𝓝 B)) :
    HasSum (fun n => p n ^ 2) B := by
  let f (N n : ℕ) := cut (endSet slot (q N)) (Z N) n ^ 2
  have hf (n : ℕ) : Tendsto (fun N => f N n) atTop (𝓝 (p n ^ 2)) :=
    ((hpoint n).congr' (cut_eventually hq hoff n).symm).pow 2
  have hbound (N n : ℕ) : ‖f N n‖ ≤ a n ^ 2 := by
    dsimp only [f]
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), cut]
    split_ifs with hn
    · exact sq_le_sq.mpr ((hdom N n hn).trans (le_abs_self _))
    · simpa using sq_nonneg (a n)
  have hs : Summable (fun n => p n ^ 2) :=
    ha.of_norm_bounded fun n =>
      le_of_tendsto (hf n).norm (Eventually.of_forall fun N => hbound N n)
  have ht := tendsto_tsum_of_dominated_convergence (f := f) (g := fun n => p n ^ 2)
    ha hf (Eventually.of_forall hbound)
  have ht' : Tendsto (fun N => ∑' n, f N n) atTop (𝓝 B) :=
    hsum.congr' (Eventually.of_forall fun N => (cut_tsum _ _).symm)
  have heq := tendsto_nhds_unique ht ht'
  exact heq ▸ hs.hasSum

section Weak

variable {ι : Type*} {l : Filter ι}

/-- Finite-support tests converge by coordinate convergence. Approximation in
`ℓ²` and the uniform bound then give convergence against every test vector. -/
theorem inner_tendsto {x : ι → EnergySeq} {y : EnergySeq} {C : ℝ}
    (hb : ∀ᶠ i in l, ‖x i‖ ≤ C) (hp : ∀ n, Tendsto (fun i => x i n) l (𝓝 (y n)))
    (z : EnergySeq) : Tendsto (fun i => ⟪z, x i⟫) l (𝓝 ⟪z, y⟫) := by
  let part (s : Finset ℕ) : EnergySeq := ∑ n ∈ s, lp.single 2 n (z n)
  have hpart : Tendsto part atTop (𝓝 z) := lp.hasSum_single ENNReal.ofNat_ne_top z
  have hsmall : Tendsto (fun s => ‖z - part s‖ * (C + ‖y‖)) atTop (𝓝 0) := by
    simpa only [sub_self, norm_zero, zero_mul] using
      (((tendsto_const_nhds (x := z)).sub hpart).norm.mul_const (C + ‖y‖))
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨s, hs⟩ := (hsmall.eventually (gt_mem_nhds (half_pos hε))).exists
  have hfin : Tendsto (fun i => ⟪part s, x i⟫) l (𝓝 ⟪part s, y⟫) := by
    simp only [part, sum_inner, lp.inner_single_left]
    exact tendsto_finsetSum s (fun n _ => tendsto_const_nhds.inner (hp n))
  filter_upwards [hb, Metric.tendsto_nhds.mp hfin (ε / 2) (half_pos hε)] with i hi hi'
  have htail : ‖⟪z - part s, x i - y⟫‖ < ε / 2 :=
    (norm_inner_le_norm _ _).trans_lt
      ((mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add_left hi _))
        (norm_nonneg _)).trans_lt hs)
  rw [dist_eq_norm, ← inner_sub_right] at hi' ⊢
  rw [show ⟪z, x i - y⟫ = ⟪z - part s, x i - y⟫ + ⟪part s, x i - y⟫ by
    rw [inner_sub_left, sub_add_cancel]]
  exact (norm_add_le _ _).trans_lt ((add_lt_add htail hi').trans_eq (add_halves ε))

/-- Weak convergence in the actual weak topology of the sequence space. -/
theorem weak_tendsto {x : ι → EnergySeq} {y : EnergySeq} {C : ℝ}
    (hb : ∀ᶠ i in l, ‖x i‖ ≤ C) (hp : ∀ n, Tendsto (fun i => x i n) l (𝓝 (y n))) :
    Tendsto (fun i => toWeakSpace ℝ EnergySeq (x i)) l (𝓝 (toWeakSpace ℝ EnergySeq y)) := by
  rw [(LinearMap.IsWeak.isInducing (WeakSpace.pairing ℝ EnergySeq)).tendsto_nhds_iff,
    tendsto_pi_nhds]
  intro f
  simpa only [Function.comp_apply, WeakSpace.pairing_apply_toWeakSpace_apply,
    InnerProductSpace.toDual_symm_apply] using
    inner_tendsto hb hp ((InnerProductSpace.toDual ℝ EnergySeq).symm f)

/-- Both components converge weakly, hence so does the pair as one vector. -/
theorem weak_pair {x : ι → EnergySeq × EnergySeq} {y : EnergySeq × EnergySeq} {C : ℝ}
    (hb : ∀ᶠ i in l, ‖(x i).1‖ ≤ C ∧ ‖(x i).2‖ ≤ C)
    (hp : ∀ n, Tendsto (fun i => (x i).1 n) l (𝓝 (y.1 n)))
    (hq : ∀ n, Tendsto (fun i => (x i).2 n) l (𝓝 (y.2 n))) :
    Tendsto (fun i => toWeakSpace ℝ _ (x i)) l (𝓝 (toWeakSpace ℝ _ y)) := by
  have h₁ := weak_tendsto (x := fun i => (x i).1) (y := y.1)
    (hb.mono fun _ h => h.1) hp
  have h₂ := weak_tendsto (x := fun i => (x i).2) (y := y.2)
    (hb.mono fun _ h => h.2) hq
  let f := ContinuousLinearMap.inl ℝ EnergySeq EnergySeq
  let g := ContinuousLinearMap.inr ℝ EnergySeq EnergySeq
  have h := ((WeakSpace.map f).continuous.continuousAt.tendsto.comp h₁).add
    ((WeakSpace.map g).continuous.continuousAt.tendsto.comp h₂)
  have he (z : EnergySeq × EnergySeq) :
      WeakSpace.map f (toWeakSpace ℝ _ z.1) + WeakSpace.map g (toWeakSpace ℝ _ z.2) =
        toWeakSpace ℝ _ z := by
    change toWeakSpace ℝ _ (f z.1) + toWeakSpace ℝ _ (g z.2) = _
    rw [← map_add]
    simp [f, g]
  simpa only [Function.comp_apply, he] using h

/-- Doubled energy on the product of the weighted displacement and velocity spaces. -/
def energy (z : EnergySeq × EnergySeq) : ℝ :=
  ‖z.2‖ ^ 2 + ‖z.1‖ ^ 2 + (‖z.1‖ ^ 2) ^ 2 / 2

theorem energy_eq (z : EnergySeq × EnergySeq) :
    energy z = Rescale.traceEnergy z.1 z.2 := by
  simp only [energy, Rescale.traceEnergy, EnergySeq.norm_sq]

theorem energy_continuous : Continuous energy := by
  unfold energy
  fun_prop

/-- A fixed energy supplies the uniform bounds needed in the density argument. -/
theorem weak_of_energy {x : ι → EnergySeq × EnergySeq} {y : EnergySeq × EnergySeq} {H : ℝ}
    (he : ∀ᶠ i in l, energy (x i) = H)
    (hp : ∀ n, Tendsto (fun i => (x i).1 n) l (𝓝 (y.1 n)))
    (hq : ∀ n, Tendsto (fun i => (x i).2 n) l (𝓝 (y.2 n))) :
    Tendsto (fun i => toWeakSpace ℝ _ (x i)) l (𝓝 (toWeakSpace ℝ _ y)) := by
  refine weak_pair (C := H + 1) ?_ hp hq
  filter_upwards [he] with i hi
  rw [← hi, energy]
  constructor
  · nlinarith only [sq_nonneg (‖(x i).1‖ - 1 / 2), sq_nonneg ‖(x i).2‖,
      sq_nonneg (‖(x i).1‖ ^ 2)]
  · nlinarith only [sq_nonneg (‖(x i).2‖ - 1 / 2), sq_nonneg ‖(x i).1‖,
      sq_nonneg (‖(x i).1‖ ^ 2)]

/-- A positive energy gap excludes strong convergence even after any further
restriction to a nontrivial filter. This argument does not require a growth rate. -/
theorem no_strong_of_gap {x : ι → EnergySeq × EnergySeq} {y : EnergySeq × EnergySeq} {D : ℝ}
    (hw : Tendsto (fun i => toWeakSpace ℝ _ (x i)) l (𝓝 (toWeakSpace ℝ _ y)))
    (hgap : ∀ᶠ i in l, energy (x i) - energy y = D) (hD : 0 < D)
    {κ : Type*} {k : Filter κ} [k.NeBot] {σ : κ → ι} (hσ : Tendsto σ k l)
    (z : EnergySeq × EnergySeq) : ¬ Tendsto (x ∘ σ) k (𝓝 z) := by
  intro hz
  have he : z = y := (toWeakSpace ℝ _).injective (tendsto_nhds_unique
    (WeakSpace.continuous_toWeakSpace.continuousAt.tendsto.comp hz) (hw.comp hσ))
  subst z
  have hm : Tendsto (fun j => energy (x (σ j)) - energy y) k (𝓝 D) :=
    tendsto_const_nhds.congr' ((hσ.eventually hgap).mono fun _ hj => Eq.symm hj)
  have hzero := (energy_continuous.continuousAt.tendsto.comp hz).sub_const (energy y)
  rw [sub_self] at hzero
  exact hD.ne (tendsto_nhds_unique hzero hm)

end Weak

/-- On the true physical time interval the Hilbert-space energy coincides
with the integral expression in the statement. -/
theorem energy_path {b : ℝ} {x v : ℝ → ℕ → ℝ} (h : ModalSolution b T x v)
    (hdom : ∀ t ∈ Ico 0 T,
      InDomain (1 / 2) (reconstruct x t) ∧ InDomain 0 (velocity (reconstruct x) t))
    {t : ℝ} (ht : t ∈ Ico 0 T) :
    energy (energyPath (reconstruct x) T hdom t) = doubledEnergy (reconstruct x) t := by
  rw [energy_eq, Rescale.traceEnergy, h.doubledEnergy_eq_modal ht, modalEnergy, one_mul]
  simp only [energyPath_fst hdom ht, energyPath_snd hdom ht, h.coeff_x ht,
    h.coeff_v ht, modalStrain]

/-- The trace in normalized energy coordinates, with both summability
proofs supplied by the terminal offset identities. -/
def normalized {b G : ℝ} {r : ℕ → ℝ} (hb : 0 < b)
    (hp : HasSum (fun n => p n ^ 2) B) (hr : HasSum (fun n => r n ^ 2) G) :
    EnergySeq × EnergySeq :=
  (⟨fun n => p n / √b, mem_energySeq_iff.mpr (Rescale.terminal_sums hb hp hr).1.summable⟩,
   ⟨fun n => r n / b, mem_energySeq_iff.mpr (Rescale.terminal_sums hb hp hr).2.summable⟩)

section Graph

open Dirichlet

/-- The graph and velocity viewed in the ambient product of three real
Lebesgue spaces. -/
def view (z : EnergySpace) : (H × H) × H := (z.1.val, z.2)

theorem view_add (x y : EnergySeq × EnergySeq) :
    view (coordinates.symm (x + y)) = view (coordinates.symm x) + view (coordinates.symm y) := by
  let X := coordinates.symm x
  let Y := coordinates.symm y
  let Z : EnergySpace :=
    (⟨X.1.val + Y.1.val, X.1.property.add Y.1.property⟩, X.2 + Y.2)
  have h : coordinates Z = x + y := by
    calc
      coordinates Z = coordinates X + coordinates Y := by
        simp [coordinates_apply, Z]
      _ = x + y := by simp [X, Y]
  rw [← h, coordinates.symm_apply_apply]
  rfl

theorem view_smul (c : ℝ) (x : EnergySeq × EnergySeq) :
    view (coordinates.symm (c • x)) = c • view (coordinates.symm x) := by
  let X := coordinates.symm x
  let Z : EnergySpace :=
    (⟨c • X.1.val, X.1.property.smul c⟩, c • X.2)
  have h : coordinates Z = c • x := by
    calc
      coordinates Z = c • coordinates X := by
        simp [coordinates_apply, Z]
      _ = c • x := by simp [X]
  rw [← h, coordinates.symm_apply_apply]
  rfl

/-- Synthesis into the actual Dirichlet graph and velocity is continuous linear. -/
def synthesize : (EnergySeq × EnergySeq) →L[ℝ] (H × H) × H where
  toFun x := view (coordinates.symm x)
  map_add' := view_add
  map_smul' := view_smul
  cont := by
    have h : Continuous view := (continuous_subtypeVal.comp continuous_fst).prodMk continuous_snd
    exact h.comp coordinates.symm.continuous

end Graph

end Kirchhoff.Trace

namespace Kirchhoff.Terminal.Approximation

open Set Filter
open scoped Topology NNReal

variable {β E : ℝ} {P : Approximation β E}

/-- Full arrays retain generation `φ N`, but neither offset includes it. -/
theorem Extraction.endpoints (w : P.Extraction) (hT : 0 < w.T) :
    ∃ p q : ℕ → ℝ,
      (∀ n, Tendsto (fun N => P.X (w.φ N) (Duration.start (P.d (w.φ N)) (w.φ N)) n)
        atTop (𝓝 (p n))) ∧
      (∀ n, Tendsto (fun N => P.V (w.φ N) (Duration.start (P.d (w.φ N)) (w.φ N)) n)
        atTop (𝓝 (q n))) ∧
      (∀ n, Tendsto (fun t => w.x t n) (𝓝[<] w.T) (𝓝 (p n))) ∧
      (∀ n, Tendsto (fun t => w.v t n) (𝓝[<] w.T) (𝓝 (q n))) ∧
      HasSum (fun n => p n ^ 2) w.B ∧ HasSum (fun n => q n ^ 2) w.G := by
  obtain ⟨p, hp, hx⟩ := Trace.endpoint hT w.lim_end (Y := P.X ∘ w.φ) (y := w.x)
    (fun n => by obtain ⟨L, hL⟩ := P.lipschitz_X n; exact ⟨L, fun N => hL (w.φ N)⟩)
    (fun _ hs => w.lim_X_at hs.1)
  obtain ⟨q, hq, hv⟩ := Trace.endpoint hT w.lim_end (Y := P.V ∘ w.φ) (y := w.v)
    (fun n => by obtain ⟨L, hL⟩ := P.lipschitz_V n; exact ⟨L, fun N => hL (w.φ N)⟩)
    (fun _ hs => w.lim_V_at hs.1)
  have hoff (n : ℕ) (hn : ∀ j, n ∉ P.slot j) (N : ℕ) :
      n ∉ endSet P.slot (w.φ N + 1) := by
    intro h
    obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp h
    exact hn j hj
  refine ⟨p, q, hp, hq, hx, hv, ?_, ?_⟩
  · exact Trace.endpoint_sum (slot := P.slot) w.strict.tendsto_atTop
      (fun n hn N => (P.support _ _ n (hoff n hn N)).1) P.square
      (fun _ n hn => (P.terminal _ n hn).1) hp
      (w.lim_B.congr' (Eventually.of_forall fun N => P.terminal_B (w.φ N)))
  · exact Trace.endpoint_sum (slot := P.slot) w.strict.tendsto_atTop
      (fun n hn N => (P.support _ _ n (hoff n hn N)).2) P.square
      (fun _ n hn => (P.terminal _ n hn).2) hq
      (w.lim_G.congr' (Eventually.of_forall fun N => P.terminal_G (w.φ N)))

/-- The infinite-system trace determines precisely the two finite-system
offset limits, with the full left filter at the common terminal time. -/
theorem Extraction.trace_coordinates (w : P.Extraction) (hT : 0 < w.T) :
    ∃ p q : ℕ → ℝ,
      (∀ n, Tendsto (fun t => w.x t n) (𝓝[<] w.T) (𝓝 (p n))) ∧
      (∀ n, Tendsto (fun t => w.v t n) (𝓝[<] w.T) (𝓝 (q n))) ∧
      HasSum (fun n => p n ^ 2) w.B ∧ HasSum (fun n => q n ^ 2) w.G := by
  obtain ⟨p, q, _, _, h⟩ := w.endpoints hT
  exact ⟨p, q, h⟩

variable {w : P.Extraction}

local notation "T₁" => √(β - w.B) * w.T
local notation "U₁" => reconstruct (Rescale.X (β - w.B) w.x)

/-- The conserved finite-system constant, written with the shifted primitive. -/
theorem Witness.shifted_energy (hw : Witness w) (s : ℝ) (hs : s ∈ Ico 0 w.T) :
    modalStrain w.v s + β * (modalStrain w.x s - w.B) +
      (modalStrain w.x s - w.B) ^ 2 / 2 = E + w.G := by
  have he := hw.energy s hs
  rw [modalEnergy] at he
  linarith only [he]

/-- Identify the trace in terms of the exact two coordinate limits. -/
theorem Witness.weak_trace_of_coordinates (hw : Witness w)
    (hdom : ∀ t ∈ Ico 0 T₁, InDomain (1 / 2) (U₁ t) ∧ InDomain 0 (velocity U₁ t))
    {p q : ℕ → ℝ}
    (hx : ∀ n, Tendsto (fun t => w.x t n) (𝓝[<] w.T) (𝓝 (p n)))
    (hv : ∀ n, Tendsto (fun t => w.v t n) (𝓝[<] w.T) (𝓝 (q n)))
    (hB : HasSum (fun n => p n ^ 2) w.B) (hG : HasSum (fun n => q n ^ 2) w.G) :
    let z := Trace.normalized hw.coeff_pos hB hG
    Tendsto (fun t => toWeakSpace ℝ _ (energyPath U₁ T₁ hdom t))
      (𝓝[<] T₁) (𝓝 (toWeakSpace ℝ _ z)) ∧
    ‖z.1‖ ^ 2 = w.B / (β - w.B) ∧
    ‖z.2‖ ^ 2 = w.G / (β - w.B) ^ 2 ∧
    (∀ t ∈ Ico 0 T₁, doubledEnergy U₁ t - Trace.energy z = E / (β - w.B) ^ 2) ∧
    0 < E / (β - w.B) ^ 2 := by
  have h := Rescale.normalize hw.coeff_pos hw.solution
  have hlim := Rescale.limits hw.coeff_pos hx hv
  have hevent : ∀ᶠ t in 𝓝[<] T₁, t ∈ Ico 0 T₁ :=
    Ico_mem_nhdsLT (Rescale.terminal_pos hw.coeff_pos hw.pos)
  obtain ⟨hp, hq⟩ := Rescale.terminal_sums hw.coeff_pos hB hG
  refine ⟨?_, ?_, ?_, ?_, div_pos P.hE.1 (sq_pos_of_pos hw.coeff_pos)⟩
  · refine Trace.weak_of_energy (H := (E + w.G + β * w.B - w.B ^ 2 / 2) / (β - w.B) ^ 2)
      ?_ ?_ ?_
    · filter_upwards [hevent] with t ht
      rw [Trace.energy_path h hdom ht, h.doubledEnergy_eq_modal ht]
      exact Rescale.offset_energy hw.coeff_pos hw.solution hw.shifted_energy ht
    · intro n
      refine (hlim n).1.congr' ?_
      filter_upwards [hevent] with t ht
      rw [energyPath_fst hdom ht, h.coeff_x ht]
    · intro n
      refine (hlim n).2.congr' ?_
      filter_upwards [hevent] with t ht
      rw [energyPath_snd hdom ht, h.coeff_v ht]
  · rw [EnergySeq.norm_sq]
    exact hp.tsum_eq
  · rw [EnergySeq.norm_sq]
    exact hq.tsum_eq
  · intro t ht
    rw [h.doubledEnergy_eq_modal ht, Trace.energy_eq]
    exact (Rescale.energy_gap hw.coeff_pos P.hE.1 hw.solution hw.shifted_energy hB hG ht).1

/-- A weak terminal vector exists in the same coordinates that measure the
energy norm. Its deficit is exactly `E / (β - w.B)^2`. -/
theorem Witness.weak_trace (hw : Witness w)
    (hdom : ∀ t ∈ Ico 0 T₁, InDomain (1 / 2) (U₁ t) ∧ InDomain 0 (velocity U₁ t)) :
    ∃ z : EnergySeq × EnergySeq,
      Tendsto (fun t => toWeakSpace ℝ _ (energyPath U₁ T₁ hdom t))
        (𝓝[<] T₁) (𝓝 (toWeakSpace ℝ _ z)) ∧
      ‖z.1‖ ^ 2 = w.B / (β - w.B) ∧
      ‖z.2‖ ^ 2 = w.G / (β - w.B) ^ 2 ∧
      (∀ t ∈ Ico 0 T₁, doubledEnergy U₁ t - Trace.energy z = E / (β - w.B) ^ 2) ∧
      0 < E / (β - w.B) ^ 2 := by
  obtain ⟨p, q, hx, hv, hB, hG⟩ := w.trace_coordinates hw.pos
  exact ⟨Trace.normalized hw.coeff_pos hB hG, hw.weak_trace_of_coordinates hdom hx hv hB hG⟩

/-- Even a sequence of times with a strong limit would have to carry the
lower energy of the weak trace, contradicting conservation. -/
theorem Witness.no_strong_of_gap (hw : Witness w)
    (hdom : ∀ t ∈ Ico 0 T₁, InDomain (1 / 2) (U₁ t) ∧ InDomain 0 (velocity U₁ t))
    {ι : Type*} {l : Filter ι} [l.NeBot]
    {σ : ι → ℝ} (hσ : Tendsto σ l (𝓝[<] T₁)) (z : EnergySeq × EnergySeq) :
    ¬ Tendsto (energyPath U₁ T₁ hdom ∘ σ) l (𝓝 z) := by
  obtain ⟨y, hweak, _, _, hgap, hD⟩ := hw.weak_trace hdom
  refine Trace.no_strong_of_gap hweak ?_ hD hσ z
  filter_upwards [Ico_mem_nhdsLT (Rescale.terminal_pos hw.coeff_pos hw.pos)] with t ht
  rw [Trace.energy_path (Rescale.normalize hw.coeff_pos hw.solution) hdom ht]
  exact hgap t ht

section Physical

open Dirichlet

/-- Synthesis at every physical time, with both graph coordinates and velocity. -/
theorem view_path {u : ℝ → ℝ → ℝ} {T : ℝ}
    (hdom : ∀ t ∈ Ico 0 T, InDomain (1 / 2) (u t) ∧ InDomain 0 (velocity u t)) (t : ℝ) :
    Trace.synthesize (energyPath u T hdom t) = Trace.view (physicalPath u T hdom t) := by
  change Trace.view (coordinates.symm (energyPath u T hdom t)) = _
  rw [← coordinates_physicalPath hdom, Function.comp_apply, coordinates.symm_apply_apply]

/-- The physical graph trace is the weak limit of the triple of displacement,
its half-power and velocity in three copies of real Lebesgue `L²`. -/
theorem Witness.weak_graph_trace (hw : Witness w)
    (hdom : ∀ t ∈ Ico 0 T₁, InDomain (1 / 2) (U₁ t) ∧ InDomain 0 (velocity U₁ t)) :
    ∃ z : EnergySpace,
      Tendsto (fun t => toWeakSpace ℝ _ (Trace.view (physicalPath U₁ T₁ hdom t)))
        (𝓝[<] T₁) (𝓝 (toWeakSpace ℝ _ (Trace.view z))) ∧
      ‖z.1.val.2‖ ^ 2 = w.B / (β - w.B) ∧
      ‖z.2‖ ^ 2 = w.G / (β - w.B) ^ 2 ∧
      (∀ t ∈ Ico 0 T₁, doubledEnergy U₁ t -
        (‖z.2‖ ^ 2 + ‖z.1.val.2‖ ^ 2 + (‖z.1.val.2‖ ^ 2) ^ 2 / 2) =
        E / (β - w.B) ^ 2) ∧ 0 < E / (β - w.B) ^ 2 := by
  obtain ⟨y, hweak, hB, hG, hgap, hD⟩ := hw.weak_trace hdom
  obtain ⟨z, rfl⟩ := coordinates.surjective y
  refine ⟨z, ?_, ?_, ?_, ?_, hD⟩
  · have ht := (WeakSpace.map Trace.synthesize).continuous.continuousAt.tendsto.comp hweak
    change Tendsto (fun t => toWeakSpace ℝ _ (Trace.synthesize (energyPath U₁ T₁ hdom t)))
      (𝓝[<] T₁) (𝓝 (toWeakSpace ℝ _ (Trace.view (coordinates.symm (coordinates z))))) at ht
    simp only [view_path hdom, coordinates.symm_apply_apply] at ht
    exact ht
  · simpa only [coordinates_apply, LinearIsometryEquiv.norm_map] using hB
  · simpa only [coordinates_apply, LinearIsometryEquiv.norm_map] using hG
  · simpa only [Trace.energy, coordinates_apply, LinearIsometryEquiv.norm_map] using hgap

/-- Exclusion of strong subsequences directly in the physical graph topology. -/
theorem Witness.no_strong_graph_subsequence (hw : Witness w)
    (hdom : ∀ t ∈ Ico 0 T₁, InDomain (1 / 2) (U₁ t) ∧ InDomain 0 (velocity U₁ t))
    {ι : Type*} {l : Filter ι} [l.NeBot]
    {σ : ι → ℝ} (hσ : Tendsto σ l (𝓝[<] T₁)) (z : EnergySpace) :
    ¬ Tendsto (physicalPath U₁ T₁ hdom ∘ σ) l (𝓝 z) := by
  intro hz
  have he := coordinates.continuous.continuousAt.tendsto.comp hz
  rw [← Function.comp_assoc, coordinates_physicalPath hdom] at he
  exact hw.no_strong_of_gap hdom hσ _ he

end Physical

/-- Independent of the active packet estimate, the terminal offset relation
already forces a positive energy deficit on the unscaled trajectory. -/
theorem Extraction.escapes_by_defect (y : P.Extraction) :
    ∃ c > 0, Escape.Escapes (𝓝[<] y.T) y.x y.v c := by
  obtain ⟨p, q, hx, hv, hB, hG⟩ := y.trace_coordinates y.pos
  have ht : ∀ᶠ t in 𝓝[<] y.T, t ∈ Ico 0 y.T := Ico_mem_nhdsLT y.pos
  have hs := y.solution
  refine Escape.exists_escape_of_defect (E := E + y.G + β * y.B - y.B ^ 2 / 2)
    y.coeff_pos hx hv ?_ ?_ ?_
  · exact ht.mono fun _ h =>
      ⟨hs.rapidX.square.summable h, hs.rapidV.square.summable h⟩
  · exact ht.mono fun _ h => y.energy h
  · rw [Escape.phaseEnergy, hB.tsum_eq, hG.tsum_eq]
    linarith only [P.hE.1]

/-- A second path from the actual finite flows and their uniform estimates
to the Dirichlet assertion. It uses no quantitative lower bound on the
energy of a prescribed moving packet. -/
theorem classicalBlowup_by_defect (A : Approximation β E) : ClassicalBlowup := by
  obtain ⟨y⟩ := A.extract
  obtain ⟨c, hc, he⟩ := y.escapes_by_defect
  exact y.solution.classicalBlowup y.coeff_pos y.pos hc he

end Kirchhoff.Terminal.Approximation
