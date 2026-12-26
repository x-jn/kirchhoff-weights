module

public import Kirchhoff.Slow.ArcSensitivity
public import Kirchhoff.Slow.Discretize
public import Kirchhoff.Slow.Pendulum
public import Kirchhoff.Dynamics.Itinerary
public import Kirchhoff.Dynamics.Passive

@[expose] public section

/-!
# One slow step per complete word

We work in the pendulum coordinates (u,s), retaining an exact conjugacy
with the real lift (θ,ℓ). First compare the arc increments and their
derivatives on an aligned stretch with a periodic reference. Then use
the sum of the physical arc integrals to identify the vector field.
The coefficient of the Euler step is ε for either word.
-/

noncomputable section

namespace Kirchhoff.Slow.Increments

open Kirchhoff.Itinerary
open Finset Filter Real
open scoped Topology ContDiff

/-! ## Exact change of slow coordinates -/

/-- Common derivative of the phase change and its inverse. -/
def reflectVelocity : SlowPair →L[ℝ] SlowPair :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).prod (-(ContinuousLinearMap.snd ℝ ℝ ℝ))

@[simp] theorem reflectVelocity_apply (x : SlowPair) : reflectVelocity x = (x.1, -x.2) := rfl

@[simp] theorem reflectVelocity_norm (x : SlowPair) : ‖reflectVelocity x‖ = ‖x‖ := by
  simp [Prod.norm_def]

def phase (x : SlowPair) : SlowPair := reflectVelocity x - (π / 2, 0)
def unphase (x : SlowPair) : SlowPair := reflectVelocity x + (π / 2, 0)

@[simp] theorem phase_unphase (x : SlowPair) : phase (unphase x) = x := by
  simp [phase, unphase]

@[simp] theorem unphase_phase (x : SlowPair) : unphase (phase x) = x := by
  simp [phase, unphase]

theorem d_phase (x : SlowPair) : HasFDerivAt phase reflectVelocity x :=
  reflectVelocity.hasFDerivAt.sub_const _

theorem d_unphase (x : SlowPair) : HasFDerivAt unphase reflectVelocity x :=
  reflectVelocity.hasFDerivAt.add_const _

/-- Natural conjugate of a single increment, before multiplying by ε. -/
def translated (B : SlowPair → SlowPair) (x : SlowPair) : SlowPair :=
  reflectVelocity (B (unphase x))

variable {ε : ℝ}

theorem phase_step (B : SlowPair → SlowPair) (x : SlowPair) :
    phase (x + ε • B x) = phase x + ε • translated B (phase x) := by
  rw [translated, unphase_phase, phase, phase, map_add, map_smul, add_sub_right_comm]

theorem phase_word (B : ℕ → SlowPair → SlowPair) (n : ℕ) (x : SlowPair) :
    phase (word ε B n x) = word ε (fun j => translated (B j)) n (phase x) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [word_succ, phase_step, ih, word_succ]

/-- Inverting the coordinate change after composing a whole word. -/
theorem unphase_word (B : ℕ → SlowPair → SlowPair) (n : ℕ) :
    word ε B n = unphase ∘ word ε (fun j => translated (B j)) n ∘ phase := by
  funext x
  simp only [Function.comp_apply, ← phase_word, unphase_phase]

theorem unphase_variation {B : ℕ → SlowPair → SlowPair} {n : ℕ} {x : SlowPair}
    (hd : DifferentiableAt ℝ (word ε (fun j => translated (B j)) n) (phase x)) :
    fderiv ℝ (word ε B n) x =
    reflectVelocity.comp ((fderiv ℝ (word ε (fun j => translated (B j)) n)
      (phase x)).comp reflectVelocity) := by
  rw [unphase_word]
  exact ((d_unphase _).comp x (hd.hasFDerivAt.comp x (d_phase x))).fderiv


/-! ## Removing the auxiliary cutoff -/

variable {c : ContDiffBump (0 : ℝ)} {L : ℝ}

/-- If all the actual inputs of a word lie in the inner rectangle,
the cutoff changes neither the map nor its derivative at the initial point. -/
theorem word_eq_near {B C : ℕ → SlowPair → SlowPair} {n : ℕ} {x : SlowPair}
    (h : ArcBounds C n L)
    (hag : ∀ j < n, ∀ y, ‖y‖ ≤ c.rIn → C j y = B j y)
    (hin : ∀ j < n, ‖word ε C j x‖ < c.rIn) :
    word ε C n =ᶠ[𝓝 x] word ε B n := by
  suffices ∀ k ≤ n, word ε C k =ᶠ[𝓝 x] word ε B k from this n le_rfl
  intro k hk
  induction k with
  | zero => exact EventuallyEq.rfl
  | succ k ih =>
    have hcont := (h.differentiable ε (show k ≤ n by omega) x).continuousAt.norm
    filter_upwards [ih (by omega), hcont.eventually (gt_mem_nhds (hin k hk))] with y hy hg
    rw [word_succ, hag k hk _ hg.le, hy, word_succ]

/-- A fixed positive margin suffices, uniformly in the length of the word. -/
theorem inside_word {B : ℕ → SlowPair → SlowPair} {n : ℕ} {x : SlowPair}
    (h : ArcBounds B n L) (hε : 0 ≤ ε) (hL : 0 ≤ L) (hn : n ≤ 90)
    (hm : ‖x‖ + ε * (90 * L) < c.rIn) :
    ∀ j ≤ n, ‖word ε B j x‖ < c.rIn := by
  intro j hj
  have hb : (j : ℝ) ≤ 90 := by exact_mod_cast hj.trans hn
  have he := (h.displacement hε hj x).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hb hL) hε)
  exact (norm_le_norm_sub_add _ x).trans_lt ((add_le_add_left he _).trans_lt
    (by rwa [add_comm]))

/-! ## The limiting field -/

/-- Contribution of one elementary arc in the original coordinates. -/
def physical (C D : ℝ) (η : SlowPair) : SlowPair :=
  (C * η.2, -D * sin η.1 * cos η.1)

/-- Sum in the pendulum coordinates, allowing signed coefficients on each arc. -/
theorem summed_field (n : ℕ) (C D : ℕ → ℝ) (x : SlowPair) :
    (∑ j ∈ range n, translated (physical (C j) (D j)) x) =
    (-(∑ j ∈ range n, C j) * x.2, -(∑ j ∈ range n, D j) * sin x.1 * cos x.1) := by
  apply Prod.ext
  · simp only [Prod.fst_sum, translated, physical, reflectVelocity_apply, unphase,
      Prod.snd_add, add_zero, mul_neg, sum_neg_distrib, sum_mul, neg_mul]
  · simp only [Prod.snd_sum, translated, physical, reflectVelocity_apply, unphase,
      Prod.fst_add, sin_add_pi_div_two, cos_add_pi_div_two, neg_mul, mul_neg,
      neg_neg, sum_neg_distrib, sum_mul]
    simp only [mul_right_comm _ (cos x.1) (sin x.1)]

theorem field_from_arcs {n : ℕ} {C D : ℕ → ℝ} {α K : ℝ}
    (hc : ∑ j ∈ range n, C j = -α)
    (hd : ∑ j ∈ range n, D j = α * K ^ 2) (x : SlowPair) :
    (∑ j ∈ range n, translated (physical (C j) (D j)) x) =
      Pendulum.field α K x := by
  rw [summed_field, hc, hd, neg_neg]
  rfl

/-- The per-word quantities are sums of the arc integrals even when signs
are reset between successive arcs. -/
theorem signed_coefficients {n : ℕ} {h : ℝ} {c x v : ℝ → ℝ} {τ s : ℕ → ℝ}
    (hc : ∀ j < n, ContinuousOn c (Set.uIcc (τ j) (τ (j+1))))
    (hq : ∀ j < n, Passive.Solves h c x v (τ j) (τ (j+1)))
    (hr : ∀ j < n, ∀ t ∈ Set.uIcc (τ j) (τ (j+1)), x t ^ 2 + v t ^ 2 ≠ 0)
    (hs : ∀ j < n, s j ^ 2 = 1) :
    let C := fun j => Passive.C h (fun t => c (τ j + t))
      (fun t => s j * x (τ j + t)) (fun t => s j * v (τ j + t)) 0 (τ (j+1) - τ j)
    let D := fun j => Passive.D h (fun t => c (τ j + t))
      (fun t => s j * x (τ j + t)) (fun t => s j * v (τ j + t)) 0 (τ (j+1) - τ j)
    (∑ j ∈ range n, C j) = Passive.C h c x v (τ 0) (τ n) ∧
    (∑ j ∈ range n, D j) = Passive.D h c x v (τ 0) (τ n) := by
  obtain ⟨a, b⟩ := Passive.word_sums hc hq hr
  exact ⟨(sum_congr rfl (fun j hj =>
     Passive.C_signed_arc h (τ j) (τ (j+1)) c x v (hs j (mem_range.mp hj)))).trans a,
    (sum_congr rfl (fun j hj =>
     Passive.D_signed_arc h (τ j) (τ (j+1)) c x v (hs j (mem_range.mp hj)))).trans b⟩

/-! ## Elementary increments along a coded path -/

abbrev HitTable := Node → Parameter → SlowPair → SlowPair

/-- Pull the raw table back to pendulum coordinates before applying the cutoff. -/
def cutTable (c : ContDiffBump (0 : ℝ)) (T : HitTable) : HitTable :=
  fun i => clip c (fun p => translated (T i p))

variable {T : HitTable} {R r γ M δ : ℝ} {σ : ℤ → Word} {P : Word}
  {a b : ℤ → Point} {k : ℤ} {d : ℕ}

/-- Pulling back the section data needs no division by the detuning. -/
theorem uniform_cutTable
    (hd : ∀ i, ∀ p : SlowPair, ‖p‖ ≤ R → ∀ x, ‖x‖ ≤ c.rOut →
      ContDiffAt ℝ 2 (Function.uncurry (T i)) ((0, p), unphase x)) :
    ∃ r > 0, ∃ L ≥ 0, ∀ i, Regular (cutTable c T i) (box r R) L := by
  refine uniform_table (T := fun i p => translated (T i p)) (c := c) ?_
  intro i p hp x hx
  let u : Parameter × SlowPair := ((0, p), x)
  have hu : ContDiff ℝ 2 unphase :=
    reflectVelocity.contDiff.add contDiff_const
  have H := (hd i p hp x hx).comp u (f := fun y => (y.1, unphase y.2))
    (contDiffAt_fst.prodMk (hu.contDiffAt.comp u contDiffAt_snd))
  exact reflectVelocity.contDiff.contDiffAt.comp u H

/-- One table entry for each hit beginning at `start σ k`. -/
def step (T : HitTable) (σ : ℤ → Word) (a : ℤ → Point) (k : ℤ) (ε : ℝ) (j : ℕ) :
    SlowPair → SlowPair :=
  T (labels σ (start σ k + j)) (ε, a (start σ k + j))

/-- The corresponding phase of the bi-infinite periodic reference. -/
def reference (T : HitTable) (P : Word) (b : ℤ → Point) (j : ℕ) : SlowPair → SlowPair :=
  T (labels (fun _ => P) j) (0, b j)

theorem hits_le (P : Word) : P.hits ≤ 90 := by cases P <;> simp

theorem step_arcBounds (h : ∀ i, Regular (T i) (box r R) L)
    (ha : InBox R a) (he : |ε| ≤ r) (σ : ℤ → Word) (k : ℤ) (n : ℕ) :
    ArcBounds (step T σ a k ε) n L :=
  Regular.hits (T := fun j => T (labels σ (start σ k + j)))
    (u := fun j => (ε, a (start σ k + j))) (fun _ _ => h _)
    (fun _ _ => mem_box.mpr ⟨he, ha _⟩)


/-- The complete periodic arc determines the field on the inner region.
Only the active branch of the table is used. -/
theorem reference_sum {C D : ℕ → ℝ} {α K : ℝ} {x : SlowPair}
    (hA : ∀ j < P.hits, ∀ y, ‖y‖ ≤ c.rIn →
      reference T P b j (unphase y) = physical (C j) (D j) (unphase y))
    (hc : ∑ j ∈ range P.hits, C j = -α) (hd : ∑ j ∈ range P.hits, D j = α * K ^ 2)
    (hx : ‖x‖ < c.rIn) :
    (fun y => ∑ j ∈ range P.hits, reference (cutTable c T) P b j y)
      =ᶠ[𝓝 x] Pendulum.field α K := by
  filter_upwards [continuousAt_id.norm.eventually (gt_mem_nhds hx)] with y hy
  apply Eq.trans _ (field_from_arcs hc hd y)
  apply sum_congr rfl
  intro j hj
  rw [reference, cutTable, clip_inner _ _ _ (x := y) hy.le, translated, translated]
  exact congrArg reflectVelocity (hA j (mem_range.mp hj) y hy.le)

/-- The Lipschitz comparison includes the parameter displacement ε
and the frame displacement at most 2Rδ. -/
theorem parameter_gap {a b : Point} (hR : 0 ≤ R) (he : 0 ≤ ε) (hδ : 0 ≤ δ)
    (hab : dist a b ≤ 2 * R * δ) :
    ‖(ε, a) - ((0 : ℝ), b)‖ ≤ (1 + 2 * R) * (ε + δ) := by
  rw [dist_eq_norm] at hab
  rw [Prod.norm_def, Prod.fst_sub, Prod.snd_sub]
  simp only [sub_zero, Real.norm_of_nonneg he]
  exact max_le (by linarith [mul_nonneg hR he, mul_nonneg hR hδ])
    (by linarith [mul_nonneg hR he])

/-- Common multiplier for either word, independent of the tail length. -/
def budget (R L : ℝ) := 90 * (L * (1 + 2 * R))

theorem le_budget (hR : 0 ≤ R) (hL : 0 ≤ L) : L ≤ budget R L := by
  unfold budget
  linarith [mul_nonneg hL hR]

theorem discrepancy (h : ∀ i, Regular (T i) (box r R) L) (ha : InBox R a) (hb : InBox R b)
    (he : 0 ≤ ε) (her : ε ≤ r) (hδ : 0 ≤ δ)
    {j : ℕ} (hl : labels σ (start σ k + j) = labels (fun _ => P) j)
    (hd : dist (a (start σ k + j)) (b j) ≤ 2 * R * δ) (x : SlowPair) :
    ‖step T σ a k ε j x - reference T P b j x‖ ≤ L * (1 + 2 * R) * (ε + δ) ∧
    ‖fderiv ℝ (step T σ a k ε j) x - fderiv ℝ (reference T P b j) x‖ ≤
      L * (1 + 2 * R) * (ε + δ) := by
  have hR := (norm_nonneg _).trans (ha 0)
  have hm := h (labels (fun _ => P) j)
  have hc := hm.compare (p := (ε, a (start σ k + j))) (q := (0, b j)) (mem_box.mpr ⟨by rwa [abs_of_nonneg he], ha (start σ k + j)⟩)
    (mem_box.mpr ⟨by simpa using he.trans her, hb j⟩) x
  have hle := mul_le_mul_of_nonneg_left (parameter_gap hR he hδ hd) hm.nonneg
  rw [← mul_assoc] at hle
  rw [step, reference, hl]
  exact ⟨hc.1.trans hle, hc.2.trans hle⟩

theorem freeze {x : SlowPair} {V : SlowPair → SlowPair}
    (h : ∀ i, Regular (T i) (box r R) L) (ha : InBox R a) (hb : InBox R b)
    (he : 0 ≤ ε) (her : ε ≤ r) (hδ : 0 ≤ δ) (hM : budget R L ≤ M)
    (href : (fun y => ∑ j ∈ range P.hits, reference T P b j y) =ᶠ[𝓝 x] V)
    (halign : ∀ j : ℕ, j < P.hits →
      labels σ (start σ k + j) = labels (fun _ => P) j ∧
      dist (a (start σ k + j)) (b j) ≤ 2 * R * δ) :
    Discretize.FrozenAt ε δ M (step T σ a k ε) P.hits V x := by
  have h0 := he.trans her
  have hR := (norm_nonneg _).trans (ha 0)
  have hL := (h 0).nonneg
  have hdiff : ∀ j < P.hits, DifferentiableAt ℝ (reference T P b j) x := by
    intro j _
    exact (h _).diff (0, b j) (mem_box.mpr ⟨by simpa using h0, hb j⟩) x
  have hbnd := frozen_estimate (B := step T σ a k ε) (K := L * (1 + 2 * R))
    he hδ (hits_le P) (by positivity) hM hdiff href
    (fun j hj => discrepancy h ha hb he her hδ (halign j hj).1 (halign j hj).2 x)
  exact ⟨hbnd.1, hbnd.2⟩

variable {G : Node → Node → Point → Point} {s : Node → Node → ℝ}

/-- A window of d complete neighboring words controls *each* elementary
hit of its central word. This is valid even at depth zero. -/
theorem alignment
    (h : ∀ i j, Follows i j → Valid R γ (G i j) (s i j))
    (ha : IsOrbit R (OnPath G (labels σ)) a)
    (hb : IsOrbit R (OnPath G (labels (fun _ => P))) b)
    (hrun : ∀ t : ℤ, k - d ≤ t → t ≤ k + d → σ t = P) :
    ∀ j : ℕ, j < P.hits →
      labels σ (start σ k + j) = labels (fun _ => P) j ∧
      dist (a (start σ k + j)) (b j) ≤ 2 * R * γ ^ d := by
  intro j hj
  have he := labels_agree hrun hj (start σ k + j) (by omega) (by omega)
  rw [add_sub_cancel_left] at he
  exact ⟨he, ha.word_locality hb h hrun hj⟩

/-- An exactly constant two-sided code has zero discrepancy. -/
theorem constant_alignment
    (h : ∀ i j, Follows i j → Valid R γ (G i j) (s i j))
    (ha : IsOrbit R (OnPath G (labels σ)) a)
    (hb : IsOrbit R (OnPath G (labels (fun _ => P))) b)
    (hrun : ∀ t : ℤ, σ t = P) (k : ℤ) :
    ∀ j : ℕ, j < P.hits →
      labels σ (start σ k + j) = labels (fun _ => P) j ∧
      dist (a (start σ k + j)) (b j) ≤ 2 * R * 0 := by
  have hσ : σ = (fun _ => P) := funext hrun
  subst σ
  obtain rfl : a = b := (existsUnique_word_orbit h _).unique ha hb
  have hp : Function.Periodic (fun _ : ℤ => P) k := fun _ => rfl
  intro j _
  rw [add_comm, periodic_labels hp, ha.word_periodic h hp, dist_self, mul_zero]
  exact ⟨rfl, le_rfl⟩

/-- A finite run gives a two-sided window measured in complete copies. -/
theorem finite_window {a : ℤ} {N i : ℕ}
    (hrun : ∀ j : ℕ, j < N → σ (a + j) = P) (hi : i < N) :
    ∀ t : ℤ, a + i - (min i (N - 1 - i) : ℕ) ≤ t →
      t ≤ a + i + (min i (N - 1 - i) : ℕ) → σ t = P := by
  intro t hl hu
  rw [show t = a + (↑(t-a).toNat : ℤ) by omega]
  exact hrun _ (by omega)

/-- On the left tail count back from the last complete word of the run. -/
theorem left_window {a : ℤ} (hrun : ∀ t ≤ a, σ t = P) (hk : k ≤ a) :
    ∀ t : ℤ, k - (a-k).toNat ≤ t → t ≤ k + (a-k).toNat → σ t = P :=
  fun t _ ht => hrun t (by omega)

/-- On the right tail count from its marked first complete word. -/
theorem right_window {a : ℤ} (hrun : ∀ t ≥ a, σ t = P) (hk : a ≤ k) :
    ∀ t : ℤ, k - (k-a).toNat ≤ t → t ≤ k + (k-a).toNat → σ t = P :=
  fun t ht _ => hrun t (by omega)

/-- Frozen values and first variations along the actual coded orbit.
The reference has exactly the same incoming label at every hit, so the
comparison uses the same section frame. -/
theorem window_frozen {x : SlowPair} {V : SlowPair → SlowPair}
    (h : ∀ i j, Follows i j → Valid R γ (G i j) (s i j))
    (ha : IsOrbit R (OnPath G (labels σ)) a)
    (hb : IsOrbit R (OnPath G (labels (fun _ => P))) b)
    (hrun : ∀ t : ℤ, k - d ≤ t → t ≤ k + d → σ t = P)
    (hT : ∀ i, Regular (T i) (box r R) L)
    (he : 0 ≤ ε) (her : ε ≤ r) (hδ : γ ^ d ≤ δ) (hM : budget R L ≤ M)
    (href : (fun y => ∑ j ∈ range P.hits, reference T P b j y) =ᶠ[𝓝 x] V) :
    Discretize.FrozenAt ε δ M (step T σ a k ε) P.hits V x := by
  have h0 := h 0 0 (by decide)
  refine freeze hT ha.1 hb.1 he her ((pow_nonneg h0.rate_nonneg d).trans hδ) hM href ?_
  intro j hj
  obtain ⟨hl, hd⟩ := alignment h ha hb hrun j hj
  exact ⟨hl, hd.trans (mul_le_mul_of_nonneg_left hδ (mul_nonneg (by norm_num) h0.radius.le))⟩

/-- For a bi-infinite constant code the ε-perturbation remains, with no
switch contribution. -/
theorem constant_frozen {x : SlowPair} {V : SlowPair → SlowPair}
    (h : ∀ i j, Follows i j → Valid R γ (G i j) (s i j))
    (ha : IsOrbit R (OnPath G (labels σ)) a)
    (hb : IsOrbit R (OnPath G (labels (fun _ => P))) b)
    (hrun : ∀ t, σ t = P) (hT : ∀ i, Regular (T i) (box r R) L)
    (he : 0 ≤ ε) (her : ε ≤ r) (hM : budget R L ≤ M)
    (href : (fun y => ∑ j ∈ range P.hits, reference T P b j y) =ᶠ[𝓝 x] V) :
    Discretize.FrozenAt ε 0 M (step T σ a k ε) P.hits V x :=
  freeze hT ha.1 hb.1 he her le_rfl hM href (constant_alignment h ha hb hrun k)

/-- Return to the true elementary maps on the chosen neighborhood. -/
def trueWord (T : HitTable) (σ : ℤ → Word) (a : ℤ → Point) (k : ℤ)
    (ε : ℝ) (n : ℕ) (x : SlowPair) : SlowPair :=
  phase (word ε (step T σ a k ε) n (unphase x))

theorem uncut {x : SlowPair} {n : ℕ} (hM : 0 ≤ M) (he : 0 ≤ ε) (hn : n ≤ 90)
    (hB : ArcBounds (step (cutTable c T) σ a k ε) n M)
    (hm : ‖x‖ + ε * (90 * M) < c.rIn) :
    word ε (step (cutTable c T) σ a k ε) n =ᶠ[𝓝 x] trueWord T σ a k ε n := by
  have hi := inside_word hB he hM hn hm
  have heq : trueWord T σ a k ε n =
      word ε (fun j => translated (step T σ a k ε j)) n := by
    funext y
    rw [trueWord, phase_word, phase_unphase]
  rw [heq]
  exact word_eq_near (c := c) hB (fun j _ y hy => clip_inner c _ _ hy)
    (fun j hj => hi j hj.le)

/-- The actual uncut slow composition and its derivative have the
one-step Euler estimate, with the switch defect measured in whole words.
The parameters α and K are specified by the two complete-word sums. -/
theorem coded_word_error {x : SlowPair} {α K : ℝ} {C D : ℕ → ℝ}
    (h : ∀ i j, Follows i j → Valid R γ (G i j) (s i j))
    (ha : IsOrbit R (OnPath G (labels σ)) a)
    (hb : IsOrbit R (OnPath G (labels (fun _ => P))) b)
    (hrun : ∀ t : ℤ, k - d ≤ t → t ≤ k + d → σ t = P)
    (hT : ∀ i, Regular (cutTable c T i) (box r R) L)
    (hA : ∀ j < P.hits, ∀ y, ‖y‖ ≤ c.rIn →
      reference T P b j (unphase y) = physical (C j) (D j) (unphase y))
    (hc : ∑ j ∈ range P.hits, C j = -α) (hd : ∑ j ∈ range P.hits, D j = α * K ^ 2)
    (he : 0 ≤ ε) (her : ε ≤ r) (hM : budget R L ≤ M) (hs : 180 * ε * M ≤ 1)
    (hm : ‖x‖ + ε * (90 * M) < c.rIn) :
    let W := trueWord T σ a k ε P.hits
    let V := Pendulum.field α K
    DifferentiableAt ℝ W x ∧
    ‖W x - (x + ε • V x)‖ ≤ cost M * (ε ^ 2 + ε * γ ^ d) ∧
    ‖fderiv ℝ W x - (ContinuousLinearMap.id ℝ SlowPair + ε • fderiv ℝ V x)‖ ≤
      cost M * (ε ^ 2 + ε * γ ^ d) := by
  have h0 := h 0 0 (by decide)
  have hL := (hT 0).nonneg
  have hLM := (le_budget h0.radius.le hL).trans hM
  have hM0 := hL.trans hLM
  have hbnd := (step_arcBounds hT ha.1 (ε := ε) (by rwa [abs_of_nonneg he]) σ k P.hits).mono hLM
  have heg := uncut hM0 he (hits_le P) hbnd hm
  have hx : ‖x‖ < c.rIn := (le_add_of_nonneg_right (by positivity)).trans_lt hm
  have hf := window_frozen h ha hb hrun hT he her le_rfl hM (reference_sum hA hc hd hx)
  have hres := word_error hbnd he (pow_nonneg h0.rate_nonneg d) hM0 hs (hits_le P)
    hf.value hf.deriv
  refine ⟨heg.differentiableAt_iff.mp (hbnd.differentiable ε le_rfl x), ?_⟩
  rwa [heg.eq_of_nhds, heg.fderiv_eq (𝕜 := ℝ)] at hres

end Kirchhoff.Slow.Increments
