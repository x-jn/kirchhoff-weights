module

public import Kirchhoff.Cascade.BandWidth
public import Kirchhoff.Analysis.GaussianMajorant
public import Kirchhoff.Cascade.Freeze
public import Kirchhoff.Cascade.Choices
public import Kirchhoff.Cascade.Trial

@[expose] public section

set_option linter.concreteInstances false

/-!
# Order of parameter choices

Fix the ideal frequencies and the uniform bounds for trial amplitudes and
their slow differences. The initial index is then taken sufficiently large.
Every integer scale above the prescribed threshold works. All the estimates
are uniform over the finite truncation and the admissible trial data.
-/

noncomputable section

namespace Kirchhoff.Cascade.Parameters

open Filter Real Frequencies Freeze
open Kirchhoff.Terminal.GaussianMajorant

variable {a α κ β E C ε L U η : ℝ} {Ω : Label → ℝ} {J K : ℕ}

/-- All waits are selected on the infinite itinerary. -/
def Window [Kirchhoff.Cascade.Growth] (K J : ℕ) (w : ℕ → ℕ) : Prop :=
  ∀ m, w m ∈ Finset.Icc (Waiting.base J m) (Waiting.base J m + 2 * (2*K+1))

theorem cast_base [Kirchhoff.Cascade.Growth] (J m : ℕ) : (Waiting.base J m : ℝ) = H J (m/4) := by
  rfl

theorem Window.cast [Kirchhoff.Cascade.Growth] {w : ℕ → ℕ} (hw : Window K J w) (m : ℕ) :
    H J (m/4) ≤ w m ∧ (w m : ℝ) ≤ H J (m/4) + ((2 * (2*K+1) : ℕ) : ℝ) := by
  rw [← cast_base, ← Nat.cast_add]
  exact_mod_cast Finset.mem_Icc.mp (hw m)

/-- Quantitative estimates after fixing the ideal factors. Each field is
derived below for every sufficiently large `J`. -/
structure Controls [Kirchhoff.Cascade.Growth] (a α κ β E C ε : ℝ) (Ω : Label → ℝ) (J : ℕ) : Prop where
  large : 1 ≤ J
  short : ∀ j : ℕ, H J j * δ κ J j ≤ ε
  weighted : (∑' l : ℕ, (1 + a^(2*l)) * R α J l ^ 2) < ε
  mass : ∀ e : Label ↪ ℕ, 2 * (∑' n, A e C α J n ^ 2) ≤ E / 2
  offsets : ∀ {N : ℕ} {n : ℕ → ℕ} {z : ℕ → ℕ → Label → ℝ},
    TrialBounds N n a C (R α J) z →
    0 ≤ terminal N (z (4*N) 0) ∧ terminal N (z (4*N) 0) < β / 2
  freeze : ∀ {N m k : ℕ} {n : ℕ → ℕ} {x v : ℕ → ℕ → Label → ℝ}
    {u t : Label → ℝ},
    (∀ p < 4 * N, (n p : ℝ) ≤ C * H J (p / 4)) →
    TrialBounds N n a C (R α J) x → TrialBounds N n a C (R α J) v →
    m < 4 * N → k ≤ n m →
    Observation N m a C (R α J) (x m k) u → Observation N m a C (R α J) (v m k) t →
    |passive N m u - terminal N (x (4 * N) 0)| +
      |passive N m t - terminal N (v (4 * N) 0)| ≤ ε * δ κ J (m / 4) ^ 2
  scaling : ∀ S : ℕ, exp (4 * κ * J) ≤ S → Admissible S Ω ∧
    ∀ j : ℕ, ∀ i : Label, |ρ S Ω a j i - Ω i / a ^ j| < ε * δ κ J j ^ 2

theorem eventually_controls [Kirchhoff.Cascade.Growth] [Speed a] (ha : 1 < a) (hα : 0 < α) (hκ : 0 < κ)
    (hk : κ = log a / 3) (hβ : 0 < β) (hE : 0 < E) (hC : 1 ≤ C)
    (hL : 0 < L) (hΩ : ∀ i : Label, L * a ^ i.1 ≤ Ω i) (hη : 0 < η)
    (hsep : ∀ i j : Label, i ≠ j → η * max (Ω i) (Ω j) ≤ |Ω i - Ω j|)
    (hε : 0 < ε) :
    ∀ᶠ J : ℕ in atTop, Controls a α κ β E C ε Ω J := by
  have h : Growth.rate ≤ κ := by rw [hk, Speed.slope_eq (a := a)]
  filter_upwards [eventually_ge_atTop 1, Gaussian.H_delta_small hκ h hε,
    (Gaussian.W_tendsto hα (zero_lt_one.trans ha)).eventually_lt_const hε,
    small hα hE C, offsets_small hα hβ, uniform_freeze hα ha hκ hk hC hε,
    eventually_uniform ha hL hη hκ hk hΩ hsep hε]
    with J hJ hshort hweighted hmass hoff hfreeze hscale
  exact ⟨hJ, hshort, hweighted, hmass, fun hz => hoff hz, hfreeze, hscale⟩

/-- The rounded scale is a single natural number for all truncations. -/
theorem Controls.scale_admissible [Kirchhoff.Cascade.Growth] (h : Controls a α κ β E C ε Ω J) :
    Admissible (scale κ J) Ω := (h.scaling _ (scale_ge κ J)).1

theorem Controls.scale_error [Kirchhoff.Cascade.Growth] (h : Controls a α κ β E C ε Ω J) (j : ℕ) (i : Label) :
    |ρ (scale κ J) Ω a j i - Ω i / a ^ j| < ε * δ κ J j ^ 2 :=
  (h.scaling _ (scale_ge κ J)).2 j i

/-- Consequences of a bounded waiting window for the physical steps. -/
structure Waits [Kirchhoff.Cascade.Growth] (K J : ℕ) (w : ℕ → ℕ) : Prop where
  window : Window K J w
  lower : ∀ m, H J (m / 4) ≤ (w m : ℝ)
  upper : ∀ m, (w m : ℝ) ≤ 2 * H J (m / 4)
  steps : ∀ m, (Trial.length w m : ℝ) ≤ 11 * H J (m / 4)

/-- The lower bound on the initial index is uniform even in the choice of
which waiting sequence in the specified window is used. -/
theorem eventually_waits [Kirchhoff.Cascade.Growth] (K : ℕ) :
    ∀ᶠ J : ℕ in atTop, ∀ w, Window K J w → Waits K J w := by
  filter_upwards [eventually_ge_atTop 1, wait_small ((2 * (2*K+1) : ℕ) : ℝ)]
    with J hJ hsmall w hw
  have hu := hsmall (w := w) (fun m => (hw.cast m).2)
  exact ⟨hw, fun m => (hw.cast m).1, hu, length_bound hJ le_rfl hu⟩

theorem Controls.trial [Kirchhoff.Cascade.Growth] {w : ℕ → ℕ} (h : Controls a α κ β E C ε Ω J)
    (hC : 11 ≤ C) (hw : Waits K J w) {N m k : ℕ}
    {x v : ℕ → ℕ → Label → ℝ} {u t : Label → ℝ}
    (hx : TrialBounds N (Trial.length w) a C (R α J) x)
    (hv : TrialBounds N (Trial.length w) a C (R α J) v)
    (hm : m < 4 * N) (hk : k ≤ Trial.length w m)
    (hu : Observation N m a C (R α J) (x m k) u)
    (ht : Observation N m a C (R α J) (v m k) t) :
    |passive N m u - terminal N (x (4 * N) 0)| +
      |passive N m t - terminal N (v (4 * N) 0)| ≤ ε * δ κ J (m / 4) ^ 2 :=
  h.freeze (fun p _ => (hw.steps p).trans
    (mul_le_mul_of_nonneg_right hC (Gaussian.H_nonneg _ _))) hx hv hm hk hu ht

open Elliptic Factors

/-- The phase and input data may depend on the fixed profiles. The rule
`w J` still precedes the choice of truncation, and even the final choice
of `J`. -/
def WithWaits [Kirchhoff.Cascade.Growth] (a α κ β E : ℝ) (Ω : Label → ℝ) (K : ℕ)
    (U : Label → ℕ → Op Phase) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ (v : Incoming Phase) (z : Outgoing Phase), ∃ w : ℕ → ℕ → ℕ,
    (∀ J, Window K J (w J)) ∧
    (∀ J m, ∀ t ∈ waitingTests K (hyper U) m,
      Crosses c (fun m t => U t.1 m) v z (w J) m t) ∧
    (∀ J N m, ∀ t ∈ finiteTests K N (hyper U) m,
      Crosses c (fun m t => U t.1 m) v z (w J) m t) ∧
    ∀ C : ℝ, 11 ≤ C → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ J : ℕ in atTop, Waits K J (w J) ∧ Controls a α κ β E C ε Ω J

variable {p : ℕ} [NeZero p] {f g lo hi : ℝ} {σ : Type*} [Finite σ]
  {b : Values p} {P D : σ → EdgeData → ℝ → ℝ} {T : σ → EdgeData → ℝ}

theorem withWaits [Kirchhoff.Cascade.Growth] [Speed a] (ha : 1 < a) (hα : 0 < α) (hκ : 0 < κ)
    (hk : κ = log a / 3) (hβ : 0 < β) (hE : 0 < E)
    (hL : 0 < L) (hΩ : ∀ i : Label, L * a ^ i.1 ≤ Factors.Ω a f g b i)
    (hη : 0 < η)
    (hsep : ∀ i j : Label, i ≠ j → η * max (Factors.Ω a f g b i) (Factors.Ω a f g b j)
      ≤ |Factors.Ω a f g b i - Factors.Ω a f g b j|)
    (he : Excludes a f g K b P T D) {V : Label → ℕ → Op Phase}
    (hv : MarkedPeriods a f g K b P T V) :
    WithWaits a α κ β E (Factors.Ω a f g b) K V := by
  obtain ⟨c, hc, hchoose⟩ := he.simultaneous (zero_lt_one.trans ha) hv
  refine ⟨c, hc, ?_⟩
  intro v z
  choose w hw hcross hf using hchoose v z
  refine ⟨w, hw, hcross, hf, ?_⟩
  intro C hC ε hε
  filter_upwards [eventually_waits K, eventually_controls ha hα hκ hk hβ hE
    (show 1 ≤ C by linarith) hL hΩ hη hsep hε] with J hJ hs
  exact ⟨hJ (w J) (hw J), hs⟩

open Function Set

/-- The two incident edges use a common physical period at each marked orbit.
The generation on each half determines the local units of time. -/
def Common (a f g : ℝ) (b : Values p)
    (P : σ → EdgeData → ℝ → ℝ) (T : σ → EdgeData → ℝ)
    (c : ℕ → ℝ → ℝ) (τ : ℕ → ℝ) : Prop :=
  (∀ m, Continuous (c m)) ∧ (∀ m, 0 < τ m) ∧
    ∀ r : ℕ, let d := a ^ (r / 2 / 4)
             let e := edgeData a f g b (r / 2)
             ∃ s, P s e = (fun t => c (halfMark r) (t / d)) ∧ T s e = d * τ (halfMark r)


/-- Select the width using only the original box and far-region constants.
Every sufficiently long factor period is then allowed. The profile
hypotheses concern only the active systems on their prescribed box.
The tested frequency, the exclusion statements, and the chronology of waits
are all conclusions of the construction. -/
theorem prepare [Kirchhoff.Cascade.Growth] [Speed a] {M B : ℝ} (ha : 1 < a) (hα : 0 < α) (hκ : 0 < κ)
    (hk : κ = log a / 3) (hβ : 0 < β) (hE : 0 < E)
    (hf : 0 < f) (hfg : f < g) (hlo : 0 < lo) (hhi : lo < hi)
    (hM : 0 < M) (hB : 0 < B) :
    ∀ᶠ K : ℕ in atTop, Width a α (f * lo) (g * hi) M B K ∧
      ∀ (p : ℕ) [NeZero p], 2 * K + 6 < p →
      ∀ (P : σ → EdgeData → ℝ → ℝ) (T : σ → EdgeData → ℝ) (D : σ → EdgeData → ℝ → ℝ),
      (∀ s m, Continuous (uncurry (fun b : box (p := p) lo hi =>
        P s (edgeData a f g b.val m)))) →
      (∀ s m, Continuous (fun b : box (p := p) lo hi => T s (edgeData a f g b.val m))) →
      (∀ s m, Continuous (uncurry (fun b : box (p := p) lo hi =>
        D s (edgeData a f g b.val m)))) →
      (∀ s m, ∀ b : Values p, b ∈ box lo hi → 0 < T s (edgeData a f g b m)) →
      (∀ s m, ∀ b : Values p, b ∈ box lo hi →
        ∀ t ∈ Icc 0 (T s (edgeData a f g b m)), 0 < P s (edgeData a f g b m) t) →
      (∀ s m, ∀ b : Values p, b ∈ box lo hi → ∀ t, 0 < D s (edgeData a f g b m) t) →
      (∀ s m, ∀ b : Values p, b ∈ box lo hi → ∃ L, ∀ t, |D s (edgeData a f g b m) t| ≤ L) →
      (∀ b : Values p, b ∈ box lo hi → ∃ c τ, Common a f g b P T c τ) →
      ∃ b : Values p, b ∈ box lo hi ∧ Excludes a f g K b P T D ∧
        Injective (Factors.Ω a f g b) ∧
        (∀ i : Label, f * lo * a ^ i.1 ≤ Factors.Ω a f g b i ∧
          Factors.Ω a f g b i ≤ g * hi * a ^ i.1) ∧
        (∃ η : ℝ, 0 < η ∧ ∀ i j : Label, i ≠ j →
          η * max (Factors.Ω a f g b i) (Factors.Ω a f g b j) ≤
            |Factors.Ω a f g b i - Factors.Ω a f g b j|) ∧
        ∃ c τ, Common a f g b P T c τ ∧
          MarkedPeriods a f g K b P T (physicalPeriods a f g b c τ) ∧
          WithWaits a α κ β E (Factors.Ω a f g b) K (physicalPeriods a f g b c τ) := by
  have hL := mul_pos hf hlo
  have hU := mul_pos (hf.trans hfg) (hlo.trans hhi)
  filter_upwards [eventually_width ha hα hL hU hM hB] with K hW
  refine ⟨hW, ?_⟩
  intro p _ hp P T D hP hT hD ht hp' hd hbnd hmarks
  obtain ⟨b, hb, hex, hij, hbd, η, hη, hsep⟩ :=
    choose_band_factors hp ha hf hfg hlo hhi P T D hP hT hD ht hp' hd hbnd
  obtain ⟨c, τ, hcommon⟩ := hmarks b hb
  have hv : MarkedPeriods a f g K b P T (physicalPeriods a f g b c τ) :=
    markedPeriods_of_common (zero_lt_one.trans ha) c τ hcommon.1 hcommon.2.1 hcommon.2.2
  exact ⟨b, hb, hex, hij, hbd, ⟨η, hη, hsep⟩, c, τ, hcommon, hv,
    withWaits ha hα hκ hk hβ hE hL (fun i => (hbd i).1) hη hsep hex hv⟩

/-- The lower bound on the initialization index can be enlarged after the
entire schedule has been fixed as a function of that index. A single
integer dilation and one infinite list of waits work for every cut. -/
theorem WithWaits.realize [Kirchhoff.Cascade.Growth] {V : Label → ℕ → Op Phase}
    (h : WithWaits a α κ β E Ω K V) :
    ∃ c : ℝ, 0 < c ∧ ∀ (v : Incoming Phase) (z : Outgoing Phase)
      (C : ℝ), 11 ≤ C → ∀ ε : ℝ, 0 < ε →
      ∀ Jmin : ℕ, ∃ (J S : ℕ) (w : ℕ → ℕ),
        Jmin ≤ J ∧ exp (4 * κ * J) ≤ S ∧ Admissible S Ω ∧
        (∀ j i, |ρ S Ω a j i - Ω i / a ^ j| < ε * δ κ J j ^ 2) ∧
        Waits K J w ∧ Controls a α κ β E C ε Ω J ∧
        (∀ m, ∀ t ∈ waitingTests K (hyper V) m,
          Crosses c (fun m t => V t.1 m) v z w m t) ∧
        ∀ N m, ∀ t ∈ finiteTests K N (hyper V) m,
          Crosses c (fun m t => V t.1 m) v z w m t := by
  obtain ⟨c, hc, choose⟩ := h
  refine ⟨c, hc, ?_⟩
  intro v z C hC ε hε Jmin
  obtain ⟨w, _, hcross, hfin, hlarge⟩ := choose v z
  obtain ⟨J, hmin, hw, hJ⟩ := ((eventually_ge_atTop Jmin).and (hlarge C hC ε hε)).exists
  exact ⟨J, scale κ J, w J, hmin, scale_ge κ J, hJ.scale_admissible, hJ.scale_error,
    hw, hJ, hcross J, hfin J⟩

/-- One concrete choice of exponents with strict slack. -/
theorem exponents {μ : ℝ} (hμ : 0 < μ) (ha : 1 < a) :
    0 < μ/8 ∧ μ/8 < μ/4 ∧ 0 < log a/10 ∧ log a/10 < log a/5 := by
  have := log_pos ha
  constructor
  · positivity
  exact ⟨by linarith, by positivity, by linarith⟩

/-- An admissible repetition period for the independent perturbations. -/
theorem period (K : ℕ) : 2 * K + 6 < 2 * K + 7 ∧ 0 < 2 * K + 7 := by omega

end Kirchhoff.Cascade.Parameters
