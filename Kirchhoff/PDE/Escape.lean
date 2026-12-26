module

public import Kirchhoff.PDE.Power
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Loss of compactness at the terminal time

A finite set of active modes may change at every instant. A uniform lower bound
on their joint squared amplitude suffices, provided all their frequencies escape
to infinity. The estimates below work for an arbitrary filter, so they also hold
on every sequence approaching the terminal time from the left.
-/

noncomputable section

namespace Kirchhoff.Escape

open Filter Set
open scoped Topology

variable {ι κ : Type*} {l : Filter ι} {x v : ι → ℕ → ℝ} {c : ℝ}

/-- Every fixed low-frequency range eventually misses a finite packet of
squared amplitude at least `c`. Positivity of `c` is required in the conclusions. -/
def Escapes (l : Filter ι) (x v : ι → ℕ → ℝ) (c : ℝ) : Prop :=
  ∀ R : ℝ, ∀ᶠ t in l, ∃ F : Finset ℕ, (∀ n ∈ F, R ≤ freq n) ∧
    c ≤ ∑ n ∈ F, (x t n ^ 2 + v t n ^ 2)

/-- An eventual lower bound with a growing frequency cutoff gives escape. -/
theorem Escapes.of_moving {r : ι → ℝ} (hr : Tendsto r l atTop)
    (h : ∀ᶠ t in l, ∃ F : Finset ℕ, (∀ n ∈ F, r t ≤ freq n) ∧
      c ≤ ∑ n ∈ F, (x t n ^ 2 + v t n ^ 2)) :
    Escapes l x v c := by
  intro R
  filter_upwards [h, hr.eventually (eventually_ge_atTop R)] with t ht hR
  obtain ⟨F, hF, hsum⟩ := ht
  exact ⟨F, fun n hn => hR.trans (hF n hn), hsum⟩

/-- Time changes, including passage to subsequences, preserve escape. -/
theorem Escapes.reparam {f : κ → ι} {k : Filter κ} (h : Escapes l x v c)
    (hf : Tendsto f k l) : Escapes k (fun t => x (f t)) (fun t => v (f t)) c :=
  fun R => hf.eventually (h R)

/-- The two phase coordinates may scale by different factors. -/
theorem Escapes.rescale {a b : ℝ} (h : Escapes l x v c) :
    Escapes l (fun t n => a * x t n) (fun t n => b * v t n) (min (a^2) (b^2) * c) := by
  intro R
  filter_upwards [h R] with t ht
  obtain ⟨F, hF, hsum⟩ := ht
  refine ⟨F, hF, (mul_le_mul_of_nonneg_left hsum (le_min (sq_nonneg a) (sq_nonneg b))).trans ?_⟩
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun n _ => ?_
  rw [mul_add, mul_pow, mul_pow]
  exact add_le_add (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _))
    (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _))

/-- Lower bound on any positive weighted moment at one time. The summability
hypothesis ensures the infinite sum is the limit of its finite sums. -/
theorem moment_lower {x v : ℕ → ℝ} {p R : ℝ} {F : Finset ℕ}
    (hp : 0 ≤ p) (hR : 0 ≤ R) (hF : ∀ n ∈ F, R ≤ freq n)
    (hpacket : c ≤ ∑ n ∈ F, (x n ^ 2 + v n ^ 2))
    (hs : Summable (fun n => freq n ^ p * (x n ^ 2 + v n ^ 2))) :
    c * R ^ p ≤ ∑' n, freq n ^ p * (x n ^ 2 + v n ^ 2) := by
  rw [mul_comm]
  apply (mul_le_mul_of_nonneg_left hpacket (Real.rpow_nonneg hR p)).trans
  rw [Finset.mul_sum]
  refine le_trans (Finset.sum_le_sum ?_) (hs.sum_le_tsum F ?_)
  · intro n hn
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hR (hF n hn) hp)
      (add_nonneg (sq_nonneg _) (sq_nonneg _))
  · intro n _
    unfold freq
    positivity

/-- Each fixed positive exponent gives divergence along the whole filter. -/
theorem Escapes.weighted_tendsto (h : Escapes l x v c) (hc : 0 < c)
    {p : ℝ} (hp : 0 < p)
    (hs : ∀ᶠ t in l, Summable (fun n => freq n ^ p * (x t n ^ 2 + v t n ^ 2))) :
    Tendsto (fun t => ∑' n, freq n ^ p * (x t n ^ 2 + v t n ^ 2)) l atTop := by
  refine tendsto_atTop.2 fun M => ?_
  have hlim := (tendsto_rpow_atTop hp).const_mul_atTop hc
  obtain ⟨R, hR, hM⟩ := ((eventually_ge_atTop (0 : ℝ)).and
    (hlim.eventually (eventually_ge_atTop M))).exists
  filter_upwards [h R, hs] with t ht hst
  obtain ⟨F, hF, hsum⟩ := ht
  exact hM.trans (moment_lower hp.le hR hF hsum hst)

/-- A fixed candidate trace has arbitrarily small mass on every finite subset
above a sufficiently high cutoff. -/
theorem small_tail {a b : ℕ → ℝ} (hab : Summable (fun n => a n ^ 2 + b n ^ 2))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ R : ℝ, ∀ F : Finset ℕ, (∀ n ∈ F, R ≤ freq n) →
       ∑ n ∈ F, (a n ^ 2 + b n ^ 2) < δ := by
  obtain ⟨S, hS⟩ := summable_iff_vanishing_norm.mp hab δ hδ
  refine ⟨(S.sup id : ℕ) + (2 : ℝ), fun F hF => ?_⟩
  have hd : Disjoint F S := by
    refine Finset.disjoint_left.mpr fun n hn hn' => ?_
    have hle : n ≤ S.sup id := Finset.le_sup (f := id) hn'
    have hr : (n : ℝ) ≤ (S.sup id : ℕ) := Nat.cast_le.mpr hle
    have hfreq := hF n hn
    unfold freq at hfreq
    linarith
  have hb := hS F hd
  rw [Real.norm_eq_abs] at hb
  exact (le_abs_self _).trans_lt hb

/-- The energy-space distance from every fixed square summable pair eventually
has a uniform positive lower bound, independent of that pair. -/
theorem Escapes.separated (h : Escapes l x v c) (hc : 0 < c)
    {a b : ℕ → ℝ} (hab : Summable (fun n => a n ^ 2 + b n ^ 2))
    (hd : ∀ᶠ t in l, Summable (fun n => (x t n - a n)^2 + (v t n - b n)^2)) :
    ∀ᶠ t in l, c / 4 ≤ ∑' n, ((x t n - a n)^2 + (v t n - b n)^2) := by
  obtain ⟨R, hR⟩ := small_tail hab (δ := c / 4) (by positivity)
  filter_upwards [h R, hd] with t ht hdt
  obtain ⟨F, hF, hsum⟩ := ht
  have hi : ∑ n ∈ F, (x t n ^ 2 + v t n ^ 2) ≤
      2 * ∑ n ∈ F, ((x t n - a n)^2 + (v t n - b n)^2) +
      2 * ∑ n ∈ F, (a n ^ 2 + b n ^ 2) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun n _ => by
      nlinarith [sq_nonneg (x t n - 2 * a n), sq_nonneg (v t n - 2 * b n)]
  have hdist := hdt.sum_le_tsum F (fun _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _))
  linarith [hR F hF]

/-- No net converging to the terminal filter can have a strong limit. -/
theorem Escapes.no_strong_subseq (h : Escapes l x v c) (hc : 0 < c)
    {a b : ℕ → ℝ} (hab : Summable (fun n => a n ^ 2 + b n ^ 2))
    (hd : ∀ᶠ t in l, Summable (fun n => (x t n - a n)^2 + (v t n - b n)^2))
    {f : κ → ι} {k : Filter κ} [k.NeBot] (hf : Tendsto f k l) :
    ¬ Tendsto (fun j => ∑' n, ((x (f j) n - a n)^2 + (v (f j) n - b n)^2)) k (𝓝 0) := by
  intro hs
  have := ge_of_tendsto hs (hf.eventually (h.separated hc hab hd))
  exact (not_le.mpr (by positivity : 0 < c / 4)) this

/-- An identity near the endpoint suffices to transfer the frequency estimate. -/
theorem Escapes.congr {x' v' : ι → ℕ → ℝ} (h : Escapes l x v c)
    (hx : ∀ᶠ t in l, ∀ n, x' t n = x t n) (hv : ∀ᶠ t in l, ∀ n, v' t n = v t n) :
    Escapes l x' v' c := by
  intro R
  filter_upwards [h R, hx, hv] with t ht hxt hvt
  rw [funext hxt, funext hvt]
  exact ht

variable {u : ℝ → ℝ → ℝ} {T : ℝ}

theorem no_strong_subsequence (hT : 0 < T) (hc : 0 < c)
    (h : Escapes (𝓝[<] T) (fun t n => freq n * coeff (u t) n)
      (fun t n => coeff (velocity u t) n) c)
    (hd : ∀ t ∈ Ico 0 T, InDomain (1 / 2) (u t) ∧ InDomain 0 (velocity u t))
    {a b : ℕ → ℝ} (hab : Summable (fun n => a n ^ 2 + b n ^ 2))
    {f : κ → ℝ} {k : Filter κ} [k.NeBot] (hf : Tendsto f k (𝓝[<] T)) :
    ¬ Tendsto (fun j => ∑' n, energyDiff u (f j) a b n) k (𝓝 0) := by
  refine h.no_strong_subseq hc hab ?_ hf
  filter_upwards [Ico_mem_nhdsLT hT] with t ht
  exact summable_energyDiff (hd t ht).1 (hd t ht).2 hab

/-- Both conclusions of the statement follow for the same trajectory. -/
theorem terminal {x v : ℝ → ℕ → ℝ} (hT : 0 < T) (hc : 0 < c)
    (h : Escapes (𝓝[<] T) x v c)
    (hx : ∀ t ∈ Ico 0 T, ∀ n, freq n * coeff (u t) n = x t n)
    (hv : ∀ t ∈ Ico 0 T, ∀ n, coeff (velocity u t) n = v t n)
    (hd : ∀ t ∈ Ico 0 T, ∀ s : ℝ, 0 ≤ s → InDomain s (u t) ∧ InDomain s (velocity u t)) :
    NoStrongTrace u T ∧
      ∀ σ : ℝ, 0 < σ →
        Tendsto (fun t => normSq (1 / 2 + σ) (u t) + normSq σ (velocity u t)) (𝓝[<] T) atTop := by
  have ht : ∀ᶠ t in 𝓝[<] T, t ∈ Ico 0 T := Ico_mem_nhdsLT hT
  have h' : Escapes (𝓝[<] T) (fun t n => freq n * coeff (u t) n)
      (fun t n => coeff (velocity u t) n) c :=
    h.congr (ht.mono hx) (ht.mono hv)
  constructor
  · intro a b hab
    have he : ∀ t ∈ Ico 0 T, InDomain (1 / 2) (u t) ∧ InDomain 0 (velocity u t) :=
      fun t h₀ => ⟨(hd t h₀ _ (by positivity)).1, (hd t h₀ _ le_rfl).2⟩
    exact ⟨fun t h₀ => summable_energyDiff (he t h₀).1 (he t h₀).2 hab,
      no_strong_subsequence hT hc h' he hab tendsto_id⟩
  · intro σ hσ
    have he : ∀ᶠ t in 𝓝[<] T, InDomain (1 / 2 + σ) (u t) ∧ InDomain σ (velocity u t) :=
      ht.mono fun t h₀ => ⟨(hd t h₀ _ (by positivity)).1, (hd t h₀ _ hσ.le).2⟩
    refine (h'.weighted_tendsto hc (p := 4 * σ) (by positivity) ?_).congr' ?_
    · exact he.mono fun _ hh => summable_weightedEnergy hh.1 hh.2
    · exact he.mono fun _ hh => (weightedEnergy_eq hh.1 hh.2).symm

/-- The exclusion of a strong subsequence in the product of the two real
sequence spaces, with the same energy coordinate map as in the statement. -/
theorem no_strong_energyPath (hT : 0 < T) (hc : 0 < c)
    (h : Escapes (𝓝[<] T) (fun t n => freq n * coeff (u t) n)
      (fun t n => coeff (velocity u t) n) c)
    (hd : ∀ t ∈ Ico 0 T, InDomain (1 / 2) (u t) ∧ InDomain 0 (velocity u t))
    {f : κ → ℝ} {k : Filter κ} [k.NeBot] (hf : Tendsto f k (𝓝[<] T))
    (p : EnergySeq × EnergySeq) :
    ¬ Tendsto (fun j => energyPath u T hd (f j)) k (𝓝 p) := by
  intro hp
  have ht : Ico 0 T ∈ map f k := hf (Ico_mem_nhdsLT hT)
  have hs := (energyPath_tendsto_iff hd ht p).mp (tendsto_map'_iff.mpr hp)
  exact no_strong_subsequence hT hc h hd
    (p.1.summable_sq.add p.2.summable_sq) hf (tendsto_map'_iff.mp hs)

/-- Bounds valid on every sufficiently late generation hold in the entire
left neighbourhood of the terminal time. Endpoints are included. -/
theorem eventually_generation {τ : ℕ → ℝ} {P : ℝ → Prop} (hτ : StrictMono τ)
    (hT : Tendsto τ atTop (𝓝 T)) (h : ∀ᶠ j in atTop, ∀ t ∈ Icc (τ j) (τ (j + 1)), P t) :
    ∀ᶠ t in 𝓝[<] T, P t := by
  obtain ⟨J, hJ⟩ := eventually_atTop.1 h
  filter_upwards [Ico_mem_nhdsLT (hτ.gt_of_tendsto hT J)] with t ht
  by_contra hn
  have hle : ∀ j ≥ J, τ j ≤ t := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base => exact ht.1
    | succ j hj ih => exact le_of_not_ge fun hge => hn (hJ j hj t ⟨ih, hge⟩)
  obtain ⟨j, hj, hlt⟩ := ((eventually_ge_atTop J).and (hT.eventually_const_lt ht.2)).exists
  exact (hle j hj).not_gt hlt

/-- The shifted energy identity already forces an amplitude bound at the
parameters of the string. For `S ≥ 1` it is immediate. For `S ≤ 1`, shifting
the potential does not increase it and its value is at most `S`. -/
theorem shifted_amplitude_bound {β E B G S V : ℝ} (hβ : β ≤ 1 / 2) (hE : E ≤ 1)
    (hB : 0 ≤ B) (hB' : B ≤ 2 * β) (hG : 0 ≤ G) (hS : 0 ≤ S) (hV : 0 ≤ V)
    (he : E + G = V + β * (S - B) + (S - B) ^ 2 / 2) :
    E ≤ S + V := by
  rcases le_total 1 S with hs | hs
  · linarith only [hs, hE, hV]
  have hm : β * (S - B) + (S - B) ^ 2 / 2 ≤ β * S + S ^ 2 / 2 := by
    nlinarith only [mul_nonneg hS hB, mul_le_mul_of_nonneg_right hB' hB]
  have hm' : β * S + S ^ 2 / 2 ≤ S := by
    nlinarith only [mul_le_mul_of_nonneg_right hs hS, mul_le_mul_of_nonneg_right hβ hS]
  linarith only [he, hm, hm', hG]

/-- Active mass is bounded below at each instant, independently of how many
passive labels remain in the system. This also applies to finite label types. -/
theorem active_lower {α : Type*} {β E B G : ℝ} {x v : α → ℝ} (F : Finset α)
    (hx : Summable (fun i => x i ^ 2)) (hv : Summable (fun i => v i ^ 2))
    (hβ : β ≤ 1 / 2) (hE : E ≤ 1) (hB : 0 ≤ B) (hB' : B ≤ 2 * β) (hG : 0 ≤ G)
    (he : E + G = (∑' i, v i ^ 2) + β * ((∑' i, x i ^ 2) - B) +
      ((∑' i, x i ^ 2) - B) ^ 2 / 2)
    (hp : (∑' i : ↑((↑F : Set α)ᶜ), (x i ^ 2 + v i ^ 2)) ≤ E - c) :
    c ≤ ∑ i ∈ F, (x i ^ 2 + v i ^ 2) := by
  have h := shifted_amplitude_bound hβ hE hB hB' hG
    (tsum_nonneg (fun i => sq_nonneg (x i))) (tsum_nonneg (fun i => sq_nonneg (v i))) he
  rw [← hx.tsum_add hv, ← (hx.add hv).sum_add_tsum_compl (s := F)] at h
  linarith only [h, hp]

/-- The terminal offsets are kept fixed. A square-summable passive majorant
then gives a common bound for the full active set, including at joins. -/
theorem active_of_passive {β E B G cap : ℝ} {x v a : ℕ → ℝ} {F : Finset ℕ}
    (hβ : β ∈ Ioc 0 (1 / 2)) (hE : E ∈ Ioc 0 1) (hB : B ∈ Icc 0 (β / 2))
    (hG : 0 ≤ G) (hx : Summable (fun n => x n ^ 2)) (hv : Summable (fun n => v n ^ 2))
    (he : (∑' n, v n ^ 2) + (β - B) * (∑' n, x n ^ 2) + (∑' n, x n ^ 2) ^ 2 / 2 =
      E + G + β * B - B ^ 2 / 2)
    (ha : Summable (fun n => a n ^ 2)) (hcap : 2 * (∑' n, a n ^ 2) ≤ cap)
    (hpass : ∀ n ∉ F, |x n| ≤ a n ∧ |v n| ≤ a n) :
    E - cap ≤ ∑ n ∈ F, (x n ^ 2 + v n ^ 2) := by
  refine active_lower F hx hv hβ.2 hE.2 hB.1 (by linarith [hB.2, hβ.1]) hG ?_ ?_
  · linarith only [he]
  rw [sub_sub_cancel]
  rw [← ha.tsum_mul_left] at hcap
  refine le_trans ?_ hcap
  refine Summable.tsum_le_tsum_of_inj Subtype.val Subtype.val_injective
    (fun n _ => by positivity) ?_ ((hx.add hv).subtype _) (ha.mul_left 2)
  intro n
  obtain ⟨h₁, h₂⟩ := hpass n n.2
  rw [two_mul]
  exact add_le_add (sq_le_sq.mpr (h₁.trans (le_abs_self _)))
    (sq_le_sq.mpr (h₂.trans (le_abs_self _)))

/-- The active modes may be indexed by any label type. Injectivity of the
frequency assignment prevents counting a single sine mode twice. -/
theorem Escapes.of_labels {α : Type*} {x v : ℝ → ℕ → ℝ} {X V : ℝ → α → ℝ}
    (e : α ↪ ℕ) {τ r : ℕ → ℝ} (hτ : StrictMono τ) (hT : Tendsto τ atTop (𝓝 T))
    (hr : Tendsto r atTop atTop)
    (hx : ∀ t i, x t (e i) = X t i) (hv : ∀ t i, v t (e i) = V t i)
    (h : ∀ j t, t ∈ Icc (τ j) (τ (j + 1)) → ∃ A : Finset α,
      (∀ i ∈ A, r j ≤ freq (e i)) ∧ c ≤ ∑ i ∈ A, (X t i ^ 2 + V t i ^ 2)) :
    Escapes (𝓝[<] T) x v c := by
  intro R
  apply eventually_generation hτ hT
  filter_upwards [hr.eventually (eventually_ge_atTop R)] with j hj
  intro t ht
  obtain ⟨A, hA, hsum⟩ := h j t ht
  refine ⟨A.image e, ?_, ?_⟩
  · intro n hn
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hn
    exact hj.trans (hA i hi)
  · rw [Finset.sum_image e.injective.injOn]
    simpa only [hx, hv] using hsum

/-- The geometric cascade, with the active set allowed to change within the
generation or at a junction. -/
theorem Escapes.of_generations {α : Type*} {x v : ℝ → ℕ → ℝ} {X V : ℝ → α → ℝ}
    (e : α ↪ ℕ) {τ : ℕ → ℝ} {r a : ℝ} (hτ : StrictMono τ) (hT : Tendsto τ atTop (𝓝 T))
    (hr : 0 < r) (ha : 1 < a)
    (hx : ∀ t i, x t (e i) = X t i) (hv : ∀ t i, v t (e i) = V t i)
    (h : ∀ j t, t ∈ Icc (τ j) (τ (j + 1)) → ∃ A : Finset α,
      (∀ i ∈ A, r * a ^ j ≤ freq (e i)) ∧ c ≤ ∑ i ∈ A, (X t i ^ 2 + V t i ^ 2)) :
    Escapes (𝓝[<] T) x v c :=
  Escapes.of_labels e hτ hT ((tendsto_pow_atTop_atTop_of_one_lt ha).const_mul_atTop hr) hx hv h

end Kirchhoff.Escape
