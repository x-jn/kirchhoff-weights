module

public import Unified.JoinEstimates
public import Unified.JoinBudget

@[expose] public section

/-! # From stopped return arcs to the hypotheses of compactness -/

noncomputable section
namespace Kirchhoff.Unified.Join
open Cascade.Frequencies Damping.Arcs Set Filter Kirchhoff.Duration

variable {ι : Type*} [DecidableEq ι] (e : ι ↪ ℕ) {β E : ℝ} {γ : ℝ → ℝ}
  {A B : ι → ℝ} {b : ℕ → ℕ} {P : ℕ → Finset ι}

abbrev Family (β : ℝ) (γ : ℝ → ℝ) (b : ℕ → ℕ) :=
  ∀ N : ℕ, Chain β (fun i => freq (e i)) (fun i => Real.sqrt β * γ (freq (e i))) (b N)

theorem of_chains (C : Family e β γ b)
    (hβ : β ∈ Ioc 0 (1/2)) (hE : E = β + 1/2)
    (hg : ∀ i, 0 ≤ γ (freq (e i)))
    (hb : StrictMono b) (h0 : b 0 = 0)
    {l u : ℕ → ℝ} (hl : ∀ j, 0 < l j) (hu : Summable u)
    (hd : ∀ N j, j < N → spans b (C N).step N j ∈ Icc (l j) (u j))
    (hi : ∀ N, 0 < N → (C N).level 0 0 = E)
    (hc : ∀ N, 0 < N → start (C N).paid (b N) ≤ E/4)
    (high : ∀ r : ℝ, ∀ᶠ j in atTop, ∀ i ∈ P j, r ≤ freq (e i))
    (ha : ∀ i, 0 ≤ A i) (hr : ∀ q : ℕ, Summable (fun i => freq (e i)^q * A i))
    (hs : 2 * (∑' i, A i ^ 2) ≤ E/4)
    (hp : ∀ N j, j < N → ∀ s ∈ Finset.Ico (b j) (b (j+1)),
      ∀ i ∈ (C N).I, i ∉ P j → ∀ t ∈ Icc 0 ((C N).D s),
        |(C N).x s i t| ≤ A i ∧ |(C N).v s i t| ≤ A i)
    (hB : ∀ i, ∀ᶠ N in atTop, i ∈ (C N).I →
      (C N).x 0 i 0 ^ 2 + (C N).v 0 i 0 ^ 2 ≤ B i ^ 2) :
    ∃ Q : Damping.Terminal.Approximation β E γ, Q.B = fill e B ∧
      Q.packet = (fun j => (P j).map e) ∧ Q.A = fill e A ∧
      Q.d = (fun N => spans b (C N).step N) ∧
      Q.X = (fun N => modes e (C N).I (C N).motion.X) ∧
      Q.V = (fun N => modes e (C N).I (C N).motion.V) := by
  let M (N : ℕ) := (C N).motion
  let X N := modes e (C N).I (M N).X
  let V N := modes e (C N).I (M N).V
  let d N := spans b (C N).step N
  have ht (N : ℕ) : start (d N) N = start (C N).step (b N) :=
    start_spans h0 le_rfl
  have hbN {N : ℕ} (hN : 0 < N) : 0 < b N := h0 ▸ hb hN
  have retained (N) (hN : 0 < N) {t} (h : t ∈ Icc 0 (start (d N) N)) :
      modalEnergy β (X N) (V N) t ∈ Icc (3*E/4) E := by
    rw [ht] at h
    unfold X V
    rw [total]
    exact (M N).bounds (hbN hN) (fun i _ => mul_nonneg (Real.sqrt_nonneg _) (hg i))
      (hi N hN) (hc N hN) h
  refine ⟨{
    hβ := hβ, hE := hE
    packet := fun j => (P j).map e
    high := ?_
    X := X, V := V, d := d, lo := l, hi := u
    lo_pos := hl, hi_sum := hu, duration := hd
    stopped := fun N j hj => ite_eq_right (not_lt_of_ge hj)
    support := ?_
    dx := ?_
    dv := ?_
    upper := ?_
    lower := fun N hN t h => (retained N hN h).1
    initial := ?_
    A := fill e A, nonneg := nonneg_fill e ha, rapid := rapid_fill e hr
    small := by rw [tsum_fill_sq]; exact hs
    passive := fun N j hj _ h _ hk => passive e (M N) ha hb h0 rfl hj (hp N j hj) h hk
    B := fill e B
    prepared := ?_
  }, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · intro r
    filter_upwards [high r] with j hj k hk
    obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hk
    exact hj i hi
  · intro N
    exact ⟨(C N).I.map e, fun t _ _ hn =>
      ⟨modes_off e _ hn t,modes_off e _ hn t⟩⟩
  · intro N t h k
    rw [ht N] at h ⊢
    exact (equations e γ (M N).solves h k).1
  · intro N t h k
    rw [ht N] at h ⊢
    exact (equations e γ (M N).solves h k).2
  · intro N t h
    rcases Nat.eq_zero_or_pos N with he|hn
    · subst N
      unfold X V
      rw [total, (M 0).no_steps h0 t]
      linarith [hβ.1]
    · exact (retained N hn h).2
  · intro N hN
    unfold X V
    rw [total, (M N).initial_energy (hbN hN), hi N hN]
  · intro k
    by_cases hk : k ∈ range e
    · obtain ⟨i,rfl⟩ := hk
      filter_upwards [eventually_gt_atTop 0, hB i] with N hN h
      exact prepared_one e (M N) (hbN hN) h
    · refine Eventually.of_forall fun N => ?_
      simp [X,V,modes,fill_off _ _ hk]

end Kirchhoff.Unified.Join
