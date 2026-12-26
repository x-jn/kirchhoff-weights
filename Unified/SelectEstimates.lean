module

public import Unified.SelectUniform
public import Unified.SelectPath

@[expose] public section

/-!
# From the forecast to the outgoing selection hypotheses

All proposed integers use the same chronological sequence of period
angles. The transfer products themselves depend on the proposed integer
because the depth from the cut also depends on it.
-/

noncomputable section
namespace Kirchhoff.Unified.Select

open Cascade Cascade.Directions Cascade.PassiveRoute Weights.Phase Finset
open Forecast (Parameter Window)
open scoped Classical

variable {r : HalfStay.Route} {K M A B W n s L : ℕ} {S H : ℕ → ℝ} {e : ℕ → ℕ}
    {U : Label → ℕ → Op} {F : Label → Cell} {post : ℕ → Label → ℕ → Op} {i : Label}
    {p : Parameter} {u : ℕ → Parameter} {v : ℕ → ℕ → Parameter}
    {R C q ζ g V ε δ ξ τ : ℝ}

/-- The underlying period array always uses the same common prefix.
Only its cutoff and the actual return/flight positions depend on n. -/
def observe (s M : ℕ) (U : Label → ℕ → Op) (F : Label → Cell)
    (u : ℕ → Parameter) (v : ℕ → ℕ → Parameter) (post : ℕ → Label → ℕ → Op)
    (i : Label) (n : ℕ) : Trial :=
  ⟨i,M,s,n,path s U F v post n i,fun j => (F i).period (u j)⟩

theorem data_period (r : HalfStay.Route) (i : Label) (M : ℕ) :
    (r.data i (2*M)).U = r.U i M := by
  change r.U i (halfMark (2*M)) = _
  rw [show halfMark (2*M) = M by unfold halfMark; omega]

theorem data_flight (r : HalfStay.Route) (i : Label) (M : ℕ) :
    (r.data i (2*M)).flight = r.flight i M := by
  change r.flight i (2*M/2) = _
  rw [show 2*M/2 = M by omega]

theorem flight_close (h : Controlled (F i) (r.data i (2*M)) p R C q ζ) (hc : 0 ≤ C)
    (hw : Window A W B p g V ε u v) (he : ε ≤ R) (hn : n ∈ Icc A (A+W)) :
    ‖path s U F v post n i (s+n) - r.flight i M‖ ≤ C * (ε+ζ) := by
  have hf := hw.close n (mem_Icc.mp hn).2
  rw [path_flight hw,← data_flight]
  exact (h.flight _ (hf.trans he)).trans
    (mul_le_mul_of_nonneg_left (add_le_add hf le_rfl) hc)

theorem regular (h : Controlled (F i) (r.data i (2*M)) p R C q ζ) (hc : 0 ≤ C)
    (hw : Window A W B p g V ε u v) (he : ε ≤ R) (hn : n ∈ Icc A (A+W))
    (hb : M ∈ bands K i) (hell : ¬r.H i M) (hd : C*(ε+ζ) ≤ δ) (hv : C*V ≤ δ) :
    (observe s M U F u v post i n).Regular r K C q δ := by
  have hn' := mem_Icc.mp hn
  have hu (j : ℕ) (hj : j ≤ n) : ‖u j - p‖ ≤ R :=
    (hw.close _ (hj.trans hn'.2)).trans he
  have hu' (j : ℕ) (hj : j ≤ n) : C * (‖u j - p‖ + ζ) ≤ δ :=
    (mul_le_mul_of_nonneg_left (add_le_add (hw.close _ (hj.trans hn'.2)) le_rfl) hc).trans hd
  refine ⟨hb,hell,?_,?_,?_,?_,?_,?_,(h.moving hc hw he hn).trans hv⟩
  · intro k hk
    change k < n at hk
    dsimp only [observe]
    rw [path_arc hw hk]
    exact (h.arc _ (hu _ (Nat.sub_le ..)) k).1
  · intro j hj
    exact (h.period _ (hu j (Nat.le_of_lt hj))).1
  · intro k hk
    change k < n at hk
    dsimp only [observe]
    rw [path_arc hw hk]
    exact (h.arc _ (hu _ (Nat.sub_le ..)) k).2.trans (hu' _ (Nat.sub_le ..))
  · exact (flight_close h hc hw he hn).trans hd
  · intro j hj
    change j < n at hj
    dsimp only [observe]
    rw [← data_period]
    exact (h.period _ (hu _ hj.le)).2.trans (hu' _ hj.le)
  · intro k hk
    change k < n at hk
    dsimp only [observe]
    rw [path_arc hw hk]
    exact h.tail _ (hu _ (Nat.sub_le ..)) k

/-- The proof of the increment bounds uses the largest admissible
candidate. This suffices because the period sequence is common. -/
theorem estimates
    (hu : ∀ x : Trial, L ≤ x.n → x.Regular r K C q δ → x.Accurate r ξ τ)
    (h : ∀ i, M ∈ bands K i → Controlled (F i) (r.data i (2*M)) p R C q ζ)
    (hc : 0 ≤ C)
    (hw : Window (minimum S H M) (width K) B p g V ε u v) (he : ε ≤ R)
    (hL : L ≤ minimum S H M) (hd : C*(ε+ζ) ≤ δ) (hv : C*V ≤ δ) (hf : C*(ε+ζ) ≤ ξ) :
    OutgoingEstimates r S H e K M (path (middle S H e M) U F v post) ξ τ := by
  constructor
  · intro i hi _ _ n hn
    rw [norm_sub_rev]
    exact (flight_close (h _ hi) hc hw he hn).trans hf
  intro i hi hell _
  have ha (n : ℕ) (hn : n ∈ window S H K M) :
      (observe (middle S H e M) M U F u v post i n).Accurate r ξ τ :=
    hu _ (hL.trans (mem_Icc.mp hn).1)
      (regular (h _ hi) hc hw he hn hi hell hd hv)
  refine ⟨fun j => Elliptic.angle ((F i).period (u j)),?_,fun n hn => (ha _ hn).2⟩
  intro j _ hj
  exact (ha (minimum S H M + width K) (mem_Icc.mpr ⟨Nat.le_add_right ..,le_rfl⟩)).1 j hj

/-- The tolerances are chosen before the forecast, the old path and
the mark. There is no dependence on the number of earlier marks. -/
theorem outgoing (hr : Prepared r K) (hc : 0 ≤ C) (hq : 0 ≤ q) (hu : q < 1)
    (hξ : 0 < ξ) (hτ : 0 < τ) :
    ∃ L : ℕ, ∃ b : ℝ, 0 < b ∧ ∀ {M B : ℕ} {S H : ℕ → ℝ} {e : ℕ → ℕ}
      {U : Label → ℕ → Op} {F : Label → Cell} {post : ℕ → Label → ℕ → Op}
      {p : Parameter} {u : ℕ → Parameter} {v : ℕ → ℕ → Parameter}
      {R ζ g V ε : ℝ},
      (∀ i, M ∈ bands K i → Controlled (F i) (r.data i (2*M)) p R C q ζ) →
      Window (minimum S H M) (width K) B p g V ε u v → ε ≤ R →
      L ≤ minimum S H M → C*(ε+ζ) ≤ b → C*V ≤ b →
      OutgoingEstimates r S H e K M (path (middle S H e M) U F v post) ξ τ := by
  obtain ⟨L,δ,hd,ha⟩ := Trial.uniform hr hc hq hu hξ hτ
  refine ⟨L,min δ ξ,lt_min hd hξ,?_⟩
  intro M B S H e U F post p u v R ζ g V ε hf hw he hL h₁ h₂
  exact estimates ha hf hc hw he hL (le_min_iff.mp h₁).1
    (le_min_iff.mp h₂).1 (le_min_iff.mp h₁).2

end Kirchhoff.Unified.Select
