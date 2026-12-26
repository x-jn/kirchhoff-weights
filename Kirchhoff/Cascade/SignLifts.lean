module

public import Kirchhoff.Cascade.MarkTemplates
public import Kirchhoff.Cascade.TailSelection
public import Kirchhoff.Dynamics.Mark

@[expose] public section

/-!
# Matching the signed tails at every marked crossing

Use the two source coordinates of an edge to align it with the terminal
state of its predecessor. The new coordinate is free. Independent changes
of sign preserve the section estimates and every passive coefficient.
The construction is chronological on the infinite itinerary and uses
only two sign lifts of each edge when the first marked velocity is positive.
-/

noncomputable section

namespace Kirchhoff.Cascade

open Modal Modal.Mark Factors Set Function Filter
open scoped Topology

namespace ModalTail

variable {ι : Type*} [Fintype ι] {β T : ℝ} {h e : ι → ℝ} {z y : State ι}
  {τ : ℕ → ℝ}

private theorem signed_norm_le (he : ∀ j, e j ^ 2 = 1) (x : ι → ℝ) :
    ‖fun i => e i * x i‖ ≤ ‖x‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
  intro i
  have hs : ‖e i‖ = 1 := by
    rcases sq_eq_one_iff.mp (he i) with hp | hp <;> simp [hp]
  change ‖e i * x i‖ ≤ ‖x‖
  rw [norm_mul, hs, one_mul]
  exact norm_le_pi_norm x i

theorem norm_reflectPairs (he : ∀ j, e j ^ 2 = 1) (z : State ι) :
    ‖reflectPairs e z‖ = ‖z‖ := by
  have h (u : State ι) : ‖reflectPairs e u‖ ≤ ‖u‖ :=
    max_le_max (signed_norm_le he u.1) (signed_norm_le he u.2)
  exact le_antisymm (h z) (by simpa only [reflect_involution he] using h (reflectPairs e z))

theorem Returns.reflect (hr : Returns β h z y τ T) (he : ∀ j, e j ^ 2 = 1) :
    Returns β h (reflectPairs e z) (reflectPairs e y) τ T := by
  obtain ⟨C, q, hC, hq, hq', hx, ht⟩ := hr
  refine ⟨C, q, hC, hq, hq', ?_, ht⟩
  intro n
  have hs (u : State ι) : reflectPairs e u - reflectPairs e y = reflectPairs e (u - y) := by
    ext i <;> simp [reflectPairs, mul_sub]
  rw [flow_reflect he, hs, norm_reflectPairs he]
  exact hx n

theorem Returns.state_tendsto (hr : Returns β h z y τ T) :
    Tendsto (fun n => flow β h z (τ n)) atTop (𝓝 y) := by
  obtain ⟨C, q, _, hq, hq', hx, _⟩ := hr
  rw [tendsto_iff_norm_sub_tendsto_zero]
  apply squeeze_zero (fun _ => norm_nonneg _) hx
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq hq').const_mul C

/-- Positively oriented crossings cannot converge to the wrong sign of
a marked velocity. -/
theorem Returns.positive_sign {κ : Type*} [Fintype κ] [DecidableEq ι]
    {j : κ ↪ ι} {x : State κ} {v : κ → ℝ} {k : κ}
    (hr : Returns β h z (liftState j (reflectPairs v x)) τ T)
    (hv : v k ^ 2 = 1) (hx : 0 < x.2 k)
    (hp : ∀ᶠ n in atTop, 0 ≤ (flow β h z (τ n)).2 (j k)) : v k = 1 := by
  have hm := (continuous_apply (j k)).continuousAt.tendsto.comp hr.state_tendsto.snd_nhds
  have hn : 0 ≤ (liftState j (reflectPairs v x)).2 (j k) := ge_of_tendsto hm hp
  rw [liftState_snd] at hn
  rcases sq_eq_one_iff.mp hv with hv | hv
  · exact hv
  · change 0 ≤ v k * x.2 k at hn
    rw [hv] at hn
    linarith

end ModalTail


namespace SignLifts

open ModalTail MarkTemplates

abbrev Convention := ℕ → Bool → Fin 2 → ℝ

/-- The two retained signs determine a lift of the full edge. The third
coordinate vanishes at the source. -/
def extend (u : Fin 2 → ℝ) : Fin 3 → ℝ := ![u 0, u 1, 1]

def mark (v : Convention) : ℕ → Fin 2 → ℝ
  | 0 => 1
  | m + 1 => ((extend (mark v m * v m false)) ∘ embedPair true (Fin.ofNat 4 m)) * v m true

def edge (v : Convention) (m : ℕ) := extend (mark v m * v m false)

variable {v : Convention}

theorem extend_unit {u : Fin 2 → ℝ} (hu : ∀ i, u i ^ 2 = 1) :
    ∀ j, extend u j ^ 2 = 1 := by
  intro j
  fin_cases j <;> simp [extend, hu]

theorem mark_unit (hv : ∀ m d i, v m d i ^ 2 = 1) (m : ℕ) :
    ∀ i, mark v m i ^ 2 = 1 := by
  induction m with
  | zero => simp [mark]
  | succ m ih =>
    have he := extend_unit (u := mark v m * v m false)
      (fun i => by simp [mul_pow, ih, hv])
    intro i
    simp only [mark, Pi.mul_apply, comp_apply, mul_pow, hv, he, one_mul]

theorem edge_unit (hv : ∀ m d i, v m d i ^ 2 = 1) (m : ℕ) :
    ∀ j, edge v m j ^ 2 = 1 :=
  extend_unit (fun i => by simp [mul_pow, mark_unit hv, hv])

theorem match_sign (hv : ∀ m d i, v m d i ^ 2 = 1) (m : ℕ) (d : Bool) :
    (edge v m ∘ embedPair d (Fin.ofNat 4 m)) * v m d = mark v (m + d.toNat) := by
  cases d with
  | true => rfl
  | false =>
    funext i
    have h : edge v m (embedPair false (Fin.ofNat 4 m) i) =
        mark v m i * v m false i := by
      fin_cases i <;> simp [edge, extend, embedPair]
    simp only [Pi.mul_apply, comp_apply, h, mul_assoc, ← sq, hv, mul_one,
      Bool.toNat_false, Nat.add_zero]

theorem endpoint_F (r : Fin 4) : embedPair true r 0 = 0 ∨ embedPair true r 0 = 2 := by
  fin_cases r <;> decide

theorem mark_F (hf : ∀ m d, v m d 0 = 1) (m : ℕ) : mark v m 0 = 1 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [mark, Pi.mul_apply, comp_apply]
    rcases endpoint_F (Fin.ofNat 4 m) with h|h <;> rw [h] <;> simp [extend, hf, ih]

theorem finite_edges (hv : ∀ m d i, v m d i ^ 2 = 1) (hf : ∀ m d, v m d 0 = 1) (m : ℕ) :
    edge v m = ![1, 1, 1] ∨ edge v m = ![1, -1, 1] := by
  have h : edge v m 0 = 1 := by simp [edge, extend, mark_F hf, hf]
  rcases sq_eq_one_iff.mp (edge_unit hv m 1) with h1|h1
  · left
    funext i
    fin_cases i
    · exact h
    · exact h1
    · rfl
  · right
    funext i
    fin_cases i
    · exact h
    · exact h1
    · rfl

variable {β E a f g : ℝ} {p : ℕ} [NeZero p]

theorem key_edge (a f g : ℝ) (b : Values p) (m : ℕ) (d : Bool) :
    key a d (edgeData a f g b m) = atMark a f g b (m + d.toNat) := by
  cases d with
  | false =>
    have h := key_half a f g b (2*m)
    rw [show side (2*m) = false by simp [side], show (2*m)/2 = m by omega,
      show halfMark (2*m) = m by unfold halfMark; omega] at h
    exact h
  | true =>
    have h := key_half a f g b (2*m+1)
    rw [show side (2*m+1) = true by unfold side; exact decide_eq_true (by omega),
      show (2*m+1)/2 = m by omega,
      show halfMark (2*m+1) = m+1 by unfold halfMark; omega] at h
    exact h

theorem section_reflect {u : Fin 2 → ℝ} (hu : ∀ i, u i ^ 2 = 1) (hf : u 0 = 1)
    {x : Pair} (hx : x ∈ sectionSet β E 0) : reflectPairs u x ∈ sectionSet β E 0 := by
  refine ⟨?_, ?_, (energy_reflect hu β x).trans hx.2.2⟩
  · simp [reflectPairs, hx.1]
  · simpa [reflectPairs, hf] using hx.2.1

/-- The same limiting signed state appears in the coordinates of either
incident edge, even if the embeddings of the active pair differ. -/
theorem signed_returns (hv : ∀ m d i, v m d i ^ 2 = 1)
    (m : ℕ) (d : Bool) {h : Fin 3 → ℝ} {z : State (Fin 3)}
    {x : Pair} {τ : ℕ → ℝ} {T : ℝ}
    (hr : Returns β h z (liftState (embedPair d (Fin.ofNat 4 m))
      (reflectPairs (v m d) x)) τ T) :
    Returns β h (reflectPairs (edge v m) z)
      (liftState (embedPair d (Fin.ofNat 4 m))
        (reflectPairs (mark v (m + d.toNat)) x)) τ T := by
  have ht := hr.reflect (edge_unit hv m)
  rw [← liftState_reflect, ← reflect_mul, match_sign hv] at ht
  exact ht

theorem profile_unchanged (hv : ∀ m d i, v m d i ^ 2 = 1) (m : ℕ)
    (h : Fin 3 → ℝ) (z : State (Fin 3)) :
    profile β h (reflectPairs (edge v m) z) = profile β h z := by
  funext t
  rw [profile, flow_reflect (edge_unit hv m), coeff_reflect (edge_unit hv m)]
  rfl

theorem periodic_reflect {ι : Type*} [Fintype ι] {e h : ι → ℝ} {x : State ι} {T : ℝ}
    (he : ∀ i, e i ^ 2 = 1) (hp : Periodic (flow β h x) T) :
    Periodic (flow β h (reflectPairs e x)) T := by
  intro t
  rw [flow_reflect he, flow_reflect he, hp]

/-- Both families of cuts are taken on the positive marked section. -/
def Oriented (β : ℝ) (e : EdgeData) (z : State (Fin 3)) (L R : ℕ → ℝ) : Prop :=
  (∀ᶠ n in atTop, 0 ≤ (flow β (triple e) z (L n)).2 (embedPair false e.1 0)) ∧
  (∀ᶠ n in atTop, 0 ≤ (flow β (triple e) z (R n)).2 (embedPair true e.1 0))

/-- Once the two sign coordinates have been matched, the signed limits
of adjacent tails agree on the positive section. The entire passive
coefficient is unchanged on each edge. -/
theorem align {y : Key → Pair} {T : Key → ℝ} (b : Values p)
    (z : ℕ → State (Fin 3)) (L R : ℕ → ℕ → ℝ)
    (hsec : ∀ m, y (atMark a f g b m) ∈ sectionSet β E 0)
    (hret : ∀ m, Periodic (flow β (markFreq a f g b m) (y (atMark a f g b m)))
      (physicalDuration a f g b T m))
    (ht : ∀ m, HasTails a β y T (edgeData a f g b m) (z m) (L m) (R m))
    (ho : ∀ m, Oriented β (edgeData a f g b m) (z m) (L m) (R m)) :
    ∃ (u : ℕ → Fin 3 → ℝ) (s : ℕ → Pair),
      (∀ m, u m = ![1, 1, 1] ∨ u m = ![1, -1, 1]) ∧
      (∀ m i, u m i ^ 2 = 1) ∧
      (∀ m, s m ∈ sectionSet β E 0 ∧
        profile β (markFreq a f g b m) (s m) = coeffAt β a f g b y m ∧
        (∃ d : Fin 2 → ℝ, (∀ i, d i ^ 2 = 1) ∧ d 0 = 1 ∧
          s m = reflectPairs d (y (atMark a f g b m))) ∧
        Periodic (flow β (markFreq a f g b m) (s m)) (physicalDuration a f g b T m)) ∧
      ∀ m, let e := edgeData a f g b m
           let x := reflectPairs (u m) (z m)
           profile β (triple e) x = profile β (triple e) (z m) ∧
           Returns β (triple e) x (liftState (embedPair false e.1) (s m))
             (L m) (-duration a T false e) ∧
           Returns β (triple e) x (liftState (embedPair true e.1) (s (m+1)))
             (R m) (duration a T true e) := by
  unfold HasTails at ht
  choose v hv hL hR using ht
  have hf (m : ℕ) (d : Bool) : v m d 0 = 1 := by
    have hp : 0 < (y (key a d (edgeData a f g b m))).2 0 := by
      rw [key_edge]
      exact (hsec _).2.1
    cases d with
    | false => exact (hL m).positive_sign (hv m false 0) hp (ho m).1
    | true => exact (hR m).positive_sign (hv m true 0) hp (ho m).2
  refine ⟨edge v, fun m => reflectPairs (mark v m) (y (atMark a f g b m)),
    finite_edges hv hf, edge_unit hv, ?_, ?_⟩
  · intro m
    refine ⟨section_reflect (mark_unit hv m) (mark_F hf m) (hsec m), ?_,
      ⟨mark v m, mark_unit hv m, mark_F hf m, rfl⟩, periodic_reflect (mark_unit hv m) (hret m)⟩
    funext t
    rw [profile, flow_reflect (mark_unit hv m), coeff_reflect (mark_unit hv m)]
    rfl
  intro m
  refine ⟨profile_unchanged hv m _ _, ?_, ?_⟩
  · have h := hL m
    rw [liftedMark, signedState, key_edge] at h
    exact signed_returns hv m false h
  · have h := hR m
    rw [liftedMark, signedState, key_edge] at h
    exact signed_returns hv m true h

end SignLifts

end Kirchhoff.Cascade
