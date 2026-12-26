module

public import Unified.BootstrapSigned
public import Weights.InverseTrial

@[expose] public section

/-!
# The trial maps on the enlarged active ball

The old edge uses a mixed difference with the old physical data
frozen. On the appended edge the moving reference itself is the
center. The changes of effective parameters within a step and
between the two data sets are kept separate.
-/

noncomputable section
namespace Kirchhoff.Unified.Stage

open Weights.Inverse Cascade Cascade.UniformInverse
open Cascade.EdgeTypes Cascade.EdgeSampling Cascade.Factors
open Bootstrap (Reference Parameters evaluate Regular ExternalSize Domains)

variable {ρ H L D V V' B C α μ : ℝ}

def scalarReserve (ρ H L D : ℝ) := reserve ρ H D / (4*(L+1))

theorem scalarReserve_pos (hr : 0 < ρ) (hH : 1 ≤ H) (hL : 0 ≤ L) (hD : 0 < D) :
    0 < scalarReserve ρ H L D :=
  div_pos (reserve_pos hr hH hD) (by positivity)

theorem scalarReserve_le (hr : 0 < ρ) (hH : 1 ≤ H) (hL : 0 ≤ L) (hD : 0 < D) :
    scalarReserve ρ H L D ≤ reserve ρ H D ∧
    L * scalarReserve ρ H L D ≤ reserve ρ H D / 4 := by
  have h' := scalarReserve_pos hr hH hL hD
  have he : scalarReserve ρ H L D * (4*(L+1)) = reserve ρ H D :=
    div_mul_cancel₀ _ (by positivity)
  constructor
  · linarith only [he,h',mul_nonneg hL h'.le]
  · linarith only [he,h']

section Trial

variable {ι : Type} {S : ι → Type} [∀ k, Fintype (S k)] {M : ℕ}
    {m : Layout ι (Fin M)} {I : ∀ k, S k}
    {E : Type} [PseudoMetricSpace E]
    {P : Reference m S E} {q : Parameters m E} {Q : Set E} {p : E}
    {Y₀ Y : m.States S} {w u : Fin M → ℤ → ℝ}

theorem moving_trial_input (hr : 0 < ρ) (hH : 1 ≤ H) (hL : 0 ≤ L) (hD : 0 < D)
    (hα : 0 ≤ α) (hμ : α ≤ μ) (hLH : L ≤ H-1)
    (hp : Regular P I α L Q) (he : ExternalSize P I μ L Q)
    (h₀ : p ∈ Q) (hq : ∀ e i, q e i ∈ Q)
    (hnear : ∀ e i, dist (q e i) p ≤ scalarReserve ρ H L D)
    (hm : NodeBound m I α u (Y₀ - evaluate P q) C)
    (hy : NodeBound m I α w (Y-Y₀) D)
    (hu : ∀ e (i : Times m e), u e i.val * C ≤ reserve ρ H D / 4)
    (hw : ∀ e (i : Times m e), w e i.val * D ≤ reserve ρ H D / 2)
    (e : Fin M) (i : Times m e) :
    TrialInput (Profile.weight α (Wiring.external I (m.kind e)) i.val)
      (Y₀ e i) (Y e i) (P e i p) ρ H D := by
  refine trial_input hr hH hD
    (fun j => ⟨Profile.weight_pos _ _ _ _,Profile.weight_le hα _ _ _⟩) ?_ ?_ (hy e i) (hw e i)
  · intro j
    let s := Profile.weight α (Wiring.external I (m.kind e)) i.val j
    have hs : 0 ≤ s := (Profile.weight_pos ..).le
    have h₁ : ‖Y₀ e i j - P e i (q e i) j‖ ≤ s * (reserve ρ H D / 4) := by
      refine (hm e i j).trans ?_
      change u e i.val * s * C ≤ _
      rw [mul_comm _ s,mul_assoc]
      exact mul_le_mul_of_nonneg_left (hu e i) hs

    have h₂ : ‖P e i (q e i) j - P e i p j‖ ≤ s * (reserve ρ H D / 4) := by
      refine (hp e i j _ (hq e i) _ h₀).trans ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left (hnear e i) hL).trans
        (scalarReserve_le hr hH hL hD).2) hs
    exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
      ((add_le_add h₁ h₂).trans_eq (by change s * _ + s * _ = s * _; ring))
  · intro j hj
    have hj' : j ≠ I (m.kind e) := by
      rintro rfl
      simp [Profile.weight,Profile.exponent,Wiring.external_internal] at hj
    rw [Profile.weight,Profile.exponent,Wiring.external_other _ hj']
    exact he.weaken hL hLH hμ e i j hj' _ h₀

end Trial

variable {p M : ℕ} [NeZero p] {σ : Type}
    {a β E f g : ℝ} {b : Values p} {c : Cuts p σ} {x : Points p σ}
    {m : Layout (K p σ) (Fin (M+1))} {P : Reference m S (ℝ × ℝ)}
    {q q' : Parameters m (ℝ × ℝ)} {Q : Set (ℝ × ℝ)}
    {Y₀ Y G : m.States S} {w u : Fin (M+1) → ℤ → ℝ}

def activeParameter (a f g : ℝ) (b : Values p) (k : K p σ) (q : ℝ × ℝ) :
    Cut.Base (Axis k) := (q,EdgeTypes.freq a f g b k)

theorem activeParameter_dist (a f g : ℝ) (b : Values p) (k : K p σ) (q q' : ℝ × ℝ) :
    ‖activeParameter a f g b k q - activeParameter a f g b k q'‖ = dist q q' := by
  rw [← dist_eq_norm,activeParameter,activeParameter,Prod.dist_eq,dist_self,max_eq_left dist_nonneg]

/-- Compare two active inputs with the old forcing and old energy fixed. -/
def OldComparisons (a f g : ℝ) (b : Values p) (c : Cuts p σ)
    (q : Parameters m (ℝ × ℝ)) (Y₀ Y G : m.States S)
    (w : Fin (M+1) → ℤ → ℝ) (α B ε : ℝ) : Prop :=
  ∀ e : Fin (M+1), e.val < M → ∀ i i' : Times m e, i'.val = i.val+1 →
    let k := m.kind e
    let v := activeParameter a f g b k (q e i)
    let s := Profile.weight α (Wiring.external I k) i.val
    ∃ (F : Space (S k) → Space (S k)) (η : ℝ), η ≤ ε ∧ F (Y₀ e i) = Y₀ e i' ∧
      OutputComparison s (Y e i) (G e i) (F (Y e i)) (w e i.val * B) ∧
      Mixed ((c k).F v i.val)
        (fun j => rowTransfer (c k) (CutFrame.axis (phase k)) (Cut.tag i.val) j v)
        s F (Y₀ e i) (Y e i) η

/-- On the new edge the physical output is compared with the ideal
map at the trial parameters. The model uses the prescribed parameters. -/
def NewComparisons (a f g : ℝ) (b : Values p) (c : Cuts p σ)
    (q' : Parameters m (ℝ × ℝ)) (Y G : m.States S)
    (w : Fin (M+1) → ℤ → ℝ) (α B : ℝ) : Prop :=
  ∀ e : Fin (M+1), e.val = M → ∀ i i' : Times m e, i'.val = i.val+1 →
    let k := m.kind e
    let v' := activeParameter a f g b k (q' e i)
    OutputComparison (Profile.weight α (Wiring.external I k) i.val)
      (Y e i) (G e i) ((c k).F v' i.val (Y e i)) (w e i.val * B)

theorem trial_shots
    (hdom : Domains a β E f g b c x ρ H) (hr : 0 < ρ) (hH : 1 ≤ H)
    (hL : 0 ≤ L) (hD : 0 < D) (hα : 0 ≤ α) (hμ : α ≤ μ) (hLH : L ≤ H-1)
    (hV : H*V ≤ B) (hB : Real.exp α*L*V' ≤ B)
    (hp : Regular P I α L Q) (he : ExternalSize P I μ L Q)
    (hn : ∀ e i, P e i (β,E) = x (m.kind e) i.val)
    (ho : ∀ e (i i' : Times m e), i'.val = i.val+1 →
      (c (m.kind e)).F (activeParameter a f g b (m.kind e) (q e i))
        i.val (P e i (q e i)) = P e i' (q e i))
    (h₀ : (β,E) ∈ Q) (hq : ∀ e i, q e i ∈ Q)
    (hnear : ∀ e i, dist (q e i) (β,E) ≤ scalarReserve ρ H L D)
    (hm : NodeBound m I α u (Y₀ - evaluate P q) C)
    (hy : NodeBound m I α w (Y-Y₀) D)
    (hu : ∀ e (i : Times m e), u e i.val * C ≤ reserve ρ H D / 4)
    (hw : ∀ e (i : Times m e), w e i.val * D ≤ reserve ρ H D / 2)
    (hw₀ : ∀ e (i : Times m e), 0 ≤ w e i.val)
    (hfresh : ∀ e : Fin (M+1), e.val = M → ∀ i, Y₀ e i = P e i (q e i))
    (ht : ∀ e : Fin (M+1), e.val = M → ∀ i, dist (q' e i) (β,E) ≤ reserve ρ H D)

    (hs : ∀ e : Fin (M+1), e.val = M → ∀ i : Times m e,
      dist (q' e i) (q e i) ≤ w e i.val * V)
    (hd : ∀ e : Fin (M+1), e.val = M → ∀ i i' : Times m e, i'.val = i.val+1 →
      dist (q e i) (q e i') ≤ w e i.val * V')
    (hold : OldComparisons a f g b c (fun _ _ => (β,E)) Y₀ Y G w α B (reserve ρ H D))
    (hnew : NewComparisons a f g b c q' Y G w α B) :
    Shots m I (derivatives β E a f g b c x) α w Y₀ Y G H B (threshold H D) := by
  intro e i i' hi
  let k := m.kind e
  let v := activeParameter a f g b k (q e i)
  let v₀ := activeParameter a f g b k (β,E)
  let v' := activeParameter a f g b k (q' e i)
  have hti := moving_trial_input hr hH hL hD hα hμ hLH hp he h₀ hq hnear hm hy hu hw e i
  rw [hn] at hti
  have hs₀ : ‖v-v₀‖ ≤ reserve ρ H D :=
    (activeParameter_dist a f g b k _ _).trans_le
      ((hnear e i).trans (scalarReserve_le hr hH hL hD).1)
  have hz : (v₀,x k i.val) ∈ Cut.visits v₀ (x k) (Cut.tag i.val) := Cut.mem_visits _ _ _
  by_cases he' : e.val < M
  · obtain ⟨F,η,hη,hF,hout,hM⟩ := hold e he' i i' hi
    exact hti.old (q := v₀) (hdom k i.val α) hH hz
      (by change ‖v₀-v₀‖ ≤ _; rw [sub_self,norm_zero]; exact (reserve_pos hr hH hD).le)
      (fun _ => Profile.weight_pos ..) hF hout hM hη

  · have he'' : e.val = M := by omega
    have h₁ : ‖v'-v₀‖ ≤ reserve ρ H D :=
      (activeParameter_dist a f g b k _ _).trans_le (ht e he'' i)
    have h₂ : ‖v'-v‖ ≤ w e i.val * V :=
      (activeParameter_dist a f g b k _ _).trans_le (hs e he'' i)
    refine hti.fresh (q := v) (q' := v') (p := v₀) (hdom k i.val α) hH hz hs₀ h₁ (hw₀ e i)
      (hnew e he'' i i' hi) h₂ hV ?_
    intro j
    rw [hfresh e he'' i,hfresh e he'' i',ho e i i' hi]
    exact hp.drift hα hL hq hi (hw₀ e i) (hd e he'' i i' hi) hB j

end Kirchhoff.Unified.Stage
