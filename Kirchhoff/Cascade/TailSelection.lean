module

public import Kirchhoff.Cascade.MarkedSelection
public import Kirchhoff.Cascade.ModalTail

@[expose] public section

/-!
# Signed modal tails on the active parameter box

The two limiting modal states can have independently chosen signs. These
signs may vary with the particular edge and the parameters. Their scalar
coefficients coincide with the ones used in the tests for the passive
route. An embedded planar connection is treated in the same coordinates
as a switch.
-/

noncomputable section

namespace Kirchhoff.Cascade.MarkTemplates

open Set Function Modal Factors PassiveRoute ModalTail

variable {σ : Type*} {p : ℕ} [NeZero p] {a β f g lo hi : ℝ}
    {y : Key → Pair} {T : Key → ℝ} {e : EdgeData}
    {S : Set EdgeData} {V : Set Key} {v : σ → Bool → Fin 2 → ℝ}
    {w : σ → EdgeData → State (Fin 3)} {L R : σ → EdgeData → ℕ → ℝ}

/-- The marked state in the three-mode coordinates of the edge. -/
def liftedMark (a : ℝ) (y : Key → Pair) (d : Bool) (e : EdgeData) (u : Fin 2 → ℝ) :=
  liftState (embedPair d e.1) (signedState a y u d e)

/-- The two geometric tail estimates for a single connection. The signs
are existential at this particular edge, without any continuity requirement. -/
def HasTails (a β : ℝ) (y : Key → Pair) (T : Key → ℝ) (e : EdgeData)
    (z : State (Fin 3)) (L R : ℕ → ℝ) : Prop :=
  ∃ u : Bool → Fin 2 → ℝ, (∀ d j, u d j ^ 2 = 1) ∧
    Returns β (triple e) z (liftedMark a y false e (u false)) L (-duration a T false e) ∧
    Returns β (triple e) z (liftedMark a y true e (u true)) R (duration a T true e)

theorem markedCoeffs_signed (hv : ∀ s d j, v s d j ^ 2 = 1)
    (s : σ) (d : Bool) {u : Fin 2 → ℝ} (hu : ∀ j, u j ^ 2 = 1) :
    markedCoeffs β a y v (s,d) e =
      profile β (endpoint d e) (signedState a y u d e) := by
  funext t
  simp only [markedCoeffs, profiles, branchStates, profile, signedState, flow_reflect (hv s d),
    coeff_reflect (hv s d), flow_reflect hu, coeff_reflect hu]

/-- Geometric approach in the actual modal states suffices to verify
the two scalar approach estimates of the passive selection. -/
theorem regular_of_returns (ha : 0 < a) (hβ : 0 < β) (s : σ)
    (hv : ∀ s d j, v s d j ^ 2 = 1)
    (he : ∀ d, key a d e ∈ V)
    (hω : ∀ d i, triple e (embedPair d e.1 i) = endpoint d e i)
    (hT : ∀ k ∈ V, 0 < T k)
    (hret : ∀ k ∈ V, flow β k.2 (y k) (T k) = y k)
    (hr : HasTails a β y T e (w s e) (L s e) (R s e)) :
    (family a β y T v w L R s e).Regular := by
  obtain ⟨u, hu, hL, hR⟩ := hr
  have hp := signed_period (hu false) hret (he false)
  rw [family, markedCoeffs_signed hv s false (hu false), markedCoeffs_signed hv s true (hu true)]
  exact piece_regular _ _ (hω false) (hω true) hβ (duration_pos ha hT (he false))
    (duration_pos ha hT (he true)) hp hL hR

/-- The signed connection family gives the input to the simultaneous
choice of the periodic factors and the waiting rule. -/
theorem continuation_of_returns (ha : 0 < a) (hβ : 0 < β)
    (hbox : ∀ b : Values p, b ∈ box lo hi → ∀ m, edgeData a f g b m ∈ S)
    (hV : ∀ d, MapsTo (key a d) S V)
    (hy : ContinuousOn y V) (hT : ContinuousOn T V)
    (hpos : ∀ k ∈ V, 0 < T k)
    (hret : ∀ k ∈ V, flow β k.2 (y k) (T k) = y k)
    (hv : ∀ s d j, v s d j ^ 2 = 1)
    (hw : ∀ s, ContinuousOn (w s) S)
    (hr : ∀ s m, ∀ b : Values p, b ∈ box lo hi →
      let e := edgeData a f g b m
      HasTails a β y T e (w s e) (L s e) (R s e)) :
    Continuation (family a β y T v w L R) p a f g lo hi := by
  refine continuation w L R hbox hV hy hT hw ?_
  intro s m b hb
  exact regular_of_returns ha hβ s hv (fun d => hV d (hbox b hb m))
    (triple_endpoint ha f g b m) hpos hret (hr s m b hb)

end Kirchhoff.Cascade.MarkTemplates
