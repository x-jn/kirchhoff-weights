module

public import Kirchhoff.Cascade.SignLifts

@[expose] public section

/-!
# Combining four active connection families

Each edge is continued in its own active space. Its trajectory is
embedded in three ordered pairs only when forming a common family of
scalar coefficients. On a two-mode edge the added pair is exactly zero.
The domain is allowed to enforce the identities among shared frequencies
of each edge. It is required to contain a neighborhood only after
pullback to the independent frequency factors.
-/

noncomputable section

namespace Kirchhoff.Cascade.MarkTemplates

open Set Function Filter Modal Factors ModalTail
open scoped Topology

/-- The connection certificates on the four portions of the frequency
domain. Only the initial state needs to be continuous. -/
def EdgeFamilies (a f g β : ℝ) (y : Key → Pair) (T : Key → ℝ) : Prop :=
  ∃ (U : Set EdgeData) (w : EdgeData → State (Fin 3)) (L R : EdgeData → ℕ → ℝ),
    (∀ r : Fin 4, Profile.template a f g r ⁻¹' U ∈ 𝓝 (fun _ => 1)) ∧
    ContinuousOn w U ∧ ∀ e ∈ U, HasTails a β y T e (w e) (L e) (R e) ∧
      SignLifts.Oriented β e (w e) (L e) (R e)

/-- One family in the common ambient coordinates. -/
def EdgeFamily (a f g β : ℝ) (y : Key → Pair) (T : Key → ℝ) (r : Fin 4) : Prop :=
  ∃ (U : Set EdgeData) (w : EdgeData → State (Fin 3)) (L R : EdgeData → ℕ → ℝ),
    Profile.template a f g r ⁻¹' U ∈ 𝓝 (fun _ => 1) ∧
    ContinuousOn w U ∧ ∀ e ∈ U, e.1 = r → HasTails a β y T e (w e) (L e) (R e) ∧
      SignLifts.Oriented β e (w e) (L e) (R e)

variable {a f g β : ℝ} {y : Key → Pair} {T : Key → ℝ} {r : Fin 4}

theorem EdgeFamilies.of_phases (h : ∀ r, EdgeFamily a f g β y T r) :
    EdgeFamilies a f g β y T := by
  unfold EdgeFamily at h
  choose U w L R hU hw hr using h
  let S := {e : EdgeData | e ∈ U e.1}
  refine ⟨S, fun e => w e.1 e, fun e => L e.1 e, fun e => R e.1 e,
    fun r => hU r, ?_, fun e he => hr e.1 e he rfl⟩
  intro e he
  have hphase : ∀ᶠ x : EdgeData in 𝓝[S] e, x.1 = e.1 :=
    mem_nhdsWithin_of_mem_nhds
      (((isOpen_discrete ({e.1} : Set (Fin 4))).preimage continuous_fst).mem_nhds
        (show e.1 ∈ ({e.1} : Set (Fin 4)) from rfl))
  have hu : U e.1 ∈ 𝓝[S] e := by
    filter_upwards [hphase, self_mem_nhdsWithin] with x hx h
    rw [← hx]
    exact h
  refine ((hw e.1 e he).mono_of_mem_nhdsWithin hu).congr_of_eventuallyEq ?_ rfl
  filter_upwards [hphase] with x hx
  exact congrArg (fun j => w j x) hx

variable {ι : Type*} [Fintype ι]

theorem continuous_embedding (j : ι ↪ Fin 3) : Continuous (liftState j) := by
  have hl : LipschitzWith 1 (liftState j) := by
    apply lipschitzWith_iff_norm_sub_le.mpr
    intro z w
    simpa only [NNReal.coe_one, one_mul] using lift_norm_sub_le j z w
  exact hl.continuous

/-- The embedding of a marked pair through the active subsystem agrees
with its direct embedding into the ordered triple. -/
theorem embed_twice (j : ι ↪ Fin 3) (k : Fin 2 ↪ ι) {l : Fin 2 ↪ Fin 3}
    (h : ∀ i, j (k i) = l i) (z : Pair) :
    liftState j (liftState k z) = liftState l z := by
  ext i
  · by_cases hi : i ∈ range l
    · obtain ⟨m, rfl⟩ := hi
      rw [liftState_fst, ← h m, liftState_fst, liftState_fst]
    · rw [liftState_fst_zero _ _ hi]
      by_cases hj : i ∈ range j
      · obtain ⟨u, rfl⟩ := hj
        rw [liftState_fst]
        apply liftState_fst_zero
        rintro ⟨m, rfl⟩
        exact hi ⟨m, (h m).symm⟩
      · exact liftState_fst_zero _ _ hj
  · by_cases hi : i ∈ range l
    · obtain ⟨m, rfl⟩ := hi
      rw [liftState_snd, ← h m, liftState_snd, liftState_snd]
    · rw [liftState_snd_zero _ _ hi]
      by_cases hj : i ∈ range j
      · obtain ⟨u, rfl⟩ := hj
        rw [liftState_snd]
        apply liftState_snd_zero
        rintro ⟨m, rfl⟩
        exact hi ⟨m, (h m).symm⟩
      · exact liftState_snd_zero _ _ hj

def activeFreq (j : ι ↪ Fin 3) (e : EdgeData) := triple e ∘ j

omit [Fintype ι] in
theorem continuous_activeFreq (j : ι ↪ Fin 3) : Continuous (activeFreq j) :=
  continuous_pi fun i => (continuous_apply (j i)).comp continuous_triple

/-- These hypotheses are read wholly in the edge's native active space.
In particular the target omits its own marked coordinate. -/
structure ActiveTails (a β : ℝ) (y : Key → Pair) (T : Key → ℝ)
    (pair : Bool → Fin 2 ↪ ι) (u : Bool → Fin 2 → ℝ)
    (e : EdgeData) (h : ι → ℝ) (z : State ι) (L R : ℕ → ℝ) : Prop where
  signs : ∀ d i, u d i ^ 2 = 1
  left : Returns β h z (liftState (pair false) (signedState a y (u false) false e))
    L (-duration a T false e)
  right : Returns β h z (liftState (pair true) (signedState a y (u true) true e))
    R (duration a T true e)
  source : ∀ n, 0 < (flow β h z (L n)).2 (pair false 0)
  target : ∀ n, 0 < (flow β h z (R n)).2 (pair true 0)

variable {pair : Bool → Fin 2 ↪ ι} {u : Bool → Fin 2 → ℝ}
    {e : EdgeData} {z : State ι} {L R : ℕ → ℝ}

theorem ActiveTails.embed (j : ι ↪ Fin 3)
    (hpair : ∀ d i, j (pair d i) = embedPair d e.1 i)
    (h : ActiveTails a β y T pair u e (activeFreq j e) z L R) :
    HasTails a β y T e (liftState j z) L R ∧
      SignLifts.Oriented β e (liftState j z) L R := by
  have he : ∀ i, triple e (j i) = activeFreq j e i := fun _ => rfl
  have hl := h.left.lift j he
  have hr := h.right.lift j he
  rw [embed_twice j _ (hpair false)] at hl
  rw [embed_twice j _ (hpair true)] at hr
  refine ⟨⟨u, h.signs, hl, hr⟩, Eventually.of_forall fun n => ?_, Eventually.of_forall fun n => ?_⟩
  · rw [flow_lift j he, ← hpair false, liftState_snd]
    exact (h.source n).le
  · rw [flow_lift j he, ← hpair true, liftState_snd]
    exact (h.target n).le

/-- It suffices to construct a family over an ordinary neighborhood of
the native frequency tuple. Intersecting with the template image keeps
all active frequency identities exact. -/
theorem EdgeFamily.of_active (j : ι ↪ Fin 3) (pair : Bool → Fin 2 ↪ ι)
    (hpair : ∀ d i, j (pair d i) = embedPair d r i)
    {V : Set (ι → ℝ)}
    (hV : V ∈ 𝓝 (activeFreq j (Profile.nominal a f g r)))
    (w : (ι → ℝ) → State ι) (L R : (ι → ℝ) → ℕ → ℝ) (hw : ContinuousOn w V)
    (h : ∀ e ∈ range (Profile.template a f g r), activeFreq j e ∈ V →
      ∃ u, ActiveTails a β y T pair u e (activeFreq j e) (w (activeFreq j e))
        (L (activeFreq j e)) (R (activeFreq j e))) :
    EdgeFamily a f g β y T r := by
  let U := (activeFreq j ⁻¹' V) ∩ range (Profile.template a f g r)
  refine ⟨U, liftState j ∘ w ∘ activeFreq j, L ∘ activeFreq j, R ∘ activeFreq j,
    ?_, ?_, fun e he hr => ?_⟩
  · have hc := (continuous_activeFreq j).comp (Profile.continuous_template a f g r)
    apply mem_of_superset (hc.continuousAt.preimage_mem_nhds hV)
    exact fun x hx => ⟨hx, ⟨x, rfl⟩⟩
  · exact (continuous_embedding j).comp_continuousOn
      (hw.comp (continuous_activeFreq j).continuousOn (fun e he => he.1))
  · obtain ⟨u, hu⟩ := h e he.2 he.1
    exact hu.embed j (hr.symm ▸ hpair)

theorem EdgeFamilies.of_four (h₀ : EdgeFamily a f g β y T 0)
    (h₁ : EdgeFamily a f g β y T 1) (h₂ : EdgeFamily a f g β y T 2)
    (h₃ : EdgeFamily a f g β y T 3) : EdgeFamilies a f g β y T := by
  apply EdgeFamilies.of_phases
  intro j
  fin_cases j
  · exact h₀
  · exact h₁
  · exact h₂
  · exact h₃

end Kirchhoff.Cascade.MarkTemplates
