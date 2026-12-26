module

public import Damping.SparseTrace
public import Unified.RestoreRoles

@[expose] public section

/-!
# Fourth moments on the physical readings

For both ends of a return we use the passive set of its source edge.
The endpoint can simultaneously be the first node of the next edge.
The two readings there agree by the matching constraints. In particular
the fourth moment at a junction is estimated before changing roles.
-/

noncomputable section
namespace Damping.Sparse

open Kirchhoff.Cascade
open Kirchhoff.Unified.Stage Kirchhoff.Unified.Stage.Restore
open Damping.Waits Damping.Arcs Filter Set

variable {σ : Type} {p M : ℕ} [NeZero p] {cl : Clock σ p M}
    {a R β α ε B L C T : ℝ} {ω : Label → ℝ} {γ : ℝ → ℝ} {sign U : ℕ → ℝ}
    {y : Run} {x : cl.Path}

def FourthBound (a R α ε : ℝ) (S : ℕ → ℝ) : Prop :=
  ∀ (B : Finset Label) (f g : Label → ℝ → ℝ),
    Bootstrap.PassiveSmall B Prod.fst α S f g 0 →
    Bootstrap.PhaseMoment B Prod.fst a R 4 f g 0 ≤ ε

theorem eventually_fourth {𝒰 𝒮 ℋ : ℝ → ℕ → ℝ} (h : Family a 𝒰 𝒮 ℋ)
    (hα : 0 < α) (hε : 0 < ε) :
    ∀ᶠ R : ℝ in atTop, FourthBound a R α ε (𝒮 R) := by
  filter_upwards [Bootstrap.moments (ι := Label) h hα 4 hε] with R hR
  exact fun B f g => hR B Prod.fst f g 0

theorem passive_at_stamp {δ : Label → ℝ}
    (h : cl.Launched a R β ω δ sign x y) (hz : cl.Matches x) (hx : cl.Small α x)
    (e : Fin M) (i : cl.Time e) {s : ℕ} (he : cl.stamp e i = s) (hs : s < cl.N) :
    Bootstrap.PassiveSmall (passive M e.val) Prod.fst α cl.short (y.x s) (y.v s) 0 := by
  subst s
  refine ⟨passive_card _,?_⟩
  intro l hl
  rw [amp,(h _ hs).2 l (Finset.mem_sdiff.mp hl).1]
  exact (cl.passive_small β sign hz hx e i).2 l hl

theorem runTrace_moments
    (h : cl.Launched a R β ω (fun i => Real.sqrt β * γ (ω i)) sign x y)
    (hz : cl.Matches x) (hx : cl.Small α x) (he : FourthBound a R α ε cl.short)
    (j : ℕ) (hj : j < cl.N) :
    (runTrace cl β ω γ y).N4 a R j j ≤ ε ∧
      (j + 1 < cl.N → (runTrace cl β ω γ y).N4 a R j (j+1) ≤ ε) := by
  obtain ⟨e,i,k,hij,hik⟩ := cl.locate hj
  have howner : cl.owner j = e.val := by
    rw [← hij]
    exact cl.owner_eq (cl.stamp_mem e i).1 (cl.stamp_lt hik)
  change Bootstrap.PhaseMoment (passive M (cl.owner j)) Prod.fst a R 4 (y.x j) (y.v j) 0 ≤ ε ∧
    (j+1 < cl.N → Bootstrap.PhaseMoment (passive M (cl.owner j)) Prod.fst a R 4
      (y.x (j+1)) (y.v (j+1)) 0 ≤ ε)
  rw [howner]
  refine ⟨he _ _ _ (passive_at_stamp h hz hx e i hij hj),fun hj' => he _ _ _ ?_⟩
  exact passive_at_stamp h hz hx e k (by rw [cl.stamp_succ e hik,hij]) hj'

/-- Common validity for the measured return path. The time T here is
the comparison window on which each separate IVP has been solved. -/
theorem runTrace_valid_of_times
    (h : cl.Launched a R β ω (fun i => Real.sqrt β * γ (ω i)) sign x y)
    (ht : ∀ j < cl.N, y.D j ∈ Icc 0 T) (hz : cl.Matches x) (hx : cl.Small α x)
    (he : FourthBound a R α ε cl.short)
    (hbox : ∀ j < cl.N, Transfer.Modal.Box a R β B L C U cl.short cl.long Prod.fst ω γ
      (support M) (activeAt (cl.owner j)) (nodeGen cl.short cl.long cl.out j))
    (hT : ∀ j < cl.N, y.T j = T)
    (hsign : ∀ j < cl.N, |sign j| = 1)
    (hm : ∀ j < cl.N, 0 ≤ cl.margin β x j)
    (hE : ∀ j < cl.N, cl.energyAt x j ≤ C)
    (hε : ε ∈ Icc 0 1) (hsmall : C*ε ≤ 1)
    (hmargin : Damping.Arcs.boost C T * (Damping.Arcs.ceiling C * ε) ≤ 1) :
    (runTrace cl β ω γ y).Valid a R B L C T ε U cl.short cl.long cl.out cl.N := by
  refine ⟨hbox,fun _ hj => runTrace_active hj,?_,?_,?_,?_,
    fun j hj => (runTrace_moments h hz hx he j hj).1,
    fun j hj => (runTrace_moments h hz hx he j (Nat.lt_of_succ_lt hj)).2 hj,
    hε.2,hsmall,hmargin,hε.1⟩
  · intro j _
    change (activeAt (cl.owner j)).card ≤ 3
    rw [Kirchhoff.Cascade.active_card]
    split <;> decide
  · exact ht
  · intro j hj
    rw [← hT j hj]
    exact (h j hj).1
  exact fun j hj => (h.initial_energy hj (hsign j hj) (hm j hj)).trans_le (hE j hj)

theorem runTrace_valid
    (h : cl.Launched a R β ω (fun i => Real.sqrt β * γ (ω i)) sign x y)
    (ht : cl.Stopped a R ω sign y) (hz : cl.Matches x) (hx : cl.Small α x)
    (he : FourthBound a R α ε cl.short)
    (hbox : ∀ j < cl.N, Transfer.Modal.Box a R β B L C U cl.short cl.long Prod.fst ω γ
      (support M) (activeAt (cl.owner j)) (nodeGen cl.short cl.long cl.out j))
    (hT : ∀ j < cl.N, y.T j = T)
    (hsign : ∀ j < cl.N, |sign j| = 1)
    (hm : ∀ j < cl.N, 0 ≤ cl.margin β x j)
    (hE : ∀ j < cl.N, cl.energyAt x j ≤ C)
    (hε : ε ∈ Icc 0 1) (hsmall : C*ε ≤ 1)
    (hmargin : Damping.Arcs.boost C T * (Damping.Arcs.ceiling C * ε) ≤ 1) :
    (runTrace cl β ω γ y).Valid a R B L C T ε U cl.short cl.long cl.out cl.N := by
  refine runTrace_valid_of_times h ?_ hz hx he hbox hT hsign hm hE hε hsmall hmargin
  intro j hj
  exact ⟨(ht.duration hj).1.le,(ht.duration hj).2.le.trans_eq (hT j hj)⟩

end Damping.Sparse
