module

public import Unified.InverseCoupled
public import Weights.InverseClosed
public import Weights.InverseSeed

@[expose] public section

/-!
# A simultaneous solution from estimates on single shots and passive sides

The trial set, the active solve and the recovery of the physical
coordinates use exactly the same labels and endpoints. All estimates
are imposed before solving the nonlinear equations. This argument
works with zero losses as well as with nonzero damping.
-/

noncomputable section

namespace Kirchhoff.Unified.Stage.SwitchBox

open Weights.Inverse
open Cascade.UniformInverse (Layout Operator)
open Cascade.Trial.Active (Periods)
open Cascade.MarkedFrames (Block)
open Cascade.Directions (Op)
open Kirchhoff.Unified.Stage.Passive (Slot)

variable {K : Type} {S : K → Type} [∀ k, Fintype (S k)] {M N : ℕ}
    {m : Layout K (Fin M)} {I : ∀ k, S k} {b : SwitchBox m I N}

omit [∀ k, Fintype (S k)] in
theorem Anchored.seed_eq (h : b.Anchored) (i : Slot m I) :
    b.active i b.seedY = b.active i b.Y₀ := by
  rw [h.1 i]
  exact b.seed_external i.edge i.time i.external

variable {a H B δ κ C : ℝ} {P Q : Periods S}
    {A : ∀ k, ℤ → Operator (S k)}

omit [∀ k, Fintype (S k)] in
theorem jump_increase {n r : ℝ}
    (h : JumpBound m b.w (modelJump m I b.Y₀) n) (hle : n ≤ r)
    (hw : ItineraryWeight m b.w (Real.exp b.α) (a * Real.exp b.α)) :
    JumpBound m b.w (modelJump m I b.Y₀) r := by
  intro e f hef
  exact (h e f hef).trans
    (mul_le_mul_of_nonneg_left hle (hw.pos e _ (Cascade.UniformInverse.last _ _).property).le)

variable (b)
    {T : b.box → Bands m S} {X G : b.box → m.States S}
    {F : b.box → Slot m I → ℕ → Op} {d : b.box → Slot m I → ℕ → ℝ}
    {Enew : b.box → Energy N} {loss : b.box → ℕ → ℝ}

/-- The data are the physical maps on the trial set. The assumptions
on the source consist of individual transfer and variation estimates.
No bound on the solution of a linear or nonlinear system is required. -/
theorem extension
    (hanchor : b.Anchored)
    (hs : BandEstimate m I A P Q a b.α κ C)
    (hl : ∀ k j, Block (P k j)) (hr : ∀ k j, Block (Q k j))
    (hw : ItineraryWeight m b.w (Real.exp b.α) (a * Real.exp b.α))
    (hα : 0 ≤ b.α) (hH : 1 ≤ H) (hB : 0 ≤ B) (hC : 0 < C)
    (hradius : b.radius = activeRadius C H B)
    (hδ : 0 ≤ δ) (hsmall : δ ≤ threshold H b.radius)
    (hjump : JumpBound m b.w (modelJump m I b.Y₀) B)
    (hz : ∀ i u, ‖b.Z₀ i u‖ ≤ b.rad i u)
    (hshift : ∀ i u, 0 ≤ b.step i u)
    (ha : ∀ i, ‖b.active i b.Y₀‖ ≤ b.rad i (b.bound i) ∧
      ‖b.active i b.Y₀ - b.Z₀ i (b.bound i)‖ ≤ b.step i (b.bound i))
    (hE : b.E₀ 0 = b.E) (henergy : ∀ n, 0 ≤ b.energyRad n)
    (ht : Continuous T) (hg : Continuous G) (hx : Continuous X)
    (hc : ∀ t, BandsClose m P Q (T t) κ) (hf : ∀ t, FixedEnds m I (T t))
    (hend : ∀ t, EndComparisons m I P Q b.α b.w (T t) b.Y₀ (X t) (budget H B))
    (hshot : ∀ t : b.box, Shots m I A b.α b.w b.Y₀ t.val.1 (G t) H B δ)
    (hF : ∀ i s, Continuous (fun t => F t i s))
    (hd : ∀ i s, Continuous (fun t => d t i s))
    (hdet : ∀ t i s, (F t i s).det = 1)
    (hp : b.Caps P Q T X F d)
    (he : Continuous Enew) (heb : ∀ t, b.EnergyBounds (Enew t))
    (hel : ∀ t (n : Fin N), Enew t n.succ = Enew t n.castSucc - loss t n.val) :
    ∃ t, b.Solves P Q G X T F d loss t := by
  have hD : 0 < b.radius := hradius.symm ▸ activeRadius_pos hC hH hB
  have h₁ : B ≤ b.radius := by
    rw [hradius,activeRadius]
    exact le_add_of_nonneg_left (mul_nonneg hC.le (budget_pos hH hB).le)
  have h₂ : C * budget H B ≤ b.radius := by
    rw [hradius,activeRadius]
    exact le_add_of_nonneg_right hB
  have hne := b.nonempty hw hD.le (jump_increase hjump h₁ hw) hz hshift
    (fun i => by rw [hanchor.seed_eq i]; exact ha i) hE henergy

  obtain ⟨Y,hy,hsol⟩ := hs.closed_update (Y := fun t : b.box => t.val.1)
    hl hr hw hα hH hB hD h₂ hδ hsmall ht continuous_subtypeVal.fst hg hx hc hf
    (fun t => t.property.1) (jump_increase hjump (budget_ge hH hB) hw) hend hshot
  refine b.fixed hanchor hne hl hr ht hc hy (A := A) ?_ hF hd hdet hp he heb hel
  intro t
  obtain ⟨hup,hj,hlines,hbound,_⟩ := hsol t
  exact ⟨hup,hj,hlines,hbound⟩

end Kirchhoff.Unified.Stage.SwitchBox
