module

public import Weights.InverseBox

@[expose] public section

/-!
# A seed path before solving the matching equations

Keep the incoming internal value at each join, then use the resulting
active pair itself for the anchor of each passive side. Every other
passive coordinate and the entire energy sequence keep their model
values. This also covers a single edge with no internal join.
-/

noncomputable section

namespace Kirchhoff.Weights.Inverse

open Cascade.UniformInverse
open scoped Classical

variable {K : Type} {S : K → Type} {M N : ℕ}
    {m : Layout K (Fin M)} {I : ∀ k, S k} {J : Type} {D : J → Type}

namespace TrialBox

variable (b : TrialBox m I D N)

def seedY : m.States S := fun e i j =>
  if i.val = -(m.left e:ℤ) ∧ linkL m I e j then
    b.Y₀ (prevEdge e) (last _ _) (I (m.kind (prevEdge e)))
  else b.Y₀ e i j

def seedZ : Passive D := fun i u =>
  if u = b.bound i then b.active i b.seedY else b.Z₀ i u

theorem seed_right (e : Fin M) (j : S (m.kind e)) :
    b.seedY e (last _ _) j = b.Y₀ e (last _ _) j := by
  have h : (last (m.left e) (m.right e)).val ≠ -(m.left e:ℤ) := by
    change (m.right e:ℤ)+1 ≠ -(m.left e:ℤ)
    omega
  exact ite_eq_right (fun a => h a.1)

theorem seed_external (e : Fin M) (i : Times m e) {j : S (m.kind e)}
    (hj : j ≠ I (m.kind e)) : b.seedY e i j = b.Y₀ e i j := by
  exact ite_eq_right (fun a => hj a.2.1)

theorem seed_joined : Joined m I b.seedY := by
  intro e f hf
  have h : (first (m.left f) (m.right f)).val = -(m.left f:ℤ) ∧
      linkL m I f (I (m.kind f)) := ⟨rfl,rfl,by omega⟩
  rw [b.seed_right,seedY,ite_eq_left h,(adjacent hf).2]

variable {L H : ℝ}

theorem seed_active (hw : ItineraryWeight m b.w L H) (hD : 0 ≤ b.radius)
    (hj : JumpBound m b.w (modelJump m I b.Y₀) b.radius) :
    NodeBound m I b.α b.w (b.seedY-b.Y₀) b.radius := by
  intro e i j
  by_cases h : i.val = -(m.left e:ℤ) ∧ linkL m I e j
  · obtain ⟨hi,rfl,he⟩ := h
    have hi' : i = first _ _ := Subtype.ext hi
    subst i
    have hp : e.val = (prevEdge e).val+1 := by simp only [prevEdge]; omega
    have hh := hj _ _ hp
    rw [modelJump_eq m I _ hp,hw.shared _ _ hp,norm_sub_rev] at hh
    rw [width_internal]
    simp only [Pi.sub_apply,b.seed_joined _ _ hp |>.symm,b.seed_right]
    exact hh
  · simp only [Pi.sub_apply,seedY,ite_eq_right h,sub_self,norm_zero]
    exact mul_nonneg (mul_nonneg (hw.pos e i.val i.property).le
      (Profile.weight_pos _ _ _ _).le) hD

/-- For unchanged anchors use equality with the model. At a changed
anchor it suffices to check its cap and its one displacement. -/
theorem nonempty (hw : ItineraryWeight m b.w L H) (hD : 0 ≤ b.radius)
    (hj : JumpBound m b.w (modelJump m I b.Y₀) b.radius)
    (hz : ∀ i u, ‖b.Z₀ i u‖ ≤ b.rad i u)
    (hs : ∀ i u, 0 ≤ b.step i u)
    (ha : ∀ i, ‖b.active i b.seedY‖ ≤ b.rad i (b.bound i) ∧
      ‖b.active i b.seedY - b.Z₀ i (b.bound i)‖ ≤ b.step i (b.bound i))
    (hE : b.E₀ 0 = b.E) (ht : ∀ n, 0 ≤ b.energyRad n) :
    b.box.Nonempty := by
  refine ⟨(b.seedY,b.seedZ,b.E₀),b.seed_active hw hD hj,b.seed_joined,
    ⟨?_,?_,?_⟩,?_,hE⟩
  · intro i u
    change ‖b.seedZ i u‖ ≤ _
    by_cases hu : u = b.bound i
    · subst u
      simpa only [seedZ,ite_true] using (ha i).1
    · simpa only [seedZ,ite_eq_right hu] using hz i u
  · intro i u
    change ‖b.seedZ i u - b.Z₀ i u‖ ≤ _
    by_cases hu : u = b.bound i
    · subst u
      simpa only [seedZ,ite_true] using (ha i).2
    · simpa only [seedZ,ite_eq_right hu,sub_self,norm_zero] using hs i u
  · intro i
    change b.active i b.seedY = b.seedZ i (b.bound i)
    simp [seedZ]
  · intro n
    change ‖b.E₀ n - b.E₀ n‖ ≤ _
    simpa only [sub_self,norm_zero] using ht n

end TrialBox
end Kirchhoff.Weights.Inverse
