module

public import Weights.InverseActive
public import Weights.InverseOnLines

@[expose] public section

/-!
# Solving the active part of the extension map

There is one linear system per input path. The physical model, the
actual stopped map, the changing endpoint references and the reduced
passive products determine its right side and rows. In particular the
model is allowed to have a jump at the junction with a new edge.
-/

noncomputable section

namespace Kirchhoff.Weights.Inverse

open Cascade.UniformInverse
open Cascade.Trial.Active (Periods)
open Cascade.MarkedFrames (Block)
open scoped Classical

variable {K : Type*} {S : K → Type*} [∀ k, Fintype (S k)] {M : ℕ}
    {m : Layout K (Fin M)} {I : ∀ k, S k} {A : ∀ k, ℤ → Operator (S k)}
    {P Q : Periods S} {w : Fin M → ℤ → ℝ} {a α κ C N D : ℝ}

omit [∀ k, Fintype (S k)] in
theorem NodeBound.mono {u : m.States S} {L H : ℝ} (h : NodeBound m I α w u N)
    (hw : ItineraryWeight m w L H) (hND : N ≤ D) :
    NodeBound m I α w u D := by
  intro e i j
  exact (h e i j).trans (mul_le_mul_of_nonneg_left hND
    (mul_nonneg (hw.pos e i.val i.property).le (Profile.weight_pos _ _ _ _).le))

variable {W : Type} [TopologicalSpace W]
    {T : W → Bands m S} {Y G B : W → m.States S} {Y₀ : m.States S}

/-- A continuous solution of the active update, with its unique
physical output in the required box and on all endpoint lines. -/
theorem BandEstimate.update (hs : BandEstimate m I A P Q a α κ C)
    (hl : ∀ k j, Block (P k j)) (hr : ∀ k j, Block (Q k j))
    (hw : ItineraryWeight m w (Real.exp α) (a * Real.exp α))
    (ht : Continuous T) (hy : Continuous Y) (hg : Continuous G) (hb : Continuous B)
    (hc : ∀ t, BandsClose m P Q (T t) κ) (hf : ∀ t, FixedEnds m I (T t))
    (hN : 0 ≤ N) (hD : C * N ≤ D)
    (hj : JumpBound m w (modelJump m I Y₀) N)
    (hd : ∀ t, EndBound m I α w
      (lineData m I (endForms m P Q (T t)) Y₀ (center m I (B t))) N)
    (hsr : ∀ t, StepBound m I α w (source m A Y₀ (Y t) (G t)) N) :
    ∃ Z : W → m.States S, Continuous Z ∧ ∀ t,
      Update m A (Y t) (G t) (Z t) ∧ Joined m I (Z t) ∧
      OnLines m I P Q (T t) (B t) (Z t) ∧ NodeBound m I α w (Z t - Y₀) D ∧
      ∀ U, Update m A (Y t) (G t) U → Joined m I U →
        OnLines m I P Q (T t) (B t) U → U = Z t := by

  let p := fun t => endForms m P Q (T t)
  let b := fun t => center m I (B t)
  let d := fun t => lineData m I (p t) Y₀ (b t)
  let r := fun t => source m A Y₀ (Y t) (G t)
  have hp : Continuous p := endForms_continuous ht hc hl hr
  have hb' : Continuous b := (center_continuous m I).comp hb
  obtain ⟨u,hu,hsol⟩ := hs w hw W T (fun _ => modelJump m I Y₀) d r (fun _ => N)
    ht continuous_const (lineData_continuous I Y₀ hp hb') (source_continuous A Y₀ hy hg)
    hc (fun _ => hN) (fun _ => hj) hd hsr
  refine ⟨fun t => u t + Y₀,hu.add continuous_const,?_⟩
  intro t
  obtain ⟨heq,hub,huniq⟩ := hsol t
  have sol := equations_update m I A (p t) Y₀ (Y t) (G t) (b t)
  have h := sol (u t + Y₀)
  rw [add_sub_cancel_right] at h
  obtain ⟨h₁,h₂,h₃⟩ := h.mp heq
  refine ⟨h₁,h₂,h₃.lines (hc t) (hf t) hl hr,?_,?_⟩
  · rw [add_sub_cancel_right]
    exact hub.mono hw hD
  · intro U hu' hj' hB'
    exact sub_eq_iff_eq_add.mp (huniq (U-Y₀)
      ((sol U).mpr ⟨hu',hj',hB'.boundary (hc t) (hf t) hl hr⟩))

/-- Apply the same solve to an orbit already known to satisfy the
matching conditions. Uniqueness yields its a priori estimate. -/
theorem BandEstimate.apriori (hs : BandEstimate m I A P Q a α κ C)
    (hl : ∀ k j, Block (P k j)) (hr : ∀ k j, Block (Q k j))
    (hw : ItineraryWeight m w (Real.exp α) (a * Real.exp α))
    {T : Bands m S} {Y G B : m.States S}
    (hc : BandsClose m P Q T κ) (hf : FixedEnds m I T)
    (ho : Orbit m G Y) (hy : Joined m I Y) (hb : OnLines m I P Q T B Y)
    (hN : 0 ≤ N) (hj : JumpBound m w (modelJump m I Y₀) N)
    (hd : EndBound m I α w (lineData m I (endForms m P Q T) Y₀ (center m I B)) N)
    (hsr : StepBound m I α w (source m A Y₀ Y G) N) :
    NodeBound m I α w (Y - Y₀) (C*N) := by
  obtain ⟨Z,_,hs'⟩ := hs.update (W := Unit) (T := fun _ => T) (Y := fun _ => Y)
    (G := fun _ => G) (B := fun _ => B) hl hr hw continuous_const continuous_const
    continuous_const continuous_const (fun _ => hc) (fun _ => hf) hN le_rfl hj
    (fun _ => hd) (fun _ => hsr)
  obtain ⟨_,_,_,hz,huniq⟩ := hs' ()
  rwa [huniq Y ((update_fixed m A Y G).mpr ho) hy hb]

end Kirchhoff.Weights.Inverse
