module

public import Weights.FactorsCut
public import Weights.FactorsChain
public import Kirchhoff.Cascade.CutSampling

@[expose] public section

/-!
# Physical reading of the three one-step transfers

Source steps in the itinerary are stored in reverse order. Their
adjugates are the chronological matrices. The middle flight begins at
zero and the target uses the frame of its own distinguished coordinate.
-/

noncomputable section
namespace Kirchhoff.Weights.Coupled

open Cascade Modal Modal.Mark BoundedContinuousFunction PassiveTransfer

variable {ι : Type} [Fintype ι] [DecidableEq ι] {r k : ι} {b : Cut r k}
    {p : Cut.Base ι} {x : ℤ →ᵇ Coords r}

theorem cutTransfer_clock (h : b.Orbit p x) (ρ : ℝ) (n : ℤ) :
    cutTransfer b (Cut.tag n) ((p,x n),ρ) =
      euclidean (Factors.profile p.1.1 p.2 (start (p,x 0))) ρ
        (b.clock p x n) (b.clock p x (n+1)) := by
  rw [← ofPairOp_passiveTransfer]
  change _ = Directions.ofPairOp (passiveTransfer p.1.1 p.2 (b.sample p x n) ρ
    (b.clock p x (n+1) - b.clock p x n))
  rw [Cut.clock_succ, add_sub_cancel_left]
  rcases lt_trichotomy n 0 with hn | rfl | hn
  · rw [Cut.tag_left hn, h.sample_left hn.le]
    rfl
  · rw [h.sample_left le_rfl]
    rfl
  · rw [Cut.tag_right hn, h.sample_right hn]
    rfl

open Factors MarkTemplates

variable {a f g β E : ℝ} {y : Key → MarkTemplates.Pair} {T : Key → ℝ}
    (P : CutAssembly.System a f g β E y T) {e : EdgeData}

def nativeStep (e : EdgeData) (ρ : ℝ) (n : ℤ) : Directions.Op :=
  cutTransfer (P e.1).b (Cut.tag n) ((Cut.params β E (active e),(P e.1).x (active e) n),ρ)

theorem assembly_clock (he : e ∈ CutAssembly.U P) (ρ : ℝ) (n : ℤ) :
    let B := (P e.1).b
    let q := Cut.params β E (active e)
    let X := (P e.1).x (active e)
    nativeStep P e ρ n = euclidean (Factors.profile β (triple e) (CutAssembly.w P e)) ρ
      (B.clock q X n) (B.clock q X (n+1)) := by
  intro B q X
  have hc : Factors.profile β (triple e) (CutAssembly.w P e) =
      Factors.profile β (active e) (start (q,X 0)) :=
    ModalTail.lifted_profile (placement e.1) (fun i => congrFun (placement_active e) i) β _
  rw [hc]
  exact cutTransfer_clock ((P e.1).continued (active e) he.2).toOrbit ρ n

theorem native_steps (he : e ∈ CutAssembly.U P) (ρ : ℝ) :
    let c := Factors.profile β (triple e) (CutAssembly.w P e)
    let L := CutAssembly.L P e
    let R := CutAssembly.R P e
    (∀ n : ℕ, nativeStep P e ρ (-((n+1 : ℕ):ℤ)) =
      Directions.adjugate (euclideanSteps c ρ L n)) ∧
    nativeStep P e ρ 0 = euclidean c ρ (L 0) (R 0) ∧
    (∀ n : ℕ, nativeStep P e ρ ((n:ℤ)+1) = euclideanSteps c ρ R n) := by
  intro c L R
  have hc : Continuous c := Factors.profile_continuous _ _ _
  refine ⟨fun n => ?_,?_,fun n => ?_⟩
  · rw [assembly_clock P he, show -((n+1 : ℕ):ℤ)+1 = -(n:ℤ) by omega,
      Cut.clock_left, Cut.clock_left, euclideanSteps, euclidean_adjugate hc]
    rfl
  · rw [assembly_clock P he]
    rfl
  · rw [assembly_clock P he, show (n:ℤ)+1+1 = ((n+1 : ℕ):ℤ)+1 by omega,
      Cut.clock_right, Cut.clock_right]
    rfl

theorem itinerary_steps {d : ℕ} [NeZero d] {v : Values d} {m : ℕ}
    (he : edgeData a f g v m ∈ CutAssembly.U P) (i : Label) :
    let s := nativeStep P (edgeData a f g v m) (localFreq a f g v m i)
    let R := itinerary P v
    (∀ n : ℕ, s (-((n+1 : ℕ):ℤ)) = Directions.adjugate (R.A i (2*m) n)) ∧
      s 0 = R.flight i m ∧ (∀ n : ℕ, s ((n:ℤ)+1) = R.A i (2*m+1) n) := by
  intro s R
  simp only [R, itinerary, PassiveRoute.route, show (2*m+1)/2 = m by omega,
    show (2*m)/2 = m by omega, show (2*m+1)%2 = 1 by omega,
    show (2*m)%2 = 0 by omega, decide_true, show decide ((1:ℕ)=0) = false by decide]
  exact native_steps P he _

end Kirchhoff.Weights.Coupled
