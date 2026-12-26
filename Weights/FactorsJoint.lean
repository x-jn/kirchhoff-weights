module

public import Weights.FactorsMoving
public import Weights.FactorsNative
public import Weights.FactorsRead

@[expose] public section

/-!
# Reading the two ends of a long stay in the actual active charts

At every physical parameter in the box, both incident ideal returns
agree with the moving reference for the old modes. The incoming
orbit is expressed in the clock of the preceding generation.
-/

noncomputable section
namespace Kirchhoff.Weights.Coupled

open Slow Slow.Chain Slow.Chain.Pattern Cascade Certificate.Symbolic
open Cascade.Factors Cascade.MarkTemplates Filter Topology Modal Modal.Mark
open Set Homogeneous
open CutReference (MovingMarks normalized nominalRates rates)

variable {w : AllRows} {ε : ℝ} {D : Paired w ε} {M : Marks w ε D.endpoints}
    {Q : Set Physical} {X : Set ℝ} {F : (M.B 0).Family}
    {m : MovingMarks (1/2000) (1001/2000) M.B M.V M.y M.T}
    {p : ℕ} [NeZero p] {z : Param p}

theorem normalized_zero {a : ℝ} (ha : 0 < a) (q : Physical) (z : Param p) (j : ℕ) :
    normalized a 0 (CutAssembly.pair 0) false
      (q,rates a 1 (18/5) 0 (Profile.factors (factors z) j)) =
        dilate (longData q (Real.exp (z none))) (χ z j) := by
  have hk := key_half a 1 (18/5) (factors z) (2*(4*j))
  rw [show side (2*(4*j)) = false by simp [side],
    show (2*(4*j))/2 = 4*j by omega,
    show halfMark (2*(4*j)) = 4*j by unfold halfMark; omega, longKey ha,
    edge_zero ha] at hk
  rw [normalized,CutReference.anchor_rates,hk]
  rfl

theorem normalized_three {a : ℝ} (ha : 0 < a) (q : Physical) (z : Param p) (j : ℕ) :
    normalized a 3 (CutAssembly.pair 3) true
      (q,rates a 1 (18/5) 3 (Profile.factors (factors z) j)) =
        dilate (longData q (Real.exp (z none))) (χ z (j+1)) := by
  have he := CutReference.normalized_join ha 1 (18/5) 3 (Profile.factors (factors z) j)
    (Profile.factors (factors z) (j+1)) (by simp) (fun _ => ⟨rfl,rfl⟩) q
  exact he.trans (normalized_zero ha q z (j+1))

theorem long_anchor {a : ℝ} (ha : 0 < a) (ε : ℝ) (r : Fin 4) (d : Bool)
    (he : phase d r = 0) :
    CutReference.anchor a r (CutAssembly.pair r) d (nominalRates a 1 (18/5) r) =
      (0,Pattern.freq ε 0) := by
  rw [CutReference.anchor_key ha,he,← first_rate ε]
  refine Prod.ext rfl ?_
  funext i
  fin_cases i <;> norm_num [longRate,key,MarkTemplates.offset,Profile.nominal,
    Profile.template,endpoint]

theorem Matches.at_period (h : Matches M F m Q X) (q : Q)
    (hv : Real.exp (z none) ∈ X) (j : ℕ) (hj : χ z j ∈ X) :
    markedPeriod m (0,Pattern.freq ε 0) (dilate (longData q.val (Real.exp (z none))) (χ z j)) =
      longPeriod F q.val z j := by
  obtain ⟨hs,ht⟩ := h q.val q.property _ hv _ hj
  rw [markedPeriod,hs,ht]
  rfl

variable (P : CutAssembly.System (dilation ε) 1 (18/5) (1/2000) (1001/2000) M.y M.T)

theorem Matches.native_out (h : Matches M F m Q X) (H : LongFamily M F Q X)
    (q : Q) (hv : Real.exp (z none) ∈ X) (j : ℕ) (hj : χ z j ∈ X) :
    let a := dilation ε
    let p := (q.val,rates a 1 (18/5) 0 (Profile.factors (factors z) j))
    nativePeriod m P 0 false p = (reference F Q a z).outOrbit j q := by
  have ha := zero_lt_one.trans D.choices.grows
  dsimp only
  rw [nativePeriod_read m P ha,long_anchor ha ε 0 false (by decide),normalized_zero ha,
    h.at_period q hv j hj, H.out_eq _ q hv j hj,show MarkTemplates.offset false 0 = 0 by decide,
    pow_zero,Old.Period.readAt,div_one]

theorem Matches.native_in (h : Matches M F m Q X) (H : LongFamily M F Q X)
    (q : Q) (hv : Real.exp (z none) ∈ X) (j : ℕ) (hj : χ z (j+1) ∈ X) :
    let a := dilation ε
    let p := (q.val,rates a 1 (18/5) 3 (Profile.factors (factors z) j))
    nativePeriod m P 3 true p = (reference F Q a z).inOrbit j q := by
  have ha := zero_lt_one.trans D.choices.grows
  dsimp only
  rw [nativePeriod_read m P ha,long_anchor ha ε 3 true (by decide),normalized_three ha,
    h.at_period q hv (j+1) hj,H.in_eq _ q hv j hj,show MarkTemplates.offset true 3 = 1 by decide,
    pow_one]

theorem Matches.both (h : Matches M F m Q X) (H : LongFamily M F Q X)
    (hv : Real.exp (z none) ∈ X) (hj : ∀ j, χ z j ∈ X) :
    let a := dilation ε
    let R := reference F Q a z
    ∀ q : Q, ∀ j, let t := Profile.factors (factors z) j
      nativePeriod m P 0 false (q.val,rates a 1 (18/5) 0 t) = R.outOrbit j q ∧
      nativePeriod m P 3 true (q.val,rates a 1 (18/5) 3 t) = R.inOrbit j q := by
  intro a R q j t
  exact ⟨h.native_out P H q hv j (hj j),h.native_in P H q hv j (hj (j+1))⟩

end Kirchhoff.Weights.Coupled
