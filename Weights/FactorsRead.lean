module

public import Weights.FactorsReference

@[expose] public section

/-!
# The two readings of a long period

Both sides refer to the same ideal coefficient at the corresponding
generation. The last edge uses its target in the preceding time unit.
-/

noncomputable section
namespace Kirchhoff.Weights.Coupled

open Slow Slow.Chain Slow.Chain.Pattern Cascade Certificate.Symbolic
open Cascade.Factors Cascade.MarkTemplates Filter Topology Modal Modal.Mark
open Set Homogeneous

variable {w : AllRows} {ε : ℝ} {D : Paired w ε} {M : Marks w ε D.endpoints}
  {Q : Set Physical} {X : Set ℝ} {F : (M.B 0).Family}
  {p : ℕ} [NeZero p] {z : Param p}

private theorem period_eq {u v : Old.Period}
    (ht : u.duration = v.duration) (hc : u.curve = v.curve) : u = v := by
  cases u
  cases v
  exact congr (congrArg Old.Period.mk ht) hc

theorem LongFamily.out_eq (H : LongFamily M F Q X) (a : ℝ) (q : Q)
    (hv : Real.exp (z none) ∈ X) (j : ℕ) (hj : χ z j ∈ X) :
    (reference F Q a z).outOrbit j q = longPeriod F q.val z j := by
  obtain ⟨h,_,h',hw⟩ := H.scale _ q.property _ hv _ hj
  exact period_eq (retime F h (H.pos _ hj) h' hw).2.symm (H.curve q.property hv j hj).symm

theorem LongFamily.in_eq (H : LongFamily M F Q X) (a : ℝ) (q : Q)
    (hv : Real.exp (z none) ∈ X) (j : ℕ) (hj : χ z (j+1) ∈ X) :
    (reference F Q a z).inOrbit j q = (longPeriod F q.val z (j+1)).readAt a := by
  rw [← H.out_eq a q hv (j+1) hj]
  refine period_eq ?_ rfl
  let T := (common F q.val (Real.exp (z none))).duration
  change T / (a * χ z (j+1)) = T / χ z (j+1) / a
  simp only [div_eq_mul_inv, mul_inv]
  ring

theorem path_target_curve {a f g β E : ℝ} {y : Key → Pair} {T : Key → ℝ}
    (P : CutAssembly.System a f g β E y T) (ha : 0 < a) (b : Values p) (m : ℕ) :
    (Old.Period.ofPhysical (path P b m).Q (path P b m).T).curve =
      (Old.Period.ofPhysical (coeffAt β a f g b y (m+1))
        (physicalDuration a f g b T (m+1))).curve := by
  have hs := MarkTemplates.target (β := β) (b := b) (f := f) (g := g) (y := y) (T := T)
    (v := fun _ : Unit => fun _ _ => 1) (fun _ => CutAssembly.w P)
    (fun _ => CutAssembly.L P) (fun _ => CutAssembly.R P) (fun _ => ()) ha (by simp) m
  have hc : (path P b m).Q = fun t => coeffAt β a f g b y (m+1) (t / a^(m/4)) := hs.1
  have ht : (path P b m).T = a^(m/4) * physicalDuration a f g b T (m+1) := hs.2
  rw [hc, ht]
  funext u
  simp only [Old.Period.ofPhysical, mul_assoc, mul_div_cancel_left₀ _ (pow_pos ha _).ne']

theorem LongFamily.original_duration (H : LongFamily M F Q X)
    (hv : Real.exp (z none) ∈ X) (j : ℕ) (hj : χ z j ∈ X) :
    M.T (MarkTemplates.atMark (dilation ε) 1 (18/5) (Coupled.factors z) (4*j)) =
      (common F anchor (Real.exp (z none))).duration / χ z j := by
  rw [longKey (zero_lt_one.trans D.choices.grows) 1 (18/5) z j]
  obtain ⟨_,_,hT⟩ := H.original _ hv _ hj
  rw [← hT]
  obtain ⟨h,_,h',hw⟩ := H.scale anchor (mem_of_mem_nhds H.physical) _ hv _ hj
  exact (retime F h (H.pos _ hj) h' hw).2

variable (P : CutAssembly.System (dilation ε) 1 (18/5) (1/2000) (1001/2000) M.y M.T)

/-- At the original physical parameters the reference is the actual
initial mark of edge 4j, with its actual duration. -/
theorem LongFamily.out_piece (H : LongFamily M F Q X)
    (hv : Real.exp (z none) ∈ X) (j : ℕ) (hj : χ z j ∈ X) :
    let e := path P (Coupled.factors z) (4*j)
    (reference F Q (dilation ε) z).outOrbit j ⟨anchor,mem_of_mem_nhds H.physical⟩ =
      Old.Period.ofPhysical e.P e.S := by
  intro e
  refine period_eq ?_ (H.piece_curve P hv j hj).symm
  let a := dilation ε
  let b := Coupled.factors z
  have ha : 0 < a := zero_lt_one.trans D.choices.grows
  have hs := MarkTemplates.source (β := 1/2000) (b := b) (f := 1) (g := 18/5) (y := M.y)
    (T := M.T) (v := fun _ : Unit => fun _ _ => 1) (fun _ => CutAssembly.w P)
    (fun _ => CutAssembly.L P) (fun _ => CutAssembly.R P) (fun _ => ()) ha (by simp) (4*j)
  have ht : e.S = a^(4*j/4) * physicalDuration a 1 (18/5) b M.T (4*j) := hs.2
  change (common F anchor (Real.exp (z none))).duration / χ z j = e.S
  rw [ht, physicalDuration, mul_div_cancel₀ _ (pow_pos ha _).ne']
  exact (H.original_duration hv j hj).symm

/-- At the original physical parameters the incoming orbit for j
uses the actual terminal mark of edge 4j+3, in generation-j time. -/
theorem LongFamily.in_piece (H : LongFamily M F Q X)
    (hv : Real.exp (z none) ∈ X) (j : ℕ) (hj : χ z (j+1) ∈ X) :
    let e := path P (Coupled.factors z) (4*j+3)
    (reference F Q (dilation ε) z).inOrbit j ⟨anchor,mem_of_mem_nhds H.physical⟩ =
      Old.Period.ofPhysical e.Q e.T := by
  intro e
  let a := dilation ε
  let b := Coupled.factors z
  have ha : 0 < a := zero_lt_one.trans D.choices.grows
  have he : 4*j+3+1 = 4*(j+1) := by omega
  refine period_eq ?_ ?_
  · have hs := MarkTemplates.target (β := 1/2000) (b := b) (f := 1) (g := 18/5) (y := M.y)
      (T := M.T) (v := fun _ : Unit => fun _ _ => 1) (fun _ => CutAssembly.w P)
      (fun _ => CutAssembly.L P) (fun _ => CutAssembly.R P) (fun _ => ()) ha (by simp) (4*j+3)
    have ht : e.T = a^((4*j+3)/4) * physicalDuration a 1 (18/5) b M.T (4*j+3+1) := hs.2
    have hT : M.T (MarkTemplates.atMark a 1 (18/5) b (4*(j+1))) =
        (common F anchor (Real.exp (z none))).duration / χ z (j+1) := H.original_duration hv _ hj
    change (common F anchor (Real.exp (z none))).duration / (a * χ z (j+1)) = e.T
    rw [ht, he, physicalDuration, hT, show (4*j+3)/4=j by omega,
      show 4*(j+1)/4=j+1 by omega, pow_succ]
    have hχ := H.pos _ hj
    field_simp
  · have hc := path_target_curve P ha b (4*j+3)
    rw [he] at hc
    exact (hc.trans (H.physical_curve hv _ hj)).symm

end Kirchhoff.Weights.Coupled
