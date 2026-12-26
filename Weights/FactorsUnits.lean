module

public import Weights.FactorsRead

@[expose] public section

/-!
# Passage through a long mark in both time units

At the change of generation the periods are divided by the dilation,
whereas the incoming passive frequency is multiplied by it. The
passive monodromies and the normalized generators agree exactly.
-/

noncomputable section
namespace Kirchhoff.Weights.Coupled

open Slow Slow.Chain Slow.Chain.Pattern Cascade Certificate.Symbolic
open Cascade.Factors Cascade.MarkTemplates Filter Topology
open Set

variable {p : ℕ} [NeZero p] {z : Param p}
  {a f g β E : ℝ} {y : Key → Pair} {T : Key → ℝ}

theorem period_units (ha : 0 < a) {s t : Old.Period} (he : t = s.readAt a) (ρ : ℝ) :
    t.duration = s.duration / a ∧ t.meanValue = s.meanValue ∧
    t.U (a * ρ) = s.U ρ ∧ t.B (a * ρ) = s.B ρ := by
  subst t
  refine ⟨rfl,rfl,?_,Old.Period.readAt_frame s ha ρ⟩
  unfold Old.Period.U Old.Period.speed
  dsimp only [Old.Period.readAt]
  rw [← mul_assoc, div_mul_cancel₀ _ ha.ne']

theorem path_units (P : CutAssembly.System a f g β E y T)
    (ha : 0 < a) (b : Values p) (j : ℕ) :
    let X := path P b (4*j+3)
    let Y := path P b (4*(j+1))
    X.T = Y.S / a ∧ X.Q = (fun t => Y.P (a*t)) ∧
    Old.Period.ofPhysical X.Q X.T = (Old.Period.ofPhysical Y.P Y.S).readAt a := by
  intro X Y
  let m := 4*j+3
  let n := 4*(j+1)
  have he : m+1 = n := by unfold m n; omega
  have hs := MarkTemplates.source (β := β) (b := b) (f := f) (g := g) (y := y) (T := T)
    (v := fun _ : Unit => fun _ _ => 1) (fun _ => CutAssembly.w P)
    (fun _ => CutAssembly.L P) (fun _ => CutAssembly.R P) (fun _ => ()) ha (by simp) n
  have ht := MarkTemplates.target (β := β) (b := b) (f := f) (g := g) (y := y) (T := T)
    (v := fun _ : Unit => fun _ _ => 1) (fun _ => CutAssembly.w P)
    (fun _ => CutAssembly.L P) (fun _ => CutAssembly.R P) (fun _ => ()) ha (by simp) m
  have hp : Y.P = fun t => coeffAt β a f g b y n (t / a^(n/4)) := hs.1
  have hq : X.Q = fun t => coeffAt β a f g b y (m+1) (t / a^(m/4)) := ht.1
  have hS : Y.S = a^(n/4) * physicalDuration a f g b T n := hs.2
  have hT : X.T = a^(m/4) * physicalDuration a f g b T (m+1) := ht.2
  have hj : m/4 = j := by unfold m; omega
  have hj' : n/4 = j+1 := by unfold n; omega
  have hd : X.T = Y.S / a := by
    rw [hT,hS,he,hj,hj',pow_succ]
    field_simp
  have hc : X.Q = fun t => Y.P (a*t) := by
    rw [hq,hp,he,hj,hj',pow_succ]
    funext t
    exact congrArg _ (show t / a^j = a*t / (a^j * a) by field_simp)
  exact ⟨hd,hc,by rw [hd,hc,Old.Period.readAt_physical _ _ ha]⟩

variable {w : AllRows} {ε : ℝ} {D : Paired w ε} {M : Marks w ε D.endpoints}
  {Q : Set Physical} {X : Set ℝ} {F : (M.B 0).Family}

theorem LongFamily.units (H : LongFamily M F Q X) (ha : 0 < a) (q : Q)
    (hv : Real.exp (z none) ∈ X) (j : ℕ) (hj : χ z (j+1) ∈ X) (ρ : ℝ) :
    let R := reference F Q a z
    let s := R.outOrbit (j+1) q
    let t := R.inOrbit j q
    t.duration = s.duration / a ∧ t.meanValue = s.meanValue ∧
    t.U (a * ρ) = s.U ρ ∧ t.B (a * ρ) = s.B ρ := by
  intro R s t
  exact period_units ha ((H.in_eq a q hv j hj).trans
    (congrArg (fun u : Old.Period => u.readAt a) (H.out_eq a q hv (j+1) hj).symm)) ρ

end Kirchhoff.Weights.Coupled
