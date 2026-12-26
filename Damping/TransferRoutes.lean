module

public import Damping.TransferVisit
public import Damping.TransferTrial
public import Weights.OldCutBox

@[expose] public section

/-!
# Physical readings on a chronological edge

The four factors may vary with the generation. The signed chart uses
the actual source reading at each step. In particular, no small bound
on the number of visits to a long mark is assumed.
-/

noncomputable section
namespace Damping.Transfer.Modal

open Damping.Waits
open Kirchhoff.Cascade Kirchhoff.Cascade.Factors Kirchhoff.Cascade.MarkTemplates
open Kirchhoff.Weights.CutReference Kirchhoff.Weights.Coupled
open Kirchhoff.Weights.Old (Period Reference EdgeBox inputs visitPeriod)
open Set Metric

variable {ι : Type*} [DecidableEq ι] {Q : Set (ℝ × ℝ)}
variable {a f g β E δ : ℝ} {V : Set Key} {B : Fin 4 → MarkTemplates.Return}
    {y : Key → MarkTemplates.Pair} {D : Key → ℝ} {m : MovingMarks β E B V y D}
    {P : CutAssembly.System a f g β E y D} {Z : Four m P}

def flight (S H : ℕ → ℝ) (p : ℕ → ℕ) (e : ℕ) := middle S H p e + p e

def stamp (S H : ℕ → ℝ) (p : ℕ → ℕ) (e u : ℕ) : ℤ := (u:ℤ) - flight S H p e

def markAt (m : MovingMarks β E B V y D) (P : CutAssembly.System a f g β E y D)
    (d : Fin 4) (z : Profile.Quad) (side : Bool) (q : Q) :=
  nativePeriod m P d side (q.val,rates a f g d z)

structure Native (F : Trace ι) (X : Guide ι Q) (Z : Four m P)
    (S H : ℕ → ℝ) (p : ℕ → ℕ) (z : ℕ → Profile.Quad) (δ : ℝ) (n : ℕ) : Prop where
  region : Q ⊆ closedBall (β,E) δ
  factors : ∀ j, z j ∈ closedBall 1 δ
  chart : ∀ (j : ℕ) (d : Fin 4) (u : ℕ), u < n →
    middle S H p (4*j+d.val) ≤ u → u < middle S H p (4*j+d.val+1) →
    let q := ((X.source u).val,rates a f g d (z j))
    let k := stamp S H p (4*j+d.val) u
    Signed F X u (P d).b (Cut.tag k) (q,(Z d).x q k)

namespace Native

variable {F : Trace ι} {X : Guide ι Q} {z : ℕ → Profile.Quad}
    {S H : ℕ → ℝ} {p : ℕ → ℕ} {n u j : ℕ} {Y M C R T J η : ℝ}
    {U : ℕ → ℝ} {d : Fin 4}

variable (h : Native F X Z S H p z δ n)
include h

omit [DecidableEq ι] in
theorem mem (d : Fin 4) (j : ℕ) (q : Q) :
    (q.val,rates a f g d (z j)) ∈ inputs a f g β E d δ :=
  ⟨(q.val,z j),⟨h.region q.property,h.factors j⟩,rfl⟩

omit [DecidableEq ι] in
theorem regular (hb : EdgeBox Z d δ Y) (hY : 1 ≤ Y) (hM : Y^2 ≤ M)
    (j : ℕ) (side : Bool) : Mark (markAt (Q := Q) m P d (z j) side) Y M := by
  have hy := le_self_pow₀ hY (by decide : (2:ℕ) ≠ 0)
  have hr := hb.regular side
  constructor
  · intro q
    exact (hr.valid _ (h.mem d j q)).enlarge (zero_lt_one.trans_le hY) (hy.trans hM)
  · intro q q'
    have he : dist (q.val,rates a f g d (z j)) (q'.val,rates a f g d (z j)) = dist q q' := by
      rw [Prod.dist_eq,dist_self,max_eq_left dist_nonneg]
      rfl
    have hq := hr.smooth _ (h.mem d j q) _ (h.mem d j q')
    rw [he] at hq
    exact hq.mono (mul_le_mul_of_nonneg_right hy dist_nonneg)

theorem visit (hs : X.AtStep F a R C J T η U S H p n u)
    (hn : u < n) (hl : middle S H p (4*j+d.val) ≤ u)
    (hu : u < middle S H p (4*j+d.val+1)) :
    Period.Close (X.period F u (X.source u))
      (visitPeriod Z d ((X.source u).val,rates a f g d (z j)) (stamp S H p (4*j+d.val) u)) 0 :=
  (h.chart j d u hn hl hu).period hs

theorem left (hb : EdgeBox Z d δ Y) (hs : X.AtStep F a R C J T η U S H p n u)
    (hn : u < n) (hl : middle S H p (4*j+d.val) ≤ u)
    (hu : u < flight S H p (4*j+d.val)) :
    Period.Close (X.period F u (X.source u)) (markAt m P d (z j) false (X.source u))
      (Y * Real.exp (-δ)^(flight S H p (4*j+d.val)-u)) := by
  have h' : u < middle S H p (4*j+d.val+1) := by
    rw [middle_succ,edgeSteps]
    unfold flight at hu
    omega
  have hv := h.visit hs hn hl h'
  rw [show stamp S H p (4*j+d.val) u = -((flight S H p (4*j+d.val)-u : ℕ):ℤ) by
    unfold stamp; omega] at hv
  simpa only [zero_add,markAt] using hv.trans
    (hb.left _ (h.mem d j _) _ (Nat.sub_pos_of_lt hu))


theorem right (hb : EdgeBox Z d δ Y) (hs : X.AtStep F a R C J T η U S H p n u)
    (hn : u < n) (hl : flight S H p (4*j+d.val) < u)
    (hu : u < middle S H p (4*j+d.val+1)) :
    Period.Close (X.period F u (X.source u)) (markAt m P d (z j) true (X.source u))
      (Y * Real.exp (-δ)^(u-1-flight S H p (4*j+d.val))) := by
  have h' : middle S H p (4*j+d.val) ≤ u := (Nat.le_add_right _ _).trans hl.le
  have hv := h.visit hs hn h' hu
  rw [show stamp S H p (4*j+d.val) u = ((u-1-flight S H p (4*j+d.val) : ℕ):ℤ)+1 by
    unfold stamp; omega] at hv
  simpa only [zero_add,markAt] using hv.trans
    (hb.right _ (h.mem d j _) (u-1-flight S H p (4*j+d.val)))

theorem long {P₀ : Kirchhoff.Weights.Old.Reference Q} (hb : ∀ d, EdgeBox Z d δ Y)
    (hs : ∀ u < n, X.AtStep F a R C J T η U S H p n u)
    (he : ∀ q : Q, ∀ j, markAt m P 0 (z j) false q = P₀.outOrbit j q ∧
      markAt m P 3 (z j) true q = P₀.inOrbit j q) :
    Long F X P₀ S H p Y (Real.exp (-δ)) n := by
  constructor
  · intro j u hn hl hu
    rw [← (he _ j).1]
    exact h.left (j := j) (hb 0) (hs u hn) hn hl hu
  · intro j u hn hl hu
    have hl' : flight S H p (4*j+3) < u := hl
    have hu' : u < middle S H p (4*j+3+1) := by
      rw [show 4*j+3+1 = 4*(j+1) by omega]
      exact hu
    rw [← (he _ j).2,show u-(layout S H p).after j = u-1-flight S H p (4*j+3)
      by unfold layout flight; dsimp; omega]
    exact h.right (j := j) (hb 3) (hs u hn) hn hl' hu'

end Native
end Damping.Transfer.Modal
