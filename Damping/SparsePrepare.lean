module

public import Damping.SparseTrace
public import Damping.SparseBox
public import Unified.StageBands

@[expose] public section

/-!
# Prepared trial from a physical clock

The physical trace determines both the products on the near bands and
the equations used in the remote estimates.  Its outgoing counts
agree with the excess parameterization of the phase algorithm.
-/

noncomputable section
namespace Damping.Sparse

open Kirchhoff.Cascade Kirchhoff.Cascade.Directions Kirchhoff.Cascade.PassiveRoute
open Kirchhoff.Weights.Phase
open Kirchhoff.Weights.Old (Reference)
open Kirchhoff.Unified.Stage Kirchhoff.Unified.Stage.Passive Kirchhoff.Unified.Stage.Restore
open Damping.Transfer.Modal (Trial Guide Long)

variable {σ : Type} {p M K W : ℕ} [NeZero p] {cl : Clock σ p M}
    {a R β A L : ℝ} {ω : Label → ℝ} {γ : ℝ → ℝ} {sign : ℕ → ℝ} {y : Run} {x : cl.Path}
    {Q : Set (ℝ × ℝ)} {X : Guide Label Q} {P : Reference Q} {U : ℕ → ℝ}
    {C T m J Z ε κ Y r θ μ α τ : ℝ} {q : Constants} {e : ℕ → ℕ} {route : HalfStay.Route}

def prepared_of_trace
    (h : cl.Launched a R β ω (fun i => Real.sqrt β * γ (ω i)) sign x y)
    (ht : cl.Stopped a R ω sign y)
    (htrial : Trial (runTrace cl β ω γ y) X a R A L C T m J Z ε κ U cl.short cl.long cl.out cl.N)
    (hf : FrequencyBox a R β A L C ω γ U cl.short cl.long)
    (u : Uniform q a R α μ U cl.short cl.long K W)
    (hc : Transfer.Constants C T m J Y Z)
    (he : outgoing cl.short cl.long e = cl.out) (hew : ∀ j, e j ≤ W)
    (hb : Transfer.Budget a R α (max A L) C T m J Y Z r κ U cl.short cl.long W)
    (hk : Transfer.Width a L⁻¹ (max A L) Z r θ α K)
    (hA : Transfer.pastConst (2*Z) a L⁻¹ ≤ q.A) (hd : T ≤ q.d)
    (hθ : θ < 1) (hS : ∀ j, cl.short (j+1) ≤ a^θ * cl.short j)
    (hr : 0 ≤ r) (hr' : r < 1)
    (hcov : Long (runTrace cl β ω γ y) X P cl.short cl.long cl.out Y r cl.N)
    (hreg : P.Regular Y)
    (hprep : Prepared route K) (hrate : PreparationRate route μ)
    (hbands : PreparedBands route cl.short cl.long e K M
      (cl.reduced a R β ω (fun i => Real.sqrt β * γ (ω i)) y) q.B q.c τ μ) :
    PreparedTrial q a R α μ U cl.short cl.long e K W M (runTrace cl β ω γ y)
      (cl.reduced a R β ω (fun i => Real.sqrt β * γ (ω i)) y) route where
  Q := Q
  X := X
  P := P
  b := A
  L := L
  C := C
  T := T
  m := m
  J := J
  M := Z
  ε := ε
  κ := κ
  B := max A L
  Y := Y
  r := r
  θ := θ
  c := L⁻¹
  t := τ
  uniform := u
  extra := hew
  trial := by rw [common_middle,he]; exact htrial
  constants := hc
  budget := hb
  width := hk
  bounds := fun i _ => hf.labels i
  reduced := by
    intro i _
    rw [common_middle,he,reduced_eq_trace h ht]
    rfl
  bands := hbands
  prepared := hprep
  rate := hrate
  decay := hθ
  growth := hS
  nonneg := hr
  ratio := hr'
  covers := by rw [common_middle,he]; exact hcov
  regular := hreg
  large := hA
  duration := hd

end Damping.Sparse
