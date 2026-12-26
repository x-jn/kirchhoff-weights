module

public import Kirchhoff.Gevrey.Statement
public import Kirchhoff.PDE.Consequences
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section

/-!
# Physical variables for the necessary growth estimate

This branch uses no finite cascade or choice of clock. The modal energy
uses the integer frequency, with a zero-based mode index.
-/

noncomputable section
namespace Kirchhoff.Necessary

open Real Set Filter
open scoped Topology

structure Flow where
  E : ℝ
  c : ℝ → ℝ
  z : ℝ → ℝ
  K : ℝ → ℝ
  V : ℝ → ℝ
  q : ℕ → ℝ → ℝ
  p : ℕ → ℝ → ℝ

namespace Flow

variable (X : Flow)

def physical (T : ℝ) (u : ℝ → ℝ → ℝ) : Flow where
  E := doubledEnergy u 0
  c := Comparison.stiffness T u
  z := Comparison.stiffness' T u
  K t := normSq (1/2) (velocity u t)
  V t := normSq 1 (u t)
  q n t := coeff (u t) n
  p n t := coeff (velocity u t) n

def e (n : ℕ) (t : ℝ) := X.p n t ^ 2 + freq n ^ 2 * X.q n t ^ 2
def C := √(1 + 2 * X.E)
def M2 (t : ℝ) := X.K t + X.V t
def M (t : ℝ) := √(X.M2 t)
def F (t : ℝ) := ∫ v in (0:ℝ)..t, X.M2 v
def b (t : ℝ) := X.z t / (2 * X.c t * √(X.c t))

structure Coefficient (T : ℝ) : Prop where
  lower : ∀ t ∈ Ico 0 T, 1 ≤ X.c t
  dc : ∀ t ∈ Ico 0 T, HasDerivWithinAt X.c (X.z t) (Ici 0) t
  dz : ∀ t ∈ Ico 0 T, HasDerivWithinAt X.z (2 * X.K t - 2 * X.c t * X.V t) (Ici 0) t
  grad : ∀ t ∈ Ico 0 T, X.z t ^ 2 ≤ 4 * (X.c t - 1) * X.K t
  kn : ∀ t ∈ Ico 0 T, 0 ≤ X.K t
  vn : ∀ t ∈ Ico 0 T, 0 ≤ X.V t
  cont : ContinuousOn X.M2 (Ico 0 T)

structure Spectrum (T : ℝ) : Prop where
  upper : ∀ t ∈ Ico 0 T, X.c t ≤ X.C
  dq : ∀ (n : ℕ) t, t ∈ Ico 0 T → HasDerivWithinAt (X.q n) (X.p n t) (Ici 0) t
  dp : ∀ (n : ℕ) t, t ∈ Ico 0 T →
    HasDerivWithinAt (X.p n) (-(X.c t * freq n ^ 2 * X.q n t)) (Ici 0) t
  energy : ∀ t ∈ Ico 0 T, HasSum (fun n => X.e n t) (X.E - (X.c t - 1)^2 / 2)
  mass : ∀ t ∈ Ico 0 T, HasSum (fun n => freq n ^ 2 * X.e n t) (X.M2 t)

structure Valid (T : ℝ) : Prop extends X.Coefficient T, X.Spectrum T where
  positive : 0 < T

def Weighted (s r : ℝ) : Prop :=
  Summable (fun n => Real.exp (2*r*freq n^(1/s : ℝ)) * X.e n 0)

def Unbounded (T : ℝ) : Prop := ∀ A : ℝ, ∃ t ∈ Ico 0 T, A < X.M t

structure ModeBound (T : ℝ) : Prop where
  sharp : ∀ (n : ℕ) t, t ∈ Ico 0 T →
    X.e n t ≤ X.C * X.e n 0 * exp ((|X.b 0| + |X.b t| + X.F t) / (2 * freq n))
  coarse : ∀ (n : ℕ) t, t ∈ Ico 0 T →
    X.e n t ≤ X.C * X.e n 0 * exp ((|X.b 0| + X.F t) / freq n)
  endpoint : ∀ t ∈ Ico 0 T, |X.b t| ≤ X.M t

theorem e_nonneg (n : ℕ) (t : ℝ) : 0 ≤ X.e n t := by unfold e; positivity

variable {X} {T t : ℝ}

theorem Valid.zero (h : X.Valid T) : (0:ℝ) ∈ Ico 0 T := ⟨le_rfl, h.positive⟩

theorem Valid.nonneg (h : X.Valid T) (ht : t ∈ Ico 0 T) : 0 ≤ X.M2 t :=
  add_nonneg (h.kn _ ht) (h.vn _ ht)

theorem Valid.sq (h : X.Valid T) (ht : t ∈ Ico 0 T) : X.M t ^ 2 = X.M2 t :=
  Real.sq_sqrt (h.nonneg ht)

theorem Valid.C_ge (h : X.Valid T) : 1 ≤ X.C :=
  (h.lower _ h.zero).trans (h.upper _ h.zero)

end Flow

def power (s : ℝ) := s / (s - 1)
section
attribute [local instance] Kirchhoff.numeralTwo

def exponent (s : ℝ) := 2 * power s - 1

end

def threshold (E s r : ℝ) :=
  (exponent s / E) ^ exponent s * (4*r) ^ (exponent s + 1)

end Kirchhoff.Necessary
