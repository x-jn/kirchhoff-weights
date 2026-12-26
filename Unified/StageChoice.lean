module

public import Unified.StageReturn
public import Unified.StageReturnBounds
public import Unified.StagePassiveArc
public import Unified.StagePassiveReady
public import Unified.StagePhysicalError

@[expose] public section

/-!
# Joint selection of the passive and energy constants

Only the primary choice enters the radius in the energy coordinate.
After the active inverse supplies its radius the second choice fixes
all transfer prices and both coefficients in the error envelope.
The scale is still free at this point.
-/

noncomputable section
namespace Kirchhoff.Unified.Stage.Loss

open Damping.Arcs Bootstrap Filter

structure Primary (κ : Compact) (a H T m ν D P η C : ℝ) : Prop where
  leading : Leading κ C P η
  gains : New.ReturnGains H T m ν 1 C
  growth : a ≤ 6*κ.U
  amplitude : D ≤ κ.U^2
  duration : D ≤ κ.T
  scaled : factor D D * H ≤ κ.U

theorem choose_primary (a H T m ν D P η : ℝ)
    (hP : 0 ≤ P) (hη : 0 < η) (hη' : η ≤ 1) :
    ∃ κ C, Primary κ a H T m ν D P η C := by
  let X := alignPrice H T m 1 1 1
  let A := activePair (ceiling H) T / ν * X
  let B := activePair (ceiling H) T * X
  let G := activeCoeff (ceiling H) T * X
  let C := max 1 (max A (max B G))
  have hC : 1 ≤ C := le_max_left _ _
  have hg : New.ReturnGains H T m ν 1 C :=
    ⟨(le_max_left A _).trans (le_max_right 1 _),
      (le_max_left B G).trans ((le_max_right A _).trans (le_max_right 1 _)),
      (le_max_right B G).trans ((le_max_right A _).trans (le_max_right 1 _))⟩
  let U := max (max 1 D) (max a (factor D D * H))
  have hU : 1 ≤ U := (le_max_left 1 D).trans (le_max_left _ _)
  have hn := zero_le_one.trans hU
  obtain ⟨κ,hu,ht,hl⟩ := leading_choice hn (le_max_left 0 D) hC hP hη hη'
  refine ⟨κ,C,hl,hg,?_,?_,?_,?_⟩
  · rw [hu]
    exact ((le_max_left a _).trans (le_max_right _ _)).trans
      (le_mul_of_one_le_left hn (by norm_num))
  · rw [hu,sq]
    exact ((le_max_right 1 D).trans (le_max_left _ _)).trans
      (le_mul_of_one_le_left hn hU)
  · rw [ht]
    exact le_max_right _ _
  · rw [hu]
    exact (le_max_right a _).trans (le_max_right _ _)

/-- B bounds the relative frequencies and Z allows an additional
lower bound for the amplitude test. G and c are respectively the
upper and lower constants of the phase matrices. -/
structure Secondary (κ : Compact) (l : Input) (q : Passive.Constants)
    (a H T m ν P C μ J L B G c A Z : ℝ) (K : ℕ) : Prop where
  active : q.J = J
  chart : l.J = q.J
  endpoint : L + 1 ≤ q.E
  upper : G ≤ q.B
  lower : q.c ≤ c
  past : A ≤ q.A
  duration : T ≤ q.d
  reference : 1 ≤ q.P
  scale : 1 ≤ l.L
  test : Z ≤ l.L
  freq : B ≤ l.L
  loss : |lossLip H T m ν| ≤ l.L
  length : |durationLip H T m ν| ≤ l.L
  transfer : |reducedLip H T m ν| ≤ l.L
  rate : C * (l.J + P + (κ.radius a μ + 1)) ≤ l.D
  constant : q.envelopeA = κ.A
  weight : q.envelopeB = l.D
  price : 2 * Passive.price κ.U κ.T * B ≤ q.L
  gains : Passive.Gains a l.L q.F q.C l.J (κ.radius a μ) K

variable {κ : Compact} {a H T m ν D P η C : ℝ}

theorem Primary.choose_secondary (h : Primary κ a H T m ν D P η C)
    (μ J L B G c A Z : ℝ) (K : ℕ)
    (ha : 0 < a) (hμ : 0 < μ) (hJ : 0 ≤ J) (hc : 0 < c) :
    ∃ l q, Secondary κ l q a H T m ν P C μ J L B G c A Z K := by
  let K₀ := max |lossLip H T m ν| (max |durationLip H T m ν| |reducedLip H T m ν|)
  let M := max (max 1 Z) (max B K₀)
  have hM : 1 ≤ M := (le_max_left _ _).trans (le_max_left _ _)
  have hK : K₀ ≤ M := (le_max_right _ _).trans (le_max_right _ _)
  have hB : B ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have hF := add_nonneg (add_nonneg hJ (κ.radius_pos ha hμ).le) zero_le_one
  have hn : 0 ≤ M := zero_le_one.trans hM
  let l : Input := ⟨J,M,C * (J + P + (κ.radius a μ + 1)), hJ, hn,
    mul_nonneg (zero_le_one.trans h.leading.gain)
      (add_nonneg (add_nonneg hJ h.leading.separation)
        (add_nonneg (κ.radius_pos ha hμ).le zero_le_one))⟩
  let q : Passive.Constants :=
    ⟨max 1 A, max 1 G, c, max M (2*M*M*a^(K+1)), max 0 T, max 0 (L+1),
      J, J+κ.radius a μ+1, 1, max 0 (2 * Passive.price κ.U κ.T * B),
      κ.A, l.D, 0, le_max_left _ _, zero_lt_one.trans_le (le_max_left _ _), hc,
      hn.trans (le_max_left _ _),le_max_left _ _,le_max_left _ _,hJ,hF,
      zero_le_one,le_max_left _ _,κ.hA,l.hD,le_rfl⟩
  refine ⟨l,q,rfl,rfl,le_max_right _ _,le_max_right _ _,le_rfl,le_max_right _ _,
    le_max_right _ _,le_rfl,hM,(le_max_right _ _).trans (le_max_left _ _),hB,
    (le_max_left _ _).trans hK,?_,?_,le_rfl,rfl,rfl,le_max_right _ _,
    le_rfl,le_max_left _ _,le_max_right _ _⟩
  · exact (le_max_left _ _).trans ((le_max_right _ _).trans hK)
  · exact (le_max_right _ _).trans ((le_max_right _ _).trans hK)

end Kirchhoff.Unified.Stage.Loss
