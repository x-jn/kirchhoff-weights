module

public import Unified.ForecastPair
public import Unified.ForecastKeys
public import Unified.StagePadding
public import Damping.ArcsFinite

@[expose] public section

/-!
# Lifting the two oscillators into the active set

The velocities are those in the energy variables. The derivative of
each coordinate uses the source clock even on a return at the next
generation. Only the unused coordinates are extended by zero.
-/

noncomputable section
namespace Kirchhoff.Unified.Forecast.Native

open Cascade Damping.Arcs Damping.Waits Stage.Restore
open Damping.Transfer.Modal (relative)
open Stage.Loss (pad pad_arc pad_energy pad_stiffness)

variable {a R T χ H D : ℝ} {M n : ℕ} {ω : Label → ℝ} {i : Label}
    {p : Data} {z : Pair} {ρ : Label → ℝ}

theorem channel_index (hi : i ∈ supportAt n) : channels n (index i) = i := by
  simp only [supportAt,Finset.mem_insert,Finset.mem_singleton] at hi
  rcases hi with rfl|rfl <;> simp [channels,index,low,high]

theorem read_relative (ha : 0 < a) (hm : M ≤ n) (hi : i ∈ supportAt n) :
    pairRates ω R a n (index i) * speed a M n = relative a R (M/4) ω i := by
  rw [pairRates,channel_index hi,Select.scaled,speed,relative,Damping.Waits.freq]
  have he : a^(n/4) = a^(M/4) * a^(n/4-M/4) := by rw [← pow_add,Nat.add_sub_of_le (by omega)]
  rw [he,← mul_assoc,div_mul_eq_mul_div,mul_div_mul_right _ _ (pow_ne_zero _ ha.ne')]

def readX (p : Data) (z : Pair) (χ : ℝ) (i : Label) (t : ℝ) := x p z i (χ*t)

theorem read_coeff (n : ℕ) (p : Data) (z : Pair) (T χ : ℝ) :
    stiffness (supportAt n) p.1.1 (readX p z χ) = ((orbit n p z T).readAt χ).coeff := by
  funext t
  exact congrFun (stiffness_eq n p z) (χ*t)

theorem read_energy (n : ℕ) (p : Data) (z : Pair) (T χ : ℝ) :
    energy (supportAt n) p.1.1 (readX p z χ) ((orbit n p z T).readAt χ).v 0 =
      Modal.energy p.1.1 z := by
  simp only [energy,mass,readX,Orbit.readAt,mul_zero]
  exact energy_eq n p z T

theorem read_solves (h : ∀ i ∈ supportAt n, p.2 (index i)*χ = ρ i) (T D : ℝ) :
    IsArc (supportAt n) p.1.1 ρ 0 (readX p z χ) ((orbit n p z T).readAt χ).v
      (Set.Icc 0 D) := by
  intro t _ i hi
  have hd := Modal.hasDerivAt_field_iff.mp (Modal.hasDerivAt_flow p.1.1 p.2 z (χ*t))
  have hz := (hasDerivAt_id' t).const_mul χ
  rw [read_coeff n p z T,← h i hi]
  constructor
  · convert ((hd.1 (index i)).comp t hz).hasDerivWithinAt using 1 <;> try rfl
    change p.2 (index i) * χ * (Modal.flow p.1.1 p.2 z (χ*t)).2 (index i) =
      p.2 (index i) * (Modal.flow p.1.1 p.2 z (χ*t)).2 (index i) * (χ*1)
    ring
  · convert ((hd.2 (index i)).comp t hz).hasDerivWithinAt using 1 <;> try rfl
    change -(p.2 (index i) * χ) * Hill.profile p.1.1 p.2 z (χ*t) *
      (Modal.flow p.1.1 p.2 z (χ*t)).1 (index i) -
      2 * (0:ℝ) * (Modal.flow p.1.1 p.2 z (χ*t)).2 (index i) =
        (-p.2 (index i) * Hill.profile p.1.1 p.2 z (χ*t) *
          (Modal.flow p.1.1 p.2 z (χ*t)).1 (index i)) * (χ*1)
    ring

theorem read_bounded (ha : 0 < a) (hn : n = M ∨ n = M+1)
    (hr : p.2 = pairRates ω R a n)
    (hH : 1 ≤ H) (hT : 0 ≤ T) (hβ : 0 < p.1.1)
    (hb : p.1.1 ≤ H) (hk : 1 ≤ H * p.1.1)
    (hf : ∀ i ∈ activeAt M, |relative a R (M/4) ω i| ≤ H)
    (hs : ∀ i ∈ activeAt M, relative a R (M/4) ω i ^ 2 ≤ H)
    (he : Modal.energy p.1.1 z ≤ H) :
    Bounded (activeAt M) p.1.1 H T 0 0 (relative a R (M/4) ω) 0
      (pad (supportAt n) (readX p z (speed a M n)))
      (pad (supportAt n) ((orbit n p z D).readAt (speed a M n)).v) := by
  have hu : supportAt n ⊆ activeAt M := fun _ => Forecast.support_mem hn
  refine ideal_bounded hH hT hβ hb hk hf hs (pad_arc hu (read_solves ?_ D T)) ?_
  · intro i hi
    rw [hr]
    exact read_relative ha (by omega) hi
  · rw [pad_energy hu,read_energy]
    exact he

end Kirchhoff.Unified.Forecast.Native
