module

public import Unified.ForecastClock
public import Unified.RestoreLabels
public import Unified.SelectPhysical
public import Weights.FactorsNative
public import Weights.FactorsCompatible

@[expose] public section

/-!
# Physical reading of the two frequencies at a moving mark

The rates of a mark are in that mark's own units. The power of a
used to read the resulting period from the source of the edge is
the same one that occurs in the four return charts.
-/

noncomputable section
namespace Kirchhoff.Unified.Forecast.Native

open Cascade Cascade.MarkTemplates Cascade.Factors
open Weights.CutReference (rates nominalRates normalized)
open Select (scaled actualQuad physicalRates)

def channels (n : ℕ) (i : Fin 2) : Label :=
  if i = 0 then Stage.Restore.low n else Stage.Restore.high n

def pairRates (w : Label → ℝ) (R a : ℝ) (n : ℕ) : Fin 2 → ℝ :=
  fun i => scaled w R a (n/4) (channels n i)

theorem label_eq (M : ℕ) (d : Bool) (i : Fin 2) :
    channels (M+d.toNat) i = EdgeTypes.endpointLabel M d i := rfl

theorem phase_eq (M : ℕ) (d : Bool) :
    phase d (Fin.ofNat 4 M) = Fin.ofNat 4 (M+d.toNat) := by
  apply Fin.ext
  simp only [phase, Fin.val_ofNat]
  omega

theorem generation (M : ℕ) (d : Bool) :
    (M+d.toNat)/4 = M/4 + offset d (Fin.ofNat 4 M) := by
  simp only [offset,Fin.val_ofNat]
  omega

theorem clock_eq (a : ℝ) (M : ℕ) (d : Bool) :
    speed a M (M+d.toNat) = a ^ offset d (Fin.ofNat 4 M) := by
  rw [speed,generation,Nat.add_sub_cancel_left]

theorem key_eq (w : Label → ℝ) (R a : ℝ) (M : ℕ) (d : Bool) :
    (key a d (Profile.data (scaled w R a) M)).2 = pairRates w R a (M+d.toNat) := by
  funext i
  have he : endpoint d (Profile.data (scaled w R a) M) i =
      scaled w R a (M/4) (channels (M+d.toNat) i) := by
    cases d <;> fin_cases i <;> rfl
  change (a ^ offset d (Fin.ofNat 4 M))⁻¹ * endpoint d (Profile.data (scaled w R a) M) i =
    scaled w R a ((M+d.toNat)/4) (channels (M+d.toNat) i)
  rw [he,generation,scaled,scaled,pow_add]
  simp only [div_eq_mul_inv,mul_inv]
  ring

variable {a f g R : ℝ}

theorem nominal_key (ha : 0 < a) (f g : ℝ) (M : ℕ) (d : Bool) :
    let j := Fin.ofNat 4 M
    Weights.CutReference.anchor a j (CutAssembly.pair j) d (nominalRates a f g j) =
      key a false (Profile.nominal a f g (Fin.ofNat 4 (M+d.toNat))) := by
  dsimp only
  rw [Weights.CutReference.anchor_key ha,phase_eq]

theorem actual_key (ha : 0 < a) (hf : 0 < f) (hfg : f < g) (hR : 0 < R)
    (w : Label → ℝ) (M : ℕ) (d : Bool) :
    let j := Fin.ofNat 4 M
    Weights.CutReference.anchor a j (CutAssembly.pair j) d (physicalRates w R a M) =
      key a d (Profile.data (scaled w R a) M) := by
  dsimp only
  rw [Select.rates_eq ha hf hfg hR,Weights.CutReference.anchor_rates,Select.actual_edge ha hf hfg hR]

theorem actual_normalized (ha : 0 < a) (hf : 0 < f) (hfg : f < g) (hR : 0 < R)
    (w : Label → ℝ) (M : ℕ) (d : Bool) (q : Parameter) :
    let j := Fin.ofNat 4 M
    normalized a j (CutAssembly.pair j) d (q,physicalRates w R a M) =
      (q,pairRates w R a (M+d.toNat)) := by
  dsimp only [normalized]
  rw [actual_key ha hf hfg hR,key_eq]

end Kirchhoff.Unified.Forecast.Native
