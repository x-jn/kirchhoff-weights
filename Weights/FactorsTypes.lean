module

public import Kirchhoff.Cascade.FactorBox

@[expose] public section

/-!
# The ideal types in a band

A type records the edge of the generation, its generation residue and
parity, the signed displacement of the spectator, and its letter. The
actual rounded frequencies are not part of the finite type reduction.
-/

noncomputable section
namespace Kirchhoff.Weights.Coupled

open Cascade Cascade.Factors Set

variable {K p m n : ℕ} [NeZero p] {i j : Label} {a : ℝ}

abbrev BandType (p : ℕ) := Fin 4 × Fin p × Fin 2 × ℤ × Letter

def bandType (p : ℕ) [NeZero p] (i : Label) (m : ℕ) : BandType p :=
  (Fin.ofNat 4 m, Fin.ofNat p (m/4), Fin.ofNat 2 (m/4),
    (i.1 : ℤ) - (↑(m/4 : ℕ) : ℤ), i.2)

theorem finite_bandType (p : ℕ) [NeZero p] (K : ℕ) :
    {t | ∃ i m, m ∈ bands K i ∧ bandType p i m = t}.Finite := by
  apply (finite_univ.prod (finite_univ.prod (finite_univ.prod
    ((finite_Icc (-(K:ℤ)) K).prod finite_univ)))).subset
  rintro _ ⟨i, m, hm, rfl⟩
  have hw := ((mem_bands_iff ..).mp hm).1
  rw [WithinBand] at hw
  exact ⟨mem_univ _, mem_univ _, mem_univ _, ⟨by dsimp [bandType]; omega,
    by dsimp [bandType]; omega⟩, mem_univ _⟩

theorem quad_eq_of_generation (b : Values p) (h : m ≡ n [MOD p]) :
    Profile.factors b m = Profile.factors b n := by
  have he : Fin.ofNat p m = Fin.ofNat p n := Fin.ext h
  have he' : Fin.ofNat p (m+1) = Fin.ofNat p (n+1) := Fin.ext (h.add_right 1)
  simp only [Profile.factors, slot, he, he']

theorem bandType_eq (ha : 0 < a) (f g : ℝ) (b : Values p)
    (ht : bandType p i m = bandType p j n) :
    edgeData a f g b m = edgeData a f g b n ∧
      localFreq a f g b m i = localFreq a f g b n j := by
  simp only [bandType, Prod.mk.injEq] at ht
  obtain ⟨hphase, hgen, -, hd, he⟩ := ht
  have h : m/4 ≡ n/4 [MOD p] := congrArg Fin.val hgen
  have hadd : i.1 + n/4 = j.1 + m/4 := by omega
  have hi : i.1 ≡ j.1 [MOD p] := h.symm.add_right_cancel (by rw [hadd])
  have hs : slot p i = slot p j := Prod.ext (Fin.ext hi) he
  constructor
  · rw [Profile.edge_eq ha, Profile.edge_eq ha, hphase, quad_eq_of_generation b h]
  · have hr : (a ^ (m/4))⁻¹ * a ^ i.1 = (a ^ (n/4))⁻¹ * a ^ j.1 := by
      rw [inv_mul_eq_div, inv_mul_eq_div, div_eq_div_iff (pow_pos ha _).ne' (pow_pos ha _).ne',
        ← pow_add, ← pow_add, hadd]
    simp only [localFreq, Ω, ← mul_assoc, hs, he, hr]

/-- Any additional finite branch tag can be adjoined, including a
chronological sign choice. -/
theorem finite_signed_types {σ X : Type*} [Finite σ] (ha : 0 < a) (f g : ℝ)
    (b : Values p) (K : ℕ) (F : σ → EdgeData → ℝ → X) :
    {t : BandType p × σ × X | ∃ s i m, m ∈ bands K i ∧
      (bandType p i m, s, F s (edgeData a f g b m) (localFreq a f g b m i)) = t}.Finite := by
  apply ((finite_bandType p K).prod (finite_univ.prod (finite_templates ha f g b K F))).subset
  rintro _ ⟨s, i, m, hm, rfl⟩
  exact ⟨⟨i, m, hm, rfl⟩, mem_univ _, s, i, m, hm, rfl⟩

end Kirchhoff.Weights.Coupled
