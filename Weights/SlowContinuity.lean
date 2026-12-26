module

public import Weights.SlowPassive

@[expose] public section

/-! Continuous dependence of the factored transfer at a varying endpoint. -/

noncomputable section

namespace Kirchhoff.Weights.WordTransfer

open Modal Hyperbolic

variable {ι X : Type*} [Fintype ι] [TopologicalSpace X]
  {z : X → State ι} {h : X → ι → ℝ} {δ T : X → ℝ} {p : X → Plane}

theorem continuous_density (β : ℝ) (i : ι) (hh : Continuous h)
    (hz : Continuous z) (hδ : Continuous δ) (hp : Continuous p) (ht : Continuous T) :
    Continuous (fun x => mixedDensity β (h x) (z x) i (δ x) (p x) (T x)) := by
  have hf : Continuous (fun x => flow β (h x) (z x) (T x)) :=
    (contDiff_flow_joint (ι := ι)).continuous.comp
      (((continuous_const.prodMk hh).prodMk hz).prodMk ht)
  have hi := continuous_apply i |>.comp hh
  have hc := (contDiff_coeff (ι := ι) β 1).continuous.comp hf
  have hw := continuous_passiveColumn_comp (continuous_const (y := β)) hh hz
    (((continuous_const (y := (1:ℝ))).add hδ).mul hi) hp ht
  exact hi.mul (((continuous_apply i |>.comp hf.snd).mul hw.snd).add
      ((hc.mul (continuous_apply i |>.comp hf.fst)).mul hw.fst))

theorem continuous_mixed (β : ℝ) (i : ι) (hh : Continuous h)
    (hz : Continuous z) (hδ : Continuous δ) (hp : Continuous p) (ht : Continuous T) :
    Continuous (fun x => mixedIntegral β (h x) (z x) i (δ x) (p x) (T x)) := by
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (f := fun x => mixedDensity β (h x) (z x) i (δ x) (p x))
    (continuous_density β i (hh.comp continuous_fst) (hz.comp continuous_fst)
      (hδ.comp continuous_fst) (hp.comp continuous_fst) continuous_snd) ht

variable {x : X}

theorem continuousAt_mixed (β : ℝ) (i : ι) (hh : ContinuousAt h x)
    (hz : ContinuousAt z x) (hδ : ContinuousAt δ x) (hp : ContinuousAt p x) (ht : ContinuousAt T x) :
    ContinuousAt (fun y => mixedIntegral β (h y) (z y) i (δ y) (p y) (T y)) x := by
  have hc : Continuous (fun y : (((ι → ℝ) × State ι) × (ℝ × Plane)) × ℝ =>
      mixedIntegral β y.1.1.1 y.1.1.2 i y.1.2.1 y.1.2.2 y.2) :=
    continuous_mixed β i continuous_fst.fst.fst continuous_fst.fst.snd
      continuous_fst.snd.fst continuous_fst.snd.snd continuous_snd
  exact hc.continuousAt.comp (((hh.prodMk hz).prodMk (hδ.prodMk hp)).prodMk ht)

theorem continuousAt_normal (hp : ContinuousAt p x) (hp' : p x ≠ 0) :
    ContinuousAt (fun y => normal (p y)) x := by
  have h : ContinuousAt (fun y => radius (p y)) x :=
    (hp.fst.pow 2).add (hp.snd.pow 2)
  exact (hp.snd.div h (radius_ne hp')).prodMk (hp.fst.neg.div h (radius_ne hp'))

omit [Fintype ι] in
theorem continuousAt_mode (i : ι) (hz : ContinuousAt z x) :
    ContinuousAt (fun y => mode i (z y)) x :=
  ((continuous_apply i).continuousAt.comp hz.fst).prodMk
    ((continuous_apply i).continuousAt.comp hz.snd)

theorem continuousAt_read {q : X → Plane} (hq : ContinuousAt q x)
    (hp : ContinuousAt p x) (hne : q x ≠ 0) :
    ContinuousAt (fun y => (read (q y) (p y)).1) x :=
  ((hq.fst.mul hp.fst).add (hq.snd.mul hp.snd)).div
    ((hq.fst.pow 2).add (hq.snd.pow 2)) (radius_ne hne)

theorem continuousAt_write (hp : ContinuousAt p x) (hne : p x ≠ 0) (u : Plane) :
    ContinuousAt (fun y => write (p y) u) x :=
  ((continuousAt_const (y := u.1)).smul hp).add
    ((continuousAt_const (y := u.2)).smul (continuousAt_normal hp hne))

theorem continuousAt_column (β : ℝ) (i : ι) (hh : ContinuousAt h x)
    (hz : ContinuousAt z x) (hδ : ContinuousAt δ x) (hp : ContinuousAt p x) (ht : ContinuousAt T x) :
    ContinuousAt (fun y => passiveTransfer β (h y) (z y) ((1 + δ y) * h y i) (T y) (p y)) x := by
  have hi := (continuous_apply i).continuousAt.comp hh
  have hρ : ContinuousAt (fun y => (1 + δ y) * h y i) x :=
    (continuousAt_const.add hδ).mul hi
  simp only [passiveTransfer_apply]
  have hc := (contDiff_passiveColumn_joint (ι := ι)).continuous.continuousAt.comp'
    (((((continuousAt_const (y := β)).prodMk hh).prodMk hz).prodMk (hρ.prodMk hp)).prodMk ht)
  exact hc

theorem continuousAt_asMatrix (β : ℝ) (i : ι) (hh : ContinuousAt h x)
    (hz : ContinuousAt z x) (hδ : ContinuousAt δ x) (ht : ContinuousAt T x)
    (hne : mode i (z x) ≠ 0) (u : Plane) :
    ContinuousAt (fun y => (asMatrix β (h y) (z y) i (δ y) (T y) u).1) x := by
  have hf : ContinuousAt (fun y => flow β (h y) (z y) (T y)) x :=
    (contDiff_flow_joint (ι := ι)).continuous.continuousAt.comp'
      ((((continuousAt_const (y := β)).prodMk hh).prodMk hz).prodMk ht)
  have hu := continuousAt_write (continuousAt_mode i hz) hne u
  have hv := continuousAt_column β i hh hz hδ hu ht
  exact continuousAt_read (continuousAt_mode i hf) hv (mode_ne hne β (h x) (T x))

theorem continuousAt_entry (β : ℝ) (i : ι) (hh : ContinuousAt h x)
    (hz : ContinuousAt z x) (hδ : ContinuousAt δ x) (ht : ContinuousAt T x)
    (hne : mode i (z x) ≠ 0) :
    ContinuousAt (fun y => arcEntries β (h y) (z y) i (δ y) (T y)) x := by
  have hq := continuousAt_mode i hz
  have hn := continuousAt_normal hq hne
  have hp := continuousAt_asMatrix β i hh hz hδ ht hne
  exact ((hp e₁).prodMk (hp e₂)).prodMk
    ((continuousAt_mixed β i hh hz hδ hq ht).prodMk (continuousAt_mixed β i hh hz hδ hn ht))

end Kirchhoff.Weights.WordTransfer
