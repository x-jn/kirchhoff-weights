module

public import Kirchhoff.Gevrey.AlignedPhysical
public import Kirchhoff.Gevrey.CausalTrial

@[expose] public section

/-!
# Accumulated angles of the two actual clipped solutions

The nominal-tail cost is exponential in the shorter count at the tested
mark. All earlier marks have equal lengths, even if their generations
are much smaller. We control matched transfers in the original phase-pair
norm and use one-cell closeness for the inserted returns.
-/

noncomputable section

namespace Kirchhoff.Gevrey.Aligned

open Cascade Cascade.Trial Cascade.BandLimit
open Cascade.HalfStay (Route)
open MovingProduct MovingSpectrum Finset

variable {m B K L N N' j k r : ℕ} {a b w base : ℕ → ℕ} {p : Route} {i : Label}
  {T : ℕ → Mode N → Transfer} {S : ℕ → Mode N' → Transfer}
  {P : Plan m B L N w a} {Q : Plan m B L N' w b}
  {γ Δ : ℝ}

/-- Uniform constants for the finite list of nominal passive half-stays. -/
structure Spectrum (p : Route) (K : ℕ) where
  δ : ℝ
  C : ℝ
  ν : ℝ
  D : ℝ
  radius : 0 < δ
  one : 1 ≤ C
  positive : 0 < ν
  bound : 1 ≤ D
  samples : ∀ d ∈ p.recorded K, Samples d δ C
  tails : ∀ d ∈ p.recorded K, Tails d ν D

theorem spectrum (h : p.Returns K) (hf : (p.recorded K).Finite) : Nonempty (Spectrum p K) := by
  obtain ⟨δ,C,hδ,hC,hs⟩ := samples_uniform h hf
  obtain ⟨ν,D,hν,hD,ht⟩ := tails_uniform h hf
  exact ⟨δ,C,ν,D,hδ,hC,hν,hD,hs,ht⟩

theorem common_left {H : Label → ℕ → Prop} {t : TestId} {x y : Causal.Run}
    (hp : Causal.Pair K H base m t x y) (hj : j ≤ m) :
    x.count j = common base m x.count y.count j := by
  have hh : x.count j ≤ y.count j := by
    rcases hj.eq_or_lt with rfl | h
    · exact hp.step.le
    · exact (hp.past _ h).le
  rw [common,ite_eq_right (hj.trans_lt (test_lt m)).ne,min_eq_left hh]

theorem Plan.scatter_prefix (Q : Plan m B L N' w b) (hk : k ≤ m) (j : ℕ) :
    scatter (w k) (Q.extra k) j = j ∨
      w m ≤ 3 * scatter (w k) (Q.extra k) j ∧ w m ≤ 3*j := by
  rcases hk.eq_or_lt with rfl | h
  · have := Q.scatter_middle j k
    omega
  · exact Or.inl (Q.scatter_id (Q.past _ h) j)

namespace Spectrum

variable (c : Spectrum p K)

def error (n : ℕ) (Δ : ℝ) :=
  c.C * (2*Δ + 2*c.D*Real.exp (-(c.ν/3)*n))

theorem half (hP : ∀ k ≤ m, a k = w k)
    (hT : Close p K a T γ) (hS : Close p K b S γ) (hγ : γ ≤ c.δ)
    (h : Matched K P Q T S Δ)
    (hr : halfMark r ≤ m) (hb : r/2 ∈ bands K i) (hi : i.1 ≤ N) (hi' : i.1 ≤ N') :
    Causal.Aligned (a (halfMark r)) (b (halfMark r))
      (PhysicalBand.phase p a T i r) (PhysicalBand.phase p b S i r)
      (Elliptic.angle (p.U i (halfMark r))) (c.error (w m) Δ) (c.C*γ) := by
  let d := p.data i r
  let x := Trial.mode i hi
  let y := Trial.mode i hi'
  let H := PhysicalBand.half a (fun q => T q x) r
  let G := PhysicalBand.half b (fun q => S q y) r
  have hs := c.samples d (show d ∈ p.recorded K from ⟨i,r,hb,rfl⟩)
  have ht := c.tails d (show d ∈ p.recorded K from ⟨i,r,hb,rfl⟩)
  have hm : halfMark r < 4*L := by rw [P.size]; exact hr.trans_lt (test_lt _)
  have he := (half_le_mark r).trans_lt hm
  have hw := hP _ hr
  have hcount : H.count = w (halfMark r) := hw
  have hg : w (halfMark r) + Q.extra (halfMark r) = G.count := Q.extra_eq hm
  have ha (j : ℕ) (hj : j < H.count) : ‖H.A j - d.A j‖ ≤ c.δ :=
    (hT.half x (P.returnEdge he) hb hj).trans hγ
  have hb' (j : ℕ) (hj : j < G.count) : ‖G.A j - d.A j‖ ≤ γ :=
    hS.half y (Q.returnEdge he) hb hj
  have hc : 0 ≤ c.C := zero_le_one.trans c.one
  have hφ : PhysicalBand.phase p a T i r = H.phase d := PhysicalBand.phase_mode p a T x r
  have hψ : PhysicalBand.phase p b S i r = G.phase d := PhysicalBand.phase_mode p b S y r
  rw [hφ,hψ,hw,Half.phase,Half.phase,hcount]
  refine aligned_scatter hg _ _ ?_ ?_

  · intro j hj
    have h₁ : j < H.count := hj.trans_eq hcount.symm
    have h₂ : scatter (w (halfMark r)) (Q.extra (halfMark r)) j < G.count :=
      (scatter_lt hj _).trans_eq hg
    have hD := h.half he hb hi hi' hj
    rw [P.scatter_id hw] at hD
    exact (hs.half_angle_middle ht h₂ h₁ ((hb' _ h₂).trans hγ) (ha _ h₁)
      (Q.scatter_prefix hr j)).trans
        (mul_le_mul_of_nonneg_left (add_le_add hD le_rfl) hc)
  · intro j hj
    have h₂ : w (halfMark r)/2+j < G.count := by omega
    exact (hs.half_angle_close h₂ ((hb' _ h₂).trans hγ)).trans
      (mul_le_mul_of_nonneg_left (hb' _ h₂) hc)

end Spectrum

variable {x y : Causal.Run} {t : TestId}

/-- Only the tested mark can have different counts among this gap's
intermediate marks. The earlier ones incur no nominal-tail shift. -/
theorem Spectrum.both (c : Spectrum p K)
    {T : ℕ → Mode x.cutoff → Transfer} {S : ℕ → Mode y.cutoff → Transfer}
    {P : Plan m B L x.cutoff w x.count} {Q : Plan m B L y.cutoff w y.count}
    (hp : Causal.Pair K p.model.H base m t x y)
    (hP : ∀ k ≤ m, x.count k = w k)
    (hφ : x.phase = PhysicalBand.phase p x.count T)
    (hψ : y.phase = PhysicalBand.phase p y.count S)
    (hT : Close p K x.count T γ) (hS : Close p K y.count S γ) (hγ : γ ≤ c.δ)
    (h : Matched K P Q T S Δ) (hj : Inside t.2.1 t.2.2 j) (hjm : j ≤ m) :
    Causal.Both x y t.1 j (Elliptic.angle (p.model.U t.1 j))
      (c.error (x.count m) Δ) (c.C*γ) := by
  intro r hr
  have he : halfMark r = j := by unfold halfMark; unfold Inside at hj; omega
  have hb : r/2 ∈ bands K t.1 := by
    unfold Inside at hj
    exact hp.test.covered r (by omega) (by omega)
  have hx := ((mem_trim_iff ..).mp (mem_finiteTests.mp hp.keepLeft).both_halves.2.2).1
  have hy := ((mem_trim_iff ..).mp (mem_finiteTests.mp hp.keepRight).both_halves.2.2).1
  have hh := c.half hP hT hS hγ h (he.trans_le hjm) hb hx hy
  rw [he,←hφ,←hψ,←hP m le_rfl] at hh
  exact hh

/-- The finite comparison needed for the angle test. The witnesses are
actual transfer arrays on both tables. Their angle functions are the
ones used in computing the normalized signed products. -/
def Transfers (p : Route) (K : ℕ) (base : ℕ → ℕ) (runs : Set Causal.Run)
    (γ : ℝ) (Δ : ℕ → ℝ) : Prop :=
  ∀ m t, ∀ x ∈ runs, ∀ y ∈ runs, Causal.Pair K p.model.H base m t x y →
    let w := common base m x.count y.count
    ∀ (P : Plan m (Causal.budget K) (cutoff m) x.cutoff w x.count)
      (Q : Plan m (Causal.budget K) (cutoff m) y.cutoff w y.count),
      ∃ (T : ℕ → Mode x.cutoff → Transfer) (S : ℕ → Mode y.cutoff → Transfer),
        x.phase = PhysicalBand.phase p x.count T ∧
        y.phase = PhysicalBand.phase p y.count S ∧
        Close p K x.count T γ ∧ Close p K y.count S γ ∧ Matched K P Q T S (Δ m)

theorem Transfers.both {runs : Set Causal.Run} {d : ℕ → ℝ} (c : Spectrum p K)
    (h : Transfers p K base runs γ d)
    (hl : ∀ j, 12 * (Causal.budget K + 2) ≤ base j) (hγ : γ ≤ c.δ)
    (hx : x ∈ runs) (hy : y ∈ runs) (hp : Causal.Pair K p.model.H base m t x y)
    (hj : Inside t.2.1 t.2.2 j) (hjm : j ≤ m) :
    Causal.Both x y t.1 j (Elliptic.angle (p.model.U t.1 j))
      (c.error (x.count m) (d m)) (c.C*γ) := by
  obtain ⟨P,Q⟩ := plans hp hl
  obtain ⟨T,S,hφ,hψ,hT,hS,hm⟩ := h m t x hx y hy hp P Q
  exact c.both hp (fun _ hk => common_left hp hk) hφ hψ hT hS hγ hm hj hjm

theorem Transfers.stepComparison {runs : Set Causal.Run} {d : ℕ → ℝ} {ε : ℝ} (c : Spectrum p K)
    (h : Transfers p K base runs γ d)
    (hl : ∀ j, 12 * (Causal.budget K + 2) ≤ base j) (hγ : 0 ≤ γ) (hs : γ ≤ c.δ)
    (he : ∀ a, Causal.Window K base a → ∀ j m : ℕ, j ≤ m →
      2 * a j * c.error (a m) (d m) + 2 * Causal.budget K * (c.C * γ) ≤ ε) :
    Causal.StepComparison p.model K base runs ε := by
  intro m t x hx y hy hp j hj hjm
  exact ⟨_,_,mul_nonneg (zero_le_one.trans c.one) hγ,he _ hp.left _ _ hjm,
    h.both c hl hs hx hy hp hj hjm⟩

end Kirchhoff.Gevrey.Aligned
