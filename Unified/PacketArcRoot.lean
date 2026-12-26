module

public import Unified.PacketArcLift
public import Unified.PacketArcMoments

@[expose] public section

/-!
# The actual signed lift from a family of probability packets

The active indexing type may be a subtype of the physical labels,
while integration uses the finite spectral support. The injection
below allows the same argument for both edge types and either sign.
-/

noncomputable section

namespace Kirchhoff.Weights.Cluster

open Set MeasureTheory Finset
open Damping.Arcs (Entry lowShift packetEntry sectionLift start)
open scoped Classical

variable {ι J : Type*} [Fintype ι] [Fintype J] [DecidableEq J]

structure SectionIndex (A : Finset ι) (low : ι) (i : J) (e : J → ι) : Prop where
  injective : Function.Injective e
  active : ∀ j, e j ∈ A
  cover : ∀ k ∈ A, ∃ j, e j = k
  marked : e i = low

structure ChartAt (low : ι) (i : J) (e : J → ι)
    (z : ι → Pair) (x : Modal.Mark.Chart J) : Prop where
  zero : z low = 0
  read : ∀ j, j ≠ i → z (e j) = x j

def projected (e : J → ι) (z : ι → Pair) : Modal.State J :=
  (fun j => (z (e j)).1,fun j => (z (e j)).2)

variable {A : Finset ι} {low : ι} {i : J} {e : J → ι}
  {z y : ι → Pair} {x w : Modal.Mark.Chart J}

omit [Fintype ι] in
theorem SectionIndex.squares (b : SectionIndex A low i e) (u : ChartAt low i e z x)
    (s : Pair → ℝ) (h0 : s 0 = 0) :
    ∑ j ∈ univ.erase i, s (x j)^2 = ∑ k ∈ A, s (z k)^2 := by
  have he : ∑ j, s (z (e j))^2 = ∑ k ∈ A, s (z k)^2 := by
    apply sum_bij (fun j _ => e j)
    · exact fun j _ => b.active j
    · exact fun _ _ _ _ he => b.injective he
    · intro k hk
      obtain ⟨j,hj⟩ := b.cover k hk
      exact ⟨j,mem_univ _,hj⟩
    exact fun _ _ => rfl
  rw [← he,← add_sum_erase _ _ (mem_univ i),b.marked,u.zero,h0,zero_pow (by decide : 2 ≠ 0),
    zero_add]
  exact sum_congr rfl fun j hj => by rw [u.read j (mem_erase.mp hj).1]

omit [Fintype ι] [Fintype J] in
theorem SectionIndex.change {D : ℝ} (b : SectionIndex A low i e)
    (u : ChartAt low i e z x) (v : ChartAt low i e y w)
    (hD : 0 ≤ D) (hd : ∀ j, j ≠ i → ‖x j - w j‖ ≤ D)
    (hp : ∀ j ∉ A, z j = y j) (j : ι) :
    ‖z j - y j‖ ≤ D := by
  by_cases h : j ∈ A
  · obtain ⟨k,rfl⟩ := b.cover j h
    by_cases hk : k = i
    · subst k
      simpa only [b.marked,u.zero,v.zero,sub_self,norm_zero] using hD
    rw [u.read k hk,v.read k hk]
    exact hd k hk
  rw [hp j h,sub_self,norm_zero]
  exact hD


variable {Ω : ι → Type*}
  [∀ j, TopologicalSpace (Ω j)] [∀ j, CompactSpace (Ω j)]
  [∀ j, MeasurableSpace (Ω j)] [∀ j, OpensMeasurableSpace (Ω j)]
  {ν : ∀ j, Measure (Ω j)} [∀ j, IsProbabilityMeasure (ν j)]
  {θ β H E E' ε D m : ℝ} {κ : ι → ℝ} {h : Curves Ω}

theorem SectionIndex.margin (b : SectionIndex A low i e) (u : ChartAt low i e z x)
    (ν : ∀ j, Measure (Ω j)) [∀ j, IsProbabilityMeasure (ν j)]
    (h : Curves Ω) (β E E' : ℝ) :
    Modal.Mark.margin β E (-(positionAdjustment ν A z h))
        (-(velocityAdjustment ν A low E E' z h)) i x =
      E' - energy ν β (replaceV low z 0) h + (meanV ν low h)^2 := by
  have h0 : replaceV low z 0 = z := by
    have hv : (z low).2 = 0 := by rw [u.zero]; rfl
    simpa only [hv] using replaceV_self low z
  have hx := b.squares u Prod.fst rfl
  have hv := b.squares u Prod.snd rfl
  rw [h0,Modal.Mark.margin]
  dsimp only
  rw [hx,hv]
  unfold positionAdjustment velocityAdjustment adjustment energy kinetic potential strain
  ring

theorem SectionIndex.lift (b : SectionIndex A low i e) (u : ChartAt low i e z x)
    (ν : ∀ j, Measure (Ω j)) [∀ j, IsProbabilityMeasure (ν j)]
    (h : Curves Ω) (θ β E E' : ℝ) :
    projected e (restored ν low θ β E' z h) =
      sectionLift i θ β E (positionAdjustment ν A z h)
        (velocityAdjustment ν A low E E' z h) x - lowShift i (meanV ν low h) := by
  have hn (j : J) (hj : j ≠ i) : e j ≠ low := by
    rw [← b.marked]
    exact fun he => hj (b.injective he)
  apply Prod.ext
  · funext j
    by_cases hj : j = i
    · subst j
      simp [projected,restored,replaceV,b.marked,u.zero,sectionLift,Damping.Arcs.orient,
        Gevrey.EventDiff.lift,Modal.Mark.restore,lowShift]
    simp [projected,restored,replaceV,u.read j hj,sectionLift,Damping.Arcs.orient,
      Gevrey.EventDiff.lift,Modal.Mark.restore,lowShift,hj]
  funext j
  by_cases hj : j = i
  · subst j
    simp [projected,restored,replaceV,b.marked,sectionLift,Damping.Arcs.orient,
      Gevrey.EventDiff.lift,Modal.Mark.restore,lowShift,sectionVelocity,lowRoot,b.margin u]
  simp [projected,restored,replaceV,u.read j hj,hn j hj,sectionLift,Damping.Arcs.orient,
    Gevrey.EventDiff.lift,Modal.Mark.restore,lowShift,hj]


theorem SectionIndex.entry (b : SectionIndex A low i e)
    (u : ChartAt low i e z x) (v : ChartAt low i e y w)
    (hn : Fintype.card J ≤ 3) (hθ : |θ| = 1)
    (hβ : 0 ≤ β) (hE : 0 ≤ E) (hm : 0 < m) (hD : 0 ≤ D)
    (he : ε ≤ 1) (hsmall : (β+E+3)*ε ≤ m^2/2)
    (hx : m^2 ≤ Modal.Mark.margin β E 0 0 i x)
    (hw : m^2 ≤ Modal.Mark.margin β E 0 0 i w)
    (hd : ∀ j, j ≠ i → ‖x j - w j‖ ≤ D)
    (hp : ∀ j ∉ A, z j = y j)
    (hH : 0 ≤ H) (hz : ∀ j, ‖z j‖ ≤ H) (hy : ∀ j, ‖y j‖ ≤ H)
    (hf : ∀ j, ‖h j‖ ≤ κ j) (hk : ∀ j, κ j ≤ 1)
    (hB : rootBudget H E E' κ A z ≤ ε) :
    Entry (packetEntry β E m * ε) (packetEntry β E m * D)
      (projected e (restored ν low θ β E' z h)) (projected e (restored ν low θ β E' y h))
      (start i θ β E x) (start i θ β E w) := by
  have hB' : rootBudget H E E' κ A y ≤ ε := by
    have heq : ∑ j ∈ Aᶜ, ‖y j‖^2 = ∑ j ∈ Aᶜ, ‖z j‖^2 := by
      exact sum_congr rfl fun j hj => by rw [hp j (mem_compl.mp hj)]
    rw [rootBudget,heq]
    exact hB
  obtain ⟨hX,hV,hμ,h₁⟩ := adjustments ν hz hf hk hH A low E E'
  obtain ⟨hY,hW,_⟩ := adjustments ν hy hf hk hH A low E E'
  have h₂ := mul_le_mul_of_nonneg_right (h₁.trans hB) hD
  obtain ⟨hXY,hVW⟩ := adjustment_gaps ν (b.change u v hD hd hp) hf hp low E E'
  rw [b.lift u ν h θ β E E',b.lift v ν h θ β E E']
  exact Damping.Arcs.shifted_entry hn hθ hβ hE hm hD he hsmall hx hw hd
    (hX.trans hB) (hV.trans hB) (hY.trans hB') (hW.trans hB') (hμ.trans hB)
    (hXY.trans h₂) (hVW.trans h₂)

end Kirchhoff.Weights.Cluster
