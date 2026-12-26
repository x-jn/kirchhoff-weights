module

public import Weights.CutReference
public import Weights.CutParameters
public import Kirchhoff.Cascade.CutWindows

@[expose] public section

/-!
# A common compact neighborhood of the four references

The same scalar radius bounds the perturbations of both energy parameters
and of all four independent factors. The neighborhood and the positive
time margins are chosen before any factor array or waiting times.
-/

noncomputable section

namespace Kirchhoff.Weights.CutReference

open Filter Set Metric Modal Modal.Mark Cascade Cascade.MarkTemplates Cascade.Factors CutAssembly
open scoped ContDiff Topology BoundedContinuousFunction

variable {a f g β E : ℝ} {V : Set Key} {B : Fin 4 → Return}
    {y : Key → Pair} {T : Key → ℝ} {m : MovingMarks β E B V y T}
    {P : System a f g β E y T}

abbrev Four (m : MovingMarks β E B V y T) (P : System a f g β E y T) :=
  ∀ r : Fin 4, Reference m (P r) (nominalRates a f g r)

theorem four (m : MovingMarks β E B V y T) (P : System a f g β E y T)
    (ha : 0 < a) (hV : ∀ r, V ∈ 𝓝 (key a false (Profile.nominal a f g r))) :
    Nonempty (Four m P) :=
  ⟨fun r => Classical.choice
    (exists_reference m (P r) (mem_of_mem_nhds (P r).near) (anchor_mem ha hV r))⟩

def input (a f g : ℝ) (r : Fin 4) (p : (ℝ × ℝ) × Profile.Quad) : MovingMarks.Base r :=
  (p.1,rates a f g r p.2)

theorem input_smooth (a f g : ℝ) (r : Fin 4) : ContDiff ℝ ∞ (input a f g r) :=
  contDiff_fst.prodMk ((smooth_rates a f g r).comp contDiff_snd)

/-- Uniform reserves around the complete orbit, in native coordinates
and before any sign changes needed to concatenate generations. -/
structure Room (X : Four m P) (δ D : ℝ) : Prop where
  positive : 0 < δ
  bound : 0 < D
  small : δ < 1
  beta : δ < β
  energy : δ < E
  rates : ∀ r, δ ≤ (X r).μ
  bounds : ∀ r, (X r).C ≤ D ∧ (X r).K ≤ D
  inside : ∀ r, ∀ q ∈ closedBall (β,E) δ, ∀ z ∈ closedBall (1 : Profile.Quad) δ,
    input a f g r (q,z) ∈ closedBall ((β,E),nominalRates a f g r) ((X r).d / 2)
  slice : ∀ r, ∀ z ∈ closedBall (1 : Profile.Quad) δ,
    let H := CutReference.rates a f g r z
    let h := nominalRates a f g r
    H ∈ (P r).W ∧ (X r).x ((β,E),H) = (P r).x H ∧
    m.left (P r) h ((β,E),H) = Cut.markedLeft a r (pair r) y (P r).v H ∧
    m.right (P r) h ((β,E),H) = (P r).b.markedRight a r (pair r) y (P r).v H
  windows : ∀ r, ∀ q ∈ closedBall (β,E) δ, ∀ z ∈ closedBall (1 : Profile.Quad) δ,
    let p := input a f g r (q,z)
    (P r).b.Windows p ((X r).x p) D δ δ δ δ

private theorem edge_room (X : Four m P) (r : Fin 4) :
    ∃ d D : ℝ, 0 < d ∧ 0 < D ∧ d ≤ (X r).μ ∧ (X r).C ≤ D ∧ (X r).K ≤ D ∧
      ∀ q ∈ closedBall (β,E) d, ∀ z ∈ closedBall (1 : Profile.Quad) d,
        let p := input a f g r (q,z)
        p ∈ closedBall ((β,E),nominalRates a f g r) ((X r).d / 2) ∧
        (CutReference.rates a f g r z ∈ (P r).W ∧
          (X r).x ((β,E),CutReference.rates a f g r z) = (P r).x (CutReference.rates a f g r z) ∧
          m.left (P r) (nominalRates a f g r) ((β,E),p.2) = Cut.markedLeft a r (pair r) y (P r).v p.2 ∧
          m.right (P r) (nominalRates a f g r) ((β,E),p.2) =
            (P r).b.markedRight a r (pair r) y (P r).v p.2) ∧
        (P r).b.Windows p ((X r).x p) D d d d d := by
  let p := ((β,E),nominalRates a f g r)
  have hp : p ∈ closedBall p (X r).d := mem_closedBall_self (X r).radius.le
  have hc := ((X r).smooth p hp).1.continuousAt
  obtain ⟨D,m₀,v,ρ,R,hD,hm,hv,hρ,hR,hw⟩ :=
    Cut.windows_near (P := id) (c := p) ((X r).continued p hp).inside continuousAt_id hc
  have hi : Tendsto (input a f g r) (𝓝 ((β,E),(1 : Profile.Quad))) (𝓝 p) :=
    (input_smooth a f g r).continuous.tendsto _
  have hW : (P r).W ∈ 𝓝 p.2 :=
    (P r).isOpen.mem_nhds (mem_of_mem_nhds (P r).near)
  have hslice := (eventually_mem_set.mpr hW).and
    ((X r).slice.and (m.agree_fixed (P r) (X r).anchors))
  have hhalf : 0 < (X r).d / 2 := half_pos (X r).radius
  have hs : Tendsto Prod.snd (𝓝 p) (𝓝 p.2) := continuous_snd.tendsto p
  obtain ⟨e,he,hgood⟩ := nhds_basis_closedBall.eventually_iff.mp
    (hi.eventually ((eventually_mem_set.mpr (closedBall_mem_nhds p hhalf)).and
      ((hs.eventually hslice).and hw)))
  let d := min e (min (X r).μ (min m₀ (min v (min ρ R))))
  have hd : 0 < d := lt_min he (lt_min (X r).rate (lt_min hm (lt_min hv (lt_min hρ hR))))
  have hle : d ≤ e ∧ d ≤ (X r).μ ∧ d ≤ m₀ ∧ d ≤ v ∧ d ≤ ρ ∧ d ≤ R := by
    simp only [← le_min_iff]
    exact le_refl d
  let A := max D (max (X r).C (X r).K)
  refine ⟨d,A,hd,hD.trans_le (le_max_left _ _),hle.2.1,
    le_trans (le_max_left _ _) (le_max_right _ _),
    le_trans (le_max_right _ _) (le_max_right _ _),?_⟩
  intro q hq z hz
  have hqz : (q,z) ∈ closedBall ((β,E),(1 : Profile.Quad)) e := by
    rw [mem_closedBall, Prod.dist_eq]
    exact (max_le (mem_closedBall.mp hq) (mem_closedBall.mp hz)).trans hle.1
  obtain ⟨h₁,h₂,h₃⟩ := hgood hqz
  exact ⟨h₁,h₂,h₃.mono (le_max_left _ _) hd.le hle.2.2.1 hle.2.2.2.1
    hle.2.2.2.2.1 hle.2.2.2.2.2⟩

/-- Simultaneous compact control, including at the discontinuous choices
of the indices and signs used in the infinite array. -/
theorem common_room (X : Four m P) (hβ : 0 < β) (hE : 0 < E) :
    ∃ δ D, Room X δ D := by
  choose d A hd hA hdμ hC hK H using edge_room X
  have hs : ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ r, s < d r :=
    eventually_all.mpr fun r => (gt_mem_nhds (hd r)).filter_mono nhdsWithin_le_nhds
  have he : ∀ᶠ s in 𝓝[>] (0 : ℝ), s < min 1 (min β E) :=
    (gt_mem_nhds (lt_min zero_lt_one (lt_min hβ hE))).filter_mono nhdsWithin_le_nhds
  obtain ⟨δ,hδ,hδ',hsmall⟩ := (eventually_mem_nhdsWithin.and (hs.and he)).exists
  obtain ⟨h₁,h₂,h₃⟩ : δ < 1 ∧ δ < β ∧ δ < E := by simpa only [lt_min_iff] using hsmall
  have hb : ∀ᶠ D in atTop, ∀ r, A r ≤ D := eventually_all.mpr fun _ => eventually_ge_atTop _
  obtain ⟨D,hD,hD'⟩ := ((eventually_gt_atTop 0).and hb).exists
  refine ⟨δ,D,hδ,hD,h₁,h₂,h₃,fun r => (hδ' r).le.trans (hdμ r),
    fun r => ⟨(hC r).trans (hD' r),(hK r).trans (hD' r)⟩,?_,?_,?_⟩
  · intro r q hq z hz
    exact (H r q (closedBall_subset_closedBall (hδ' r).le hq) z
      (closedBall_subset_closedBall (hδ' r).le hz)).1
  · intro r z hz
    exact (H r _ (mem_closedBall_self (hd r).le) z
      (closedBall_subset_closedBall (hδ' r).le hz)).2.1
  · intro r q hq z hz
    have hl := (hδ' r).le
    exact (H r q (closedBall_subset_closedBall hl hq) z
      (closedBall_subset_closedBall hl hz)).2.2.mono (hD' r) (le_of_lt hδ) hl hl hl hl

variable {X : Four m P} {δ D : ℝ}

/-- Half of the original ball remains available around any selected
factor value. This uses the same chart and the same continued orbit. -/
theorem Room.recenter_subset (H : Room X δ D) (r : Fin 4) {z : Profile.Quad}
    (hz : z ∈ closedBall (1 : Profile.Quad) δ) :
    closedBall ((β,E),CutReference.rates a f g r z) ((X r).d/2) ⊆
      closedBall ((β,E),nominalRates a f g r) (X r).d := by
  intro p hp
  have hd := H.inside r (β,E) (mem_closedBall_self H.positive.le) z hz
  rw [mem_closedBall] at hp hd ⊢
  exact (dist_triangle p ((β,E),CutReference.rates a f g r z) _).trans
    ((add_le_add hp hd).trans (add_halves _).le)

/-- The derivative estimate and the Lipschitz estimate survive a change
of center, without a new choice of reference data. -/
theorem Room.recenter (H : Room X δ D) (r : Fin 4) {z : Profile.Quad}
    (hz : z ∈ closedBall (1 : Profile.Quad) δ) :
    Inverse.TailControl (X r).x (m.left (P r) (nominalRates a f g r))
      (m.right (P r) (nominalRates a f g r)) ((β,E),CutReference.rates a f g r z)
      ((X r).d/2) (X r).μ (X r).C := by
  have sub := H.recenter_subset r hz
  have ht := (X r).control
  exact ⟨fun p hp => ht.size p (sub hp),
    fun p hp q hq => ht.ordinary p (sub hp) q (sub hq),
    fun n p hp => ht.derivative n p (sub hp),
    fun n p hp q hq => ht.change n p (sub hp) q (sub hq)⟩

/-- The physical time of every selected step belongs to the same
positive compact interval, including the middle flight. -/
theorem Room.duration (H : Room X δ D) (r : Fin 4) {q : ℝ × ℝ} {z : Profile.Quad}
    (hq : q ∈ closedBall (β,E) δ) (hz : z ∈ closedBall (1 : Profile.Quad) δ) (i : ℤ) :
    let p := input a f g r (q,z)
    (P r).b.time (Cut.tag i) (p,(X r).x p i) ∈ Icc δ D := by
  have hw := H.windows r q hq z hz
  have hh : 0 ≤ δ := H.positive.le
  intro p
  have hself (j : ℤ) : ‖(X r).x p j - (X r).x p j‖ ≤ δ := by
    simpa only [sub_self, norm_zero] using hh
  rcases lt_trichotomy i 0 with hi | hi | hi
  · rw [Cut.tag_left hi]
    exact (hw.left i hi ((X r).x p i) (hself i)).duration
      ⟨sub_le_self _ hh, le_add_of_nonneg_right hh⟩
  · subst i
    exact (hw.middle ((X r).x p 0) (hself 0)).duration
      ⟨sub_le_self _ hh, le_add_of_nonneg_right hh⟩
  · rw [Cut.tag_right hi]
    exact (hw.right i hi ((X r).x p i) (hself i)).duration
      ⟨sub_le_self _ hh, le_add_of_nonneg_right hh⟩

open Slow Slow.Chain Slow.Chain.Pattern Certificate.Symbolic

/-- The marked reference families specialize directly to the certified
slow chain, retaining the fixed-slice families used for the passive tests. -/
theorem chain_room {w : AllRows} {ε : ℝ} {x : Fin 4 → ℤ → Hyperbolic.Plane}
    (M : Marks w ε x)
    (P : System (dilation ε) 1 (18/5) (1/2000) (1001/2000) M.y M.T) :
    ∃ m : MovingMarks (1/2000) (1001/2000) M.B M.V M.y M.T, ∃ X : Four m P,
      ∃ δ D, Room X δ D := by
  obtain ⟨m⟩ := moving_chain M
  have ha : 0 < dilation ε := by unfold dilation; positivity
  obtain ⟨X⟩ := four m P ha M.near
  exact ⟨m,X,common_room X (by norm_num) (by norm_num)⟩

end Kirchhoff.Weights.CutReference
