module

public import Damping.ArcsPassiveMark
public import Damping.ArcsUnique

@[expose] public section

/-!
# Moving the mark without moving the passive input

The parameter of the active system at entry is determined by the
passive pairs and total energy. This makes it possible to launch
a second arc from the marked chart at this very parameter, then to
freeze it. The new ideal arc uses the original window and the
prescribed sign throughout.
-/

noncomputable section

namespace Damping.Arcs

open Set Kirchhoff

variable {ι : Type*} {B A : Finset ι}
  {β H T r E E' σ m τ u κ ν δ δ' t s K : ℝ}
  {W L ρ d η : ι → ℝ} {P Q x v y w f g : ι → ℝ → ℝ}
  {i l : A} {a b z : Modal.Mark.Chart ↥A}

def entryParameter (B : Finset ι) (β E' : ℝ) (P Q : ι → ℝ → ℝ) : ℝ × ℝ :=
  (β + mass B P 0, E' - mass B Q 0 - potential β (mass B P 0))

theorem Near.parameter (h : Near B A W P Q E E' r δ i a b)
    (hW : ∀ j ∈ B, 1 ≤ W j) (hβ : 0 ≤ β) (hδ : δ ≤ 1) :
    ‖entryParameter B β E' P Q - (β,E)‖ ≤ (β+3)*δ := by
  have hX := mass_nonneg B P 0
  have hV := mass_nonneg B Q 0
  have hs := (quadratic_mass hW P Q).trans (h.quadratic_le hW hδ)
  have hx := (le_add_of_nonneg_right hV).trans hs
  have hv := (le_add_of_nonneg_left hX).trans hs
  have hp : |potential β (mass B P 0)| ≤ (β+1)*δ := by
    have hh := potential_change hβ hX (le_refl 0) (add_le_add le_rfl (hx.trans hδ))
      (add_le_add le_rfl zero_le_one) (by simpa [abs_of_nonneg hX] using hx :
        |mass B P 0 - 0| ≤ δ)
    simpa [potential] using hh
  apply amp_le
  · change |β + mass B P 0 - β| ≤ _
    rw [add_sub_cancel_left, abs_of_nonneg hX]
    exact hx.trans (le_mul_of_one_le_left (hX.trans hx) (by linarith only [hβ]))
  · change |E' - mass B Q 0 - potential β (mass B P 0) - E| ≤ _
    rw [show E' - mass B Q 0 - potential β (mass B P 0) - E =
      E'-E-mass B Q 0-potential β (mass B P 0) by ring]
    have hv' : |mass B Q 0| ≤ δ := by rwa [abs_of_nonneg hV]
    exact (abs_sub _ _).trans ((add_le_add
      ((abs_sub _ _).trans (add_le_add h.energy hv')) hp).trans_eq (by ring))

theorem Near.enlarge (h : Near B A W P Q E E' r δ i a b) (hd : δ ≤ δ') :
    Near B A W P Q E E' r δ' i a b :=
  ⟨h.rate.trans hd,h.energy.trans hd,
    h.moment.trans (pow_le_pow_left₀ ((abs_nonneg _).trans h.energy) hd _),
    fun j hj => (h.active j hj).trans hd⟩

theorem Near.move (h : Near B A W P Q E E' r δ i a b)
    (hW : ∀ j ∈ B, 1 ≤ W j) (hβ : 0 ≤ β) (hδ : δ ≤ 1) (hK : 1 ≤ K)
    (hd : K*((β+3)*δ) ≤ δ')
    (hz : ∀ j, j ≠ i → ‖z j - b j‖ ≤ K * ‖entryParameter B β E' P Q - (β,E)‖) :
    Near B A W P Q E E' r δ' i z b := by
  have h₀ := (abs_nonneg _).trans h.energy
  have h₁ := le_mul_of_one_le_left h₀ (by linarith only [hβ] : 1 ≤ β+3)
  have hh := h.enlarge (h₁.trans ((le_mul_of_one_le_left (h₀.trans h₁) hK).trans hd))
  exact ⟨hh.rate,hh.energy,hh.moment,fun j hj => (hz j hj).trans
    ((mul_le_mul_of_nonneg_left (h.parameter hW hβ hδ) (zero_le_one.trans hK)).trans hd)⟩

variable [DecidableEq ι]

theorem StartAt.parameter_eq (h : StartAt B A β H T r E E' σ W ρ d η P Q x v y w i a)
    (he : energy (B ∪ A) β x v 0 = E') :
    parameter (B ∪ A) B β x v 0 = entryParameter B β E' P Q := by
  obtain ⟨hx,hv⟩ := fixed_masses h.fixed
  rw [parameter,entryParameter,stiffness,activeEnergy,hx,hv,he]

structure MarkedArc (A : Finset ι) (H T σ m τ u κ ν : ℝ) (q : ℝ × ℝ)
    (η : ι → ℝ) (f g : ι → ℝ → ℝ) (i l : A) (b : Modal.Mark.Chart ↥A) (t : ℝ) : Prop where
  arc : Bounded A q.1 H T 0 0 η 0 f g
  init : sample A f g 0 = start i σ q.1 q.2 b
  energy : Arcs.energy A q.1 f g 0 = q.2
  low : m/2 ≤ σ * g i.val 0
  hit : Hit T τ u κ ν (η l.val) (f l.val) (g l.val) t

theorem Near.mark (h : Near B A W P Q E E' r δ i a b)
    (p : Band B A β H T r W L ρ d η) (hσ : |σ| = 1) (hE : 0 ≤ E) (hm : 0 < m)
    (hδ : Radius β E m H T u ν δ)
    (h₀ : Reference A β H T E σ m τ u κ ν η f g i l b)
    (hb : β + δ ≤ H) :
    ∃ Y U S, MarkedArc A H T σ m τ u κ ν (entryParameter B β E' P Q) η Y U i l a S := by
  obtain ⟨x,v,y,w,t,s,hz,he,_⟩ := h.stop p hσ hE hm hδ h₀
  obtain ⟨Y,U,S,hf⟩ := h.frozen p hσ hE hm hδ h₀ hz hb
  have hs := h.slice p hσ hE hm hδ
  have ha := h₀.near p hs (h.room p hδ)
    (fun j hj => (h.active j hj).trans (by linarith [hδ.pos]))
  rw [← hz.parameter_eq he]
  refine ⟨Y,U,S,hf.ideal,hf.model hz.toStartAt he,hf.energy,?_,hf.refHit⟩
  have hσσ : σ^2 = 1 := by rw [← sq_abs,hσ,one_pow]
  rw [(hf.initial _ i.property).2,hz.low.2,← mul_assoc,← sq,hσσ,one_mul]
  exact hs.root p ha

variable {q q' : ℝ × ℝ}

theorem MarkedArc.unique
    (h : MarkedArc A H T σ m τ u κ ν q η x v i l a t)
    (h' : MarkedArc A H T σ m τ u κ ν q η y w i l a s) :
    t = s ∧ Agree A T x v y w := by
  have hh := h.arc.agree h'.arc (sample_zero_eq (h.init.trans h'.init.symm))
  exact ⟨hh.time l.property h.hit h'.hit,hh⟩

theorem MarkedArc.low_zero (h : MarkedArc A H T σ m τ u κ ν q η x v i l a t) :
    x i.val 0 = 0 :=
  (congrArg (fun z : Modal.State ↥A => z.1 i) h.init).trans (start_low _ _ _ _ _).1

theorem MarkedArc.other (h : MarkedArc A H T σ m τ u κ ν q η x v i l a t)
    {j : A} (hj : j ≠ i) : (x j.val 0, v j.val 0) = a j :=
  (congrArg (fun z : Modal.State ↥A => (z.1 j,z.2 j)) h.init).trans
    (start_other _ _ _ _ hj)

theorem MarkedArc.transfer
    (h : MarkedArc A H T σ m τ u κ ν q η x v i l a t)
    (h' : MarkedArc A H T σ m τ u κ ν q' η y w i l b s)
    (hn : A.card ≤ 3) (hm : 0 < m) (hσ : |σ| = 1) (hK : 1 ≤ K)
    (hd : ∀ j, j ≠ i → ‖a j - b j‖ ≤ K * ‖q - q'‖) (R : ℝ) :
    ‖Rop 0 (curve A q.1 T x) R t - Rop 0 (curve A q'.1 T y) R s‖ ≤
      passiveShift (ceiling H) T ν * markedLip H m * K * |R| * ‖q - q'‖ := by
  have hv : m ≤ |v i.val 0 + w i.val 0| := by
    have hh := le_abs_self (σ * (v i.val 0 + w i.val 0))
    rw [abs_mul,hσ,one_mul,mul_add] at hh
    linarith only [h.low,h'.low,hh]
  have hg : ∀ j ∈ A.erase i.val, deviation x v y w j ≤
      K * ‖(q.1,Arcs.energy A q.1 x v 0) - (q'.1,Arcs.energy A q'.1 y w 0)‖ := by
    rw [h.energy,h'.energy]
    intro j hj
    obtain ⟨hne,hj⟩ := Finset.mem_erase.mp hj
    have hi : (⟨j,hj⟩ : A) ≠ i := fun he => hne (congrArg Subtype.val he)
    change ‖(x j 0,v j 0) - (y j 0,w j 0)‖ ≤ _
    exact (congrArg₂ (fun a b : ℝ × ℝ => ‖a-b‖) (h.other hi) (h'.other hi)).trans_le
      (hd _ hi)
  have hr := marked_transfer h.arc h'.arc hn i.property l.property
    h.low_zero h'.low_zero hm hv hK hg h.hit h'.hit R
  rw [h.energy,h'.energy] at hr
  exact hr

end Damping.Arcs
