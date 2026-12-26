module

public import Kirchhoff.Cascade.EdgeFamilies

@[expose] public section

set_option linter.concreteInstances false

/-!
# Physical parameters before truncation

The inputs are active periodic data and actual modal trajectories at the
cuts. The four families need only be continued along attainable edge data.
First shrink the active box and fix the uniform duration bounds. For a
given choice of far-region constants, take the width and only then the
repetition period and independent factors. Signed lifts and all the
chronological waiting tests are performed on the infinite itinerary.
-/

noncomputable section

namespace Kirchhoff.Cascade.MarkTemplates

open Modal Modal.Mark Factors Filter Function Set Frequencies Parameters PassiveRoute ModalTail
open scoped Topology

variable {a α κ β E f g lo hi : ℝ} {p K : ℕ} [NeZero p] {b : Values p}
  {U S : Set EdgeData} {V : Set Key} {y : Key → Pair} {T : Key → ℝ}
  {σ : Type*} {w : σ → EdgeData → State (Fin 3)} {L R : σ → EdgeData → ℕ → ℝ}

/-- Sign changes do not change a coefficient, so one can use the unsigned
representative of each marked pair in the passive equations. -/
def pieces (a β : ℝ) (y : Key → Pair) (T : Key → ℝ)
    (w : σ → EdgeData → State (Fin 3)) (L R : σ → EdgeData → ℕ → ℝ) :
    Family σ :=
  family a β y T (fun _ _ _ => 1) w L R

/-- Original two-mode states at all marks, including their two
simultaneous signed embeddings in the incident three-mode sections. -/
def Aligned (a f g β E : ℝ) (b : Values p) (y : Key → Pair) (T : Key → ℝ)
    (z : ℕ → State (Fin 3)) (L R : ℕ → ℕ → ℝ) : Prop :=
    ∃ (u : ℕ → Fin 3 → ℝ) (s : ℕ → Pair),
      (∀ m, u m = ![1, 1, 1] ∨ u m = ![1, -1, 1]) ∧
      (∀ m i, u m i ^ 2 = 1) ∧
      (∀ m, s m ∈ sectionSet β E 0 ∧
        profile β (markFreq a f g b m) (s m) = coeffAt β a f g b y m ∧
        (∃ d : Fin 2 → ℝ, (∀ i, d i ^ 2 = 1) ∧ d 0 = 1 ∧
          s m = reflectPairs d (y (atMark a f g b m))) ∧
        Periodic (flow β (markFreq a f g b m) (s m)) (physicalDuration a f g b T m)) ∧
      ∀ m, let e := edgeData a f g b m
           let x := reflectPairs (u m) (z m)
           profile β (triple e) x = profile β (triple e) (z m) ∧
           Returns β (triple e) x (liftState (embedPair false e.1) (s m))
             (L m) (-duration a T false e) ∧
           Returns β (triple e) x (liftState (embedPair true e.1) (s (m+1)))
             (R m) (duration a T true e)

/-- One and the same array of ideal frequencies works for every branch
choice. In each branch the model uses the actual transfer across the
whole connecting segment. -/
def Selected [Kirchhoff.Cascade.Growth] (a f g α κ β E lo hi : ℝ) (K : ℕ) (b : Values p)
    (y : Key → Pair) (T : Key → ℝ) (w : σ → EdgeData → State (Fin 3))
    (L R : σ → EdgeData → ℕ → ℝ) : Prop :=
  b ∈ box lo hi ∧ Avoids (pieces a β y T w L R) a f g b K ∧
    Injective (Factors.Ω a f g b) ∧
    (∀ i : Label, f * lo * a ^ i.1 ≤ Factors.Ω a f g b i ∧
      Factors.Ω a f g b i ≤ g * hi * a ^ i.1) ∧
    (∃ η : ℝ, 0 < η ∧ ∀ i j : Label, i ≠ j →
      η * max (Factors.Ω a f g b i) (Factors.Ω a f g b j) ≤
        |Factors.Ω a f g b i - Factors.Ω a f g b j|) ∧
    ∀ tag : ℕ → σ,
      let X := sequence (pieces a β y T w L R) a f g b tag
      let r := route a f g b X
      Joined a X ∧ Prepared r K ∧ WithWaits a α κ β E (Factors.Ω a f g b) K r.model.U ∧
      r.U = physicalPeriods a f g b (coeffAt β a f g b y) (physicalDuration a f g b T) ∧
      Aligned a f g β E b y T (fun m => w (tag m) (edgeData a f g b m))
        (fun m => (X m).L) (fun m => (X m).R) ∧
      ∀ i m j k, r.transfer i (2*m+1) k * r.transfer i (2*m) j =
        PassiveTransfer.euclidean (X m).c (localFreq a f g b m i) ((X m).L j) ((X m).R k)

/-- Physical selection on an already fixed box. -/
theorem select_box [Kirchhoff.Cascade.Growth] [Speed a] [Finite σ]
    (hp : 2 * K + 6 < p) (ha : 1 < a) (hα : 0 < α) (hκ : 0 < κ)
    (hk : κ = Real.log a / 3) (hβ : 0 < β) (hE : 0 < E)
    (hf : 0 < f) (hfg : f < g) (hlo : 0 < lo) (hhi : lo < hi)
    (hbox : ∀ b : Values p, b ∈ box lo hi → ∀ m, edgeData a f g b m ∈ S)
    (hV : ∀ d, MapsTo (key a d) S V) (hy : ContinuousOn y V) (hT : ContinuousOn T V)
    (hpos : ∀ k ∈ V, 0 < T k) (hsec : ∀ k ∈ V, y k ∈ sectionSet β E 0)
    (hret : ∀ k ∈ V, flow β k.2 (y k) (T k) = y k)
    (hw : ∀ s, ContinuousOn (w s) S)
    (hx : ∀ s m, ∀ b : Values p, b ∈ box lo hi →
      let e := edgeData a f g b m
      HasTails a β y T e (w s e) (L s e) (R s e) ∧
      SignLifts.Oriented β e (w s e) (L s e) (R s e)) :
    ∃ b : Values p, Selected a f g α κ β E lo hi K b y T w L R := by
  have ha' := zero_lt_one.trans ha
  let v : σ → Bool → Fin 2 → ℝ := fun _ _ _ => 1
  have hv : ∀ s d j, v s d j ^ 2 = 1 := by simp [v]
  have hc := continuation_of_returns (L := L) (R := R) ha' hβ hbox hV hy hT hpos hret
    hv hw (fun s m b hb => (hx s m b hb).1)
  obtain ⟨b, hb, hav, hi', hbds, hsep, hroute⟩ := MarkTemplates.select w L R
    hp ha hα hκ hk hβ hE hf hfg hlo hhi hv hc
  refine ⟨b, hb, hav, hi', hbds, hsep, ?_⟩
  intro tag
  obtain ⟨hj, hp', hwaits⟩ := hroute tag
  have hreg := fun m => hc.regular (tag m) m b hb
  have ht := physicalDuration_pos ha' (hbox b hb) hV hpos
  refine ⟨hj, hp', hwaits, route_periods w L R tag ha' hv ht, ?_,
    hj.edge_transfer hreg f g b⟩
  exact SignLifts.align b (fun m => w (tag m) (edgeData a f g b m))
    (fun m => L (tag m) (edgeData a f g b m)) (fun m => R (tag m) (edgeData a f g b m))
    (fun m => hsec _ (atMark_mem (hbox b hb) hV m)) (physical_period (hbox b hb) hV hret)
    (fun m => (hx (tag m) m b hb).1) (fun m => (hx (tag m) m b hb).2)


/-- The compact parameter set, duration bounds, and the range of
admissible far-region constants are fixed before the width and all
periodic perturbations. -/
theorem prepare [Kirchhoff.Cascade.Growth] [Speed a] [Finite σ] (ha : 1 < a) (hβ : 0 < β) (hE : 0 < E)
    (hf : 0 < f) (hfg : f < g)
    (hU : ∀ r : Fin 4, Profile.template a f g r ⁻¹' U ∈ 𝓝 (fun _ => 1))
    (hV : ∀ r : Fin 4, V ∈ 𝓝 (key a false (Profile.nominal a f g r)))
    (hy : ContinuousOn y V) (hT : ContinuousOn T V)
    (hpos : ∀ k ∈ V, 0 < T k) (hsec : ∀ k ∈ V, y k ∈ sectionSet β E 0)
    (hret : ∀ k ∈ V, flow β k.2 (y k) (T k) = y k)
    (hw : ∀ s, ContinuousOn (w s) U)
    (hx : ∀ s r z, let e := Profile.template a f g r z
      e ∈ U → (∀ d, key a d e ∈ V) →
      HasTails a β y T e (w s e) (L s e) (R s e) ∧
      SignLifts.Oriented β e (w s e) (L s e) (R s e)) :
    ∃ lo hi : ℝ, 0 < lo ∧ lo < 1 ∧ 1 < hi ∧
      ∃ S : Set EdgeData, IsCompact S ∧ S ⊆ U ∧ (∀ d, MapsTo (key a d) S V) ∧
      (∀ (p : ℕ) [NeZero p], ∀ b : Values p, b ∈ box lo hi → ∀ m, edgeData a f g b m ∈ S) ∧
      (∃ l u : ℝ, 0 < l ∧ 1 ≤ u ∧ ∀ d e, e ∈ S →
        l ≤ duration a T d e ∧ duration a T d e ≤ u) ∧
      (∃ C : ℝ, 1 ≤ C ∧ ∀ s e, e ∈ S → ∀ t, |profile β (triple e) (w s e) t| ≤ C) ∧
      ∀ α κ M B : ℝ, 0 < α → 0 < κ → κ = Real.log a / 3 → 0 < M → 0 < B →
        ∀ᶠ K : ℕ in atTop, Width a α (f * lo) (g * hi) M B K ∧
          ∀ (p : ℕ) [NeZero p], 2 * K + 6 < p →
            ∃ b : Values p, Selected a f g α κ β E lo hi K b y T w L R := by
  have ha' := zero_lt_one.trans ha
  obtain ⟨lo, hi, hlo, hl, hh, S, hc, hs, hm, hb⟩ :=
    MarkTemplates.compact_box ha' f g hU hV
  have hw' := fun s => (hw s).mono hs
  obtain ⟨C, hC, hbnd⟩ := uniform_profile_bound hβ hc hw'
  refine ⟨lo, hi, hlo, hl, hh, S, hc, hs, hm, hb, ?_,
    ⟨C, hC, fun s e he => hbnd s e he (triple e)⟩, ?_⟩
  · exact uniform_duration hc (fun d => continuousOn_duration a hT (hm d))
      (fun d _ he => duration_pos ha' hpos (hm d he))
  intro α κ M B hα hκ hk hM hB
  filter_upwards [eventually_width ha hα (mul_pos hf hlo)
    (mul_pos (hf.trans hfg) (zero_lt_one.trans hh)) hM hB] with K hwidth
  refine ⟨hwidth, ?_⟩
  intro p _ hp
  refine select_box hp ha hα hκ hk hβ hE hf hfg hlo (hl.trans hh) (hb p) hm
    hy hT hpos hsec hret hw' ?_
  intro s m b hb'
  have he := hb p b hb' m
  rw [Profile.edge_eq ha'] at he ⊢
  exact hx s _ _ (hs he) (fun d => hm d he)


/-- The four edge families may be combined into a single continuous
template. Independent signs at the two ends are aligned after selecting
the frequencies. -/
theorem EdgeFamilies.prepare [Kirchhoff.Cascade.Growth] [Speed a] (h : EdgeFamilies a f g β y T)
    (ha : 1 < a) (hβ : 0 < β) (hE : 0 < E) (hf : 0 < f) (hfg : f < g)
    (hV : ∀ r : Fin 4, V ∈ 𝓝 (key a false (Profile.nominal a f g r)))
    (hy : ContinuousOn y V) (hT : ContinuousOn T V)
    (hpos : ∀ k ∈ V, 0 < T k) (hsec : ∀ k ∈ V, y k ∈ sectionSet β E 0)
    (hret : ∀ k ∈ V, flow β k.2 (y k) (T k) = y k) :
    ∃ (U : Set EdgeData) (w : EdgeData → State (Fin 3)) (L R : EdgeData → ℕ → ℝ),
      (∀ r : Fin 4, Profile.template a f g r ⁻¹' U ∈ 𝓝 (fun _ => 1)) ∧
      ContinuousOn w U ∧ (∀ e ∈ U, HasTails a β y T e (w e) (L e) (R e) ∧
        SignLifts.Oriented β e (w e) (L e) (R e)) ∧
      ∃ lo hi : ℝ, 0 < lo ∧ lo < 1 ∧ 1 < hi ∧
        ∃ S : Set EdgeData, IsCompact S ∧ S ⊆ U ∧ (∀ d, MapsTo (key a d) S V) ∧
        (∀ (p : ℕ) [NeZero p], ∀ b : Values p, b ∈ box lo hi → ∀ m, edgeData a f g b m ∈ S) ∧
        (∃ l u : ℝ, 0 < l ∧ 1 ≤ u ∧ ∀ d e, e ∈ S →
          l ≤ duration a T d e ∧ duration a T d e ≤ u) ∧
        (∃ C : ℝ, 1 ≤ C ∧ ∀ e ∈ S, ∀ t, |profile β (triple e) (w e) t| ≤ C) ∧
        ∀ α κ M B : ℝ, 0 < α → 0 < κ → κ = Real.log a / 3 → 0 < M → 0 < B →
          ∀ᶠ K : ℕ in atTop, Width a α (f * lo) (g * hi) M B K ∧
            ∀ (p : ℕ) [NeZero p], 2 * K + 6 < p →
              ∃ b : Values p, Selected a f g α κ β E lo hi K b y T
                (fun _ : Unit => w) (fun _ => L) (fun _ => R) := by
  obtain ⟨U, w, L, R, hU, hw, hx⟩ := h
  obtain ⟨lo, hi, hlo, hl, hh, S, hc, hs, hm, hbox, hd, ⟨C, hC, hb⟩, hchoose⟩ :=
    MarkTemplates.prepare (w := fun _ : Unit => w) (L := fun _ => L) (R := fun _ => R)
      ha hβ hE hf hfg hU hV hy hT hpos hsec hret (fun _ => hw)
      (fun _ _ _ he _ => hx _ he)
  exact ⟨U, w, L, R, hU, hw, hx, lo, hi, hlo, hl, hh, S, hc, hs, hm, hbox, hd,
    ⟨C, hC, hb ()⟩, hchoose⟩


open BandLimit.Model

/-- The product on the actual edge list, in chronological order on a past
band and reverse chronological order on a future band. -/
def actualTravel (a f g : ℝ) (b : Values p) (X : ℕ → Piece)
    (n : ℕ → ℕ) (K N : ℕ) (i : Label) (d : BandSide) : Directions.Op :=
  orderedProduct (fun m => orientBand d
    (PassiveTransfer.euclidean (X m).c (localFreq a f g b m i)
      ((X m).L (n m)) ((X m).R (n (m+1))))) (travelBand K N i d)

theorem Selected.travel_eq [Kirchhoff.Cascade.Growth] (h : Selected a f g α κ β E lo hi K b y T w L R)
    (tag : ℕ → σ) (n : ℕ → ℕ) (N : ℕ) (i : Label) (d : BandSide) :
    let X := sequence (pieces a β y T w L R) a f g b tag
    let r := route a f g b X
    travel (physical r.transfer n i) K N i d = actualTravel a f g b X n K N i d := by
  have he := (h.2.2.2.2.2 tag).2.2.2.2.2
  dsimp only
  rw [BandLimit.Model.travel_eq, actualTravel]
  apply congrArg (fun F => orderedProduct F (travelBand K N i d))
  funext m
  simp only [edge, physical, show halfMark (2*m+1) = m+1 by unfold halfMark; omega,
    show halfMark (2*m) = m by unfold halfMark; omega, he]

/-- The positive lower bound is for the physical product divided by its
actual unsigned divisor. The subproduct bound also covers the empty
band. Both bounds use the same infinite rule as the frozen trial data. -/
theorem Selected.reference [Kirchhoff.Cascade.Growth] (h : Selected a f g α κ β E lo hi K b y T w L R)
    (tag : ℕ → σ) :
    let X := sequence (pieces a β y T w L R) a f g b tag
    let r := route a f g b X
    ∃ c B : ℝ, r.model.Bounds K c ∧ 1 ≤ B ∧ ∃ n : ℕ → ℕ → ℕ,
      (∀ J, Window K J (n J)) ∧ (∀ J, r.model.Passed K c (n J)) ∧
      ∀ C : ℝ, 11 ≤ C → ∀ ε : ℝ, 0 < ε →
        ∀ᶠ J : ℕ in atTop, Waits K J (n J) ∧
          Controls a α κ β E C ε (Factors.Ω a f g b) J ∧
          BandEstimates r.model r.transfer r.multiplier K (n J) (c^(2 * width K) / 2) B ε ∧
          ∀ N i d,
            let P := actualTravel a f g b X (n J) K N i d
            let D := cost r.multiplier (n J) K N i d
            1 ≤ D ∧ c^(2 * width K) / 2 ≤ ‖D⁻¹ • P‖ ∧
              (size K N i d ≠ 0 → ∀ e, ‖e‖ = 1 → r.model.Inner i d e →
                ‖Directions.defect (D⁻¹ • P) e‖ < ε) := by
  obtain ⟨_, hp, hw, _⟩ := h.2.2.2.2.2 tag
  obtain ⟨hf, ha, hb⟩ := hp.realize
  obtain ⟨c, B, hc, hB, n, hn, hx, he⟩ := hw.band rfl hf ha hb
  refine ⟨c, B, hc, hB, n, hn, hx, ?_⟩
  intro C hC ε hε
  filter_upwards [he C hC ε hε] with J hJ
  refine ⟨hJ.1, hJ.2.1, hJ.2.2, ?_⟩
  intro N i d
  have hm := hJ.2.2.1 N i d
  rw [h.travel_eq tag (n J) N i d] at hm
  exact hm

end Kirchhoff.Cascade.MarkTemplates
