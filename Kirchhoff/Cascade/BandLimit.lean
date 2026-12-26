module

public import Kirchhoff.Cascade.Gap
public import Kirchhoff.Cascade.Products
public import Kirchhoff.Cascade.Directions

@[expose] public section

set_option linter.concreteInstances false

/-!
# A lower bound for a complete passive band

Each edge has two half-stays. An outgoing half includes the following
central flight in its fixed factor. The two powers at an elliptic mark
therefore meet, with no flight between them. The same choices of waits
apply to all terminal cuts and to the reverse transfer.
-/

noncomputable section

namespace Kirchhoff.Cascade.BandLimit

open scoped RealInnerProductSpace InnerProduct Topology Classical
open Finset Filter Directions
open Products (segment segment_add segment_succ segment_succ_left segment_zero)

abbrev Row := Plane →L[ℝ] ℝ

local instance : Fact (Module.finrank ℝ Plane = 2) := ⟨finrank_euclideanSpace_fin⟩

/-- Lower bound witnessed by the inverse. -/
def Lower (δ : ℝ) (P : Op) : Prop :=
  ∃ Q : Op, P * Q = 1 ∧ Q * P = 1 ∧ δ * ‖Q‖ ≤ 1

section Invertible

variable {P Q : Op} {δ ε : ℝ}

theorem Lower.mono (h : Lower δ P) (h' : ε ≤ δ) : Lower ε P := by
  obtain ⟨A, hl, hr, hn⟩ := h
  exact ⟨A, hl, hr, (mul_le_mul_of_nonneg_right h' (norm_nonneg _)).trans hn⟩

theorem Lower.one : Lower 1 1 :=
  ⟨1, one_mul _, one_mul _, by simp⟩

theorem Lower.mul (h : Lower δ P) (k : Lower ε Q) (hδ : 0 ≤ δ) (hε : 0 ≤ ε) :
    Lower (δ * ε) (P * Q) := by
  obtain ⟨A, h₁, h₂, h₃⟩ := h
  obtain ⟨B, k₁, k₂, k₃⟩ := k
  refine ⟨B * A, ?_, ?_, ?_⟩
  · rw [mul_assoc, ← mul_assoc Q, k₁, one_mul, h₁]
  · rw [mul_assoc, ← mul_assoc A, h₂, one_mul, k₂]
  · calc
      _ ≤ δ * ε * (‖B‖ * ‖A‖) := mul_le_mul_of_nonneg_left (norm_mul_le ..) (by positivity)
      _ = δ * ‖A‖ * (ε * ‖B‖) := by ring
      _ ≤ 1 * 1 := mul_le_mul h₃ k₃ (by positivity) zero_le_one
      _ = 1 := one_mul _

private theorem lower_aux {x y a : ℝ} (hδ : 0 ≤ δ) (hy : 0 ≤ y)
    (h : x ≤ a * y) (ha : δ * a ≤ 1) : δ * x ≤ y := by
  refine (mul_le_mul_of_nonneg_left h hδ).trans ?_
  rw [← mul_assoc]
  exact mul_le_of_le_one_left hy ha

theorem Lower.apply (h : Lower δ P) (hδ : 0 ≤ δ) (v : Plane) :
    δ * ‖v‖ ≤ ‖P v‖ := by
  obtain ⟨A, _, hr, hn⟩ := h
  have h' : A (P v) = v := DFunLike.congr_fun hr v
  have he := A.le_opNorm (P v)
  rw [h'] at he
  exact lower_aux hδ (norm_nonneg _) he hn

theorem Lower.comp (h : Lower δ P) (hδ : 0 ≤ δ) (w : Row) :
    δ * ‖w‖ ≤ ‖w ∘L P‖ := by
  obtain ⟨A, hl, _, hn⟩ := h
  have h' : (w ∘L P) ∘L A = w := by
    rw [ContinuousLinearMap.comp_assoc]
    change w ∘L (P * A) = w
    rw [hl]
    rfl
  have he := ContinuousLinearMap.opNorm_comp_le (w ∘L P) A
  rw [h', mul_comm] at he
  exact lower_aux hδ (norm_nonneg _) he hn

theorem Lower.left (h : Lower δ P) (hδ : 0 ≤ δ) (X : Op) :
    δ * ‖X‖ ≤ ‖P * X‖ := by
  obtain ⟨A, _, hr, hn⟩ := h
  have he := norm_mul_le A (P * X)
  rw [← mul_assoc, hr, one_mul] at he
  exact lower_aux hδ (norm_nonneg _) he hn

theorem Lower.right (h : Lower δ P) (hδ : 0 ≤ δ) (X : Op) :
    δ * ‖X‖ ≤ ‖X * P‖ := by
  obtain ⟨A, hl, _, hn⟩ := h
  have he := norm_mul_le (X * P) A
  rw [mul_assoc, hl, mul_one, mul_comm] at he
  exact lower_aux hδ (norm_nonneg _) he hn

theorem lower_segment {A : ℕ → Op} {r n : ℕ} (hδ : 0 ≤ δ)
    (h : ∀ j, r ≤ j → j < r + n → Lower δ (A j)) :
    Lower (δ ^ n) (segment A r n) := by
  induction n with
  | zero => simpa using Lower.one
  | succ n ih =>
    rw [segment_succ, pow_succ']
    exact (h _ (by omega) (by omega)).mul (ih fun j hj hk => h j hj (by omega))
      hδ (pow_nonneg hδ _)

end Invertible

/-- Image vector and covector of a rank-one half-stay. -/
def rank (v : Plane) (w : Row) : Op := w.smulRight v

theorem norm_rank (v : Plane) (w : Row) : ‖rank v w‖ = ‖w‖ * ‖v‖ :=
  ContinuousLinearMap.norm_smulRight_apply _ _

theorem rank_right (v : Plane) (w : Row) (P : Op) :
    rank v w * P = rank v (w ∘L P) := by rfl

theorem rank_step (v x : Plane) (w f : Row) (P : Op) :
    rank x w * (P * rank v f) = w (P v) • rank x f := by
  apply ContinuousLinearMap.ext
  intro z
  change w (P (f z • v)) • x = w (P v) • (f z • x)
  rw [map_smul, map_smul, smul_eq_mul, mul_comm, mul_smul]

theorem rank_lower {v x : Plane} {w : Row} {P : Op} {c : ℝ}
    (h : c * ‖w‖ * ‖v‖ ≤ |w (P v)|) (f : Row) :
    c * ‖rank x w‖ * ‖rank v f‖ ≤ ‖rank x w * (P * rank v f)‖ := by
  rw [rank_step, norm_smul, Real.norm_eq_abs, norm_rank, norm_rank, norm_rank]
  calc
    _ = c * ‖w‖ * ‖v‖ * (‖f‖ * ‖x‖) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right h (by positivity)


theorem rank_one_factor {L : Op} (h : L ≠ 0)
    (hr : Module.finrank ℝ (LinearMap.range L.toLinearMap) = 1) :
    ∃ (v : Plane) (w : Row), v ≠ 0 ∧ w ≠ 0 ∧ L = rank v w := by
  obtain ⟨v,hv,hv'⟩ := finrank_eq_one_iff'.mp hr
  have hne : (v : Plane) ≠ 0 := fun he => hv (Subtype.ext he)
  let w : Row := (‖(v : Plane)‖ ^ 2)⁻¹ • (innerSL ℝ (v : Plane) ∘L L)
  have heq : L = rank v w := by
    apply ContinuousLinearMap.ext
    intro x
    obtain ⟨c,hc⟩ := hv' ⟨L x, ⟨x,rfl⟩⟩
    have hx : c • (v : Plane) = L x := congrArg Subtype.val hc
    change L x = ((‖(v : Plane)‖ ^ 2)⁻¹ * ⟪(v : Plane), L x⟫) • (v : Plane)
    rw [← hx, real_inner_smul_right, real_inner_self_eq_norm_sq, mul_left_comm,
      inv_mul_cancel₀ (pow_ne_zero _ (norm_ne_zero_iff.mpr hne)), mul_one]
  refine ⟨v,w,hne,?_,heq⟩
  intro hw
  apply h
  rw [heq, hw]
  exact ContinuousLinearMap.ext fun x => by simp [rank]

/-- A half-stay uses either an elliptic power and its fixed invertible factor,
or an image vector and covector for a hyperbolic rank-one factor. -/
structure Model where
  H : Label → ℕ → Prop
  U : Label → ℕ → Op
  D : Label → ℕ → Op
  v : Label → ℕ → Plane
  w : Label → ℕ → Row

namespace Model

variable (M : Model)

def factor (n : ℕ → ℕ) (i : Label) (r : ℕ) : Op :=
  let j := halfMark r
  if M.H i j then rank (M.v i r) (M.w i r)
  else if r % 2 = 0 then M.D i r * M.U i j ^ n j
  else M.U i j ^ n j * M.D i r

def testU (m : ℕ) (t : TestId) := M.U t.1 m

/-- Forget every wait from the mark onward. -/
def past (m : ℕ) (p : Fin m → ℕ) (j : ℕ) := if h : j < m then p ⟨j,h⟩ else 0

def incoming : Elliptic.Incoming Plane :=
  fun m t p =>
    M.D t.1 (2*m-1) (segment (M.factor (past m p) t.1) (t.2.1+1)
      ((2*m-1)-(t.2.1+1)) (M.v t.1 t.2.1))

def outgoing : Elliptic.Outgoing Plane :=
  fun m t => M.w t.1 t.2.2 ∘L M.D t.1 (2*m)

variable {M} {n : ℕ → ℕ} {i : Label} {r s a b m K N : ℕ} {δ : ℝ}

theorem factor_hyp (h : M.H i (halfMark r)) (n : ℕ → ℕ) :
    M.factor n i r = rank (M.v i r) (M.w i r) := by simp [factor, h]

theorem factor_out (h : ¬ M.H i m) (n : ℕ → ℕ) :
    M.factor n i (2 * m) = M.D i (2 * m) * M.U i m ^ n m := by
  have he : halfMark (2*m) = m := by unfold halfMark; omega
  simp [factor, he, h]

theorem factor_in (h : ¬M.H i m) (hm : 0 < m) (n : ℕ → ℕ) :
    M.factor n i (2 * m - 1) = M.U i m ^ n m * M.D i (2 * m - 1) := by
  have he : halfMark (2*m-1) = m := by unfold halfMark; omega
  simp [factor, he, h, show (2*m-1) % 2 ≠ 0 by omega]

theorem segment_past (M : Model) (n : ℕ → ℕ) (i : Label) (h : a+b ≤ 2*m-1) :
    segment (M.factor (past m (fun j => n j)) i) a b = segment (M.factor n i) a b := by
  induction b with
  | zero => simp
  | succ b ih =>
    have hlt : halfMark (a+b) < m := by unfold halfMark; omega
    rw [segment_succ, segment_succ, ih (by omega)]
    simp [factor, past, hlt]

/-- The instants before the last intermediate mark contribute only to
the incoming vector. The remaining scalar uses the two powers at that mark. -/
theorem gap_factorization (g : WaitingTest (bands K) M.H m i r s) (n : ℕ → ℕ) :
    M.w i s (segment (M.factor n i) (r+1) (s-(r+1)) (M.v i r)) =
      M.outgoing m (i,r,s)
        (((M.U i m ^ n m) * (M.U i m ^ n m))
          (M.incoming m (i,r,s) (fun j => n j))) := by
  have hs := g.test_mark.2
  have hi := g.inside
  unfold Inside at hi
  have hlen : s - (r+1) = (2*m-1-(r+1))+1+1 := by omega
  rw [hlen, segment_succ, segment_succ,
    show r + 1 + (2*m-1-(r+1)+1) = 2*m by omega,
    show r + 1 + (2*m-1-(r+1)) = 2*m-1 by omega,
    factor_out g.mark_elliptic, factor_in g.mark_elliptic hi.1]
  dsimp only [incoming, outgoing]
  rw [segment_past M n i (by omega)]
  rfl


/-- Quantitative consequences of the finite list of limiting types. -/
structure Bounds (M : Model) (K : ℕ) (δ : ℝ) : Prop where
  pos : 0 < δ
  one : δ ≤ 1
  hyp : ∀ i r, r / 2 ∈ bands K i → M.H i (halfMark r) →
    δ ≤ ‖rank (M.v i r) (M.w i r)‖
  fixed : ∀ i r, r / 2 ∈ bands K i → ¬ M.H i (halfMark r) → Lower δ (M.D i r)
  ell : ∀ i r, r / 2 ∈ bands K i → ¬ M.H i (halfMark r) →
    ∀ n, Lower δ (M.factor n i r)
  adjacent : ∀ i r, Gap (bands K) M.H i r (r+1) →
    δ * ‖M.w i (r+1)‖ * ‖M.v i r‖ ≤ |M.w i (r+1) (M.v i r)|

def Passed (M : Model) (K : ℕ) (δ : ℝ) (n : ℕ → ℕ) : Prop :=
  ∀ m, ∀ t ∈ waitingTests K M.H m,
    Elliptic.Crosses δ M.testU M.incoming M.outgoing n m t

theorem Bounds.mono {ε : ℝ} (h : M.Bounds K δ) (hε : 0 < ε) (hle : ε ≤ δ) :
    M.Bounds K ε where
  pos := hε
  one := hle.trans h.one
  hyp i r hi hh := hle.trans (h.hyp i r hi hh)
  fixed i r hi hh := (h.fixed i r hi hh).mono hle
  ell i r hi hh n := (h.ell i r hi hh n).mono hle
  adjacent i r g :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hle (norm_nonneg _))
      (norm_nonneg _)).trans (h.adjacent i r g)

theorem Passed.mono {ε : ℝ} (h : M.Passed K δ n) (hle : ε ≤ δ) :
    M.Passed K ε n := by
  intro m t ht
  unfold Elliptic.Crosses
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hle (norm_nonneg _))
    (norm_nonneg _)).trans (h m t ht)

/-- Chronological scalar bound for a genuine elliptic gap. -/
theorem Bounds.nonadjacent (h : M.Bounds K δ) (hp : M.Passed K δ n)
    (g : WaitingTest (bands K) M.H m i r s) :
    δ^(s-r) * ‖M.w i s‖ * ‖M.v i r‖ ≤
      |M.w i s (segment (M.factor n i) (r+1) (s-(r+1)) (M.v i r))| := by
  have hs := g.test_mark.2
  have hi := g.inside
  unfold Inside at hi
  have hδ := h.pos.le
  have hd₁ := h.fixed i (2*m-1) (g.covered _ (by omega) (by omega))
    (g.between _ (by omega) (by omega))
  have hd₂ := h.fixed i (2*m) (g.covered _ (by omega) (by omega))
    (g.between _ (by omega) (by omega))
  have he : Lower (δ^(2*m-1-(r+1)))
      (segment (M.factor n i) (r+1) (2*m-1-(r+1))) :=
    lower_segment hδ fun t hl hu =>
      h.ell i t (g.covered _ (by omega) (by omega))
        (g.between _ (by omega) (by omega)) n
  have hw : δ * ‖M.w i s‖ ≤ ‖M.outgoing m (i,r,s)‖ := hd₂.comp hδ _
  have hv : δ * (δ^(2*m-1-(r+1)) * ‖M.v i r‖) ≤
      ‖M.incoming m (i,r,s) (fun j => n j)‖ := by
    dsimp only [incoming]
    rw [segment_past M n i (by omega)]
    exact (mul_le_mul_of_nonneg_left (he.apply (pow_nonneg hδ _) _) hδ).trans (hd₁.apply hδ _)
  rw [gap_factorization g]
  calc
    _ = δ * (δ * ‖M.w i s‖) * (δ * (δ^(2*m-1-(r+1)) * ‖M.v i r‖)) := by
      rw [show s-r = 2*m-1-(r+1)+3 by omega, pow_add]
      ring
    _ ≤ _ := (mul_le_mul (mul_le_mul_of_nonneg_left hw hδ) hv
      (by positivity) (by positivity)).trans
      (hp m (i,r,s) (mem_waitingTests.mpr g))

theorem Bounds.gap_lower (h : M.Bounds K δ) (hp : M.Passed K δ n)
    (g : Gap (bands K) M.H i r s) :
    δ^(s-r) * ‖M.w i s‖ * ‖M.v i r‖ ≤
      |M.w i s (segment (M.factor n i) (r+1) (s-(r+1)) (M.v i r))| := by
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt g.lt) with rfl | hlt
  · simpa using h.adjacent i r g
  · exact h.nonadjacent hp (g.test_of_nonadjacent hlt)

/-- Every chronological subproduct, including one whose last factor is
elliptic, admits a lower bound depending only on its length. -/
theorem Bounds.segment_lower (h : M.Bounds K δ) (hp : M.Passed K δ n)
    (hcov : ∀ j, a ≤ j → j < a+b → j/2 ∈ bands K i) :
    δ^(2*b) ≤ ‖segment (M.factor n i) a b‖ := by
  have hδ := h.pos.le
  induction b using Nat.strong_induction_on with
  | ind b ih =>
    cases b with
    | zero => simp
    | succ b =>
      rw [segment_succ]
      have hlast := hcov (a+b) (by omega) (by omega)
      by_cases hh : M.H i (halfMark (a+b))
      · rw [factor_hyp hh]
        have hR := h.hyp _ _ hlast hh
        let S := (Ico a (a+b)).filter (fun j => M.H i (halfMark j))
        by_cases hS : S.Nonempty
        · let j := S.max' hS
          obtain ⟨hja,hjh⟩ := mem_filter.mp (max'_mem S hS)
          have hj : a ≤ j ∧ j < a+b := mem_Ico.mp hja
          have hg : Gap (bands K) M.H i j (a+b) := by
            refine ⟨hj.2, fun t ht ht' => hcov t (by omega) (by omega), hjh, hh, ?_⟩
            intro t ht ht' htH
            exact (not_le_of_gt ht) (le_max' S t
              (mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega, ht'⟩, htH⟩))
          have hprefix := ih (j-a+1) (by omega) (fun t ht hu => hcov t ht (by omega))
          have hr := h.gap_lower hp hg
          have heq : segment (M.factor n i) a b =
              segment (M.factor n i) (j+1) (a+b-(j+1)) *
              segment (M.factor n i) a (j-a+1) := by
            have ha : a + (j-a+1) = j+1 := by omega
            have hb : j-a+1 + (a+b-(j+1)) = b := by omega
            simpa only [ha,hb] using
              (segment_add (M.factor n i) a (j-a+1) (a+b-(j+1)))
          rw [heq]
          calc
            _ ≤ δ^(a+b-j+1+2*(j-a+1)) := pow_le_pow_of_le_one hδ h.one (by omega)
            _ = δ^(a+b-j) * δ * δ^(2*(j-a+1)) := by rw [pow_add, pow_succ]
            _ ≤ δ^(a+b-j) * ‖rank (M.v i (a+b)) (M.w i (a+b))‖ *
                ‖segment (M.factor n i) a (j-a+1)‖ :=
              mul_le_mul (mul_le_mul_of_nonneg_left hR (by positivity)) hprefix
                (by positivity) (by positivity)
            _ ≤ _ := by
              rw [segment_succ, show a + (j-a) = j by omega, factor_hyp hjh, rank_right]
              exact rank_lower hr _
        · have hInv : Lower (δ^b) (segment (M.factor n i) a b) := by
            apply lower_segment hδ
            intro j hj hu
            exact h.ell _ _ (hcov j hj (by omega)) (fun he =>
              hS ⟨j, mem_filter.mpr ⟨mem_Ico.mpr ⟨hj,hu⟩,he⟩⟩) n
          calc
            _ ≤ δ^(b+1) := pow_le_pow_of_le_one hδ h.one (by omega)
            _ = δ^b * δ := pow_succ _ _
            _ ≤ _ := (mul_le_mul_of_nonneg_left hR (by positivity)).trans
              (hInv.right (by positivity) _)
      · have hprev := ih b (by omega) (fun t ht hu => hcov t ht (by omega))
        calc
          _ ≤ δ^(2*b+1) := pow_le_pow_of_le_one hδ h.one (by omega)
          _ = δ * δ^(2*b) := pow_succ' _ _
          _ ≤ _ := (mul_le_mul_of_nonneg_left hprev hδ).trans
            ((h.ell _ _ hlast hh n).left hδ _)

/-- Only a finite family of fixed cut matrices, rank-one factors and marked
periods is needed. The adjacent condition concerns two hyperbolic halves with
no intervening elliptic half-stay. -/
structure FiniteTypes (M : Model) (K : ℕ) : Prop where
  elliptic : ∃ S : Finset Op, (∀ A ∈ S, Elliptic.Hyp A) ∧
    (∀ A ∈ S, ∀ q : ℚ, Elliptic.tr A ≠ 2 * Real.cos (Real.pi * q)) ∧
    ∀ i r, r / 2 ∈ bands K i → ¬M.H i (halfMark r) → M.U i (halfMark r) ∈ S
  fixed : ∃ S : Finset Op, (∀ A ∈ S, IsUnit A) ∧
    ∀ i r, r / 2 ∈ bands K i → ¬M.H i (halfMark r) → M.D i r ∈ S
  hyperbolic : ∃ S : Finset (Plane × Row), (∀ p ∈ S, p.1 ≠ 0 ∧ p.2 ≠ 0) ∧
    ∀ i r, r / 2 ∈ bands K i → M.H i (halfMark r) → (M.v i r, M.w i r) ∈ S
  adjacent : ∀ i r, Gap (bands K) M.H i r (r+1) → M.w i (r+1) (M.v i r) ≠ 0

private theorem uniform_pos {α : Type*} (S : Finset α) (f : α → ℝ)
    (h : ∀ p ∈ S, 0 < f p) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ p ∈ S, δ ≤ f p := by
  by_cases hs : S.Nonempty
  · obtain ⟨u,hu,hmin⟩ := S.exists_min_image f hs
    exact ⟨min 1 (f u), lt_min one_pos (h u hu), min_le_left ..,
      fun p hp => (min_le_right ..).trans (hmin p hp)⟩
  · exact ⟨1, one_pos, le_rfl, fun p hp => (hs ⟨p,hp⟩).elim⟩

private theorem fixed_lower (S : Finset Op) (hu : ∀ A ∈ S, IsUnit A) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ A ∈ S, Lower δ A := by
  let B (A : Op) := if h : IsUnit A then (↑h.unit⁻¹ : Op) else 0
  obtain ⟨d,hd,hd',hl⟩ := uniform_pos S (fun A => (1+‖B A‖)⁻¹) (fun A _ => by positivity)
  refine ⟨d,hd,hd',fun A ha => ?_⟩
  have h := hu A ha
  refine ⟨B A, ?_, ?_, ?_⟩
  · simpa only [B, dite_eq_left h] using h.mul_val_inv
  · simpa only [B, dite_eq_left h] using h.val_inv_mul
  · calc
      _ ≤ d * (1+‖B A‖) := mul_le_mul_of_nonneg_left (by linarith) hd.le
      _ ≤ (1+‖B A‖)⁻¹ * (1+‖B A‖) := mul_le_mul_of_nonneg_right (hl A ha) (by positivity)
      _ = 1 := inv_mul_cancel₀ (by positivity)

private theorem powers_lower (S : Finset Op) (hu : ∀ A ∈ S, Elliptic.Hyp A) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ A ∈ S, ∀ k : ℕ, Lower δ (A^k) := by
  obtain ⟨d,hd,hd',hl⟩ := uniform_pos S (fun A => (1+‖Elliptic.J A‖)⁻¹)
    (fun A _ => by positivity)
  refine ⟨d,hd,hd',fun A ha k => ?_⟩
  have h := hu A ha
  have hE : Module.finrank ℝ Plane = 2 := finrank_euclideanSpace_fin
  refine ⟨Elliptic.backward A ^ k, pow_mul_pow_eq_one k (h.mul_backward hE),
    pow_mul_pow_eq_one k (h.backward_mul hE), ?_⟩
  exact (mul_le_mul (hl A ha) (h.norm_backward_pow_le hE k)
    (norm_nonneg _) (by positivity)).trans (inv_mul_cancel₀ (by positivity)).le

private theorem hyper_lower (S : Finset (Plane × Row))
    (hu : ∀ p ∈ S, p.1 ≠ 0 ∧ p.2 ≠ 0) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ (∀ p ∈ S, δ ≤ ‖rank p.1 p.2‖) ∧
      ∀ p ∈ S, ∀ q ∈ S, q.2 p.1 ≠ 0 → δ * ‖q.2‖ * ‖p.1‖ ≤ |q.2 p.1| := by
  let T := (S ×ˢ S).filter (fun p => p.2.2 p.1.1 ≠ 0)
  let f := fun p : (Plane × Row) × (Plane × Row) =>
    |p.2.2 p.1.1| / (‖p.2.2‖ * ‖p.1.1‖)
  have hpos : ∀ p ∈ T, 0 < f p := by
    intro p hp
    obtain ⟨hmem,hne⟩ := mem_filter.mp hp
    obtain ⟨h₁,h₂⟩ := mem_product.mp hmem
    exact div_pos (abs_pos.mpr hne) (mul_pos
      (norm_pos_iff.mpr (hu _ h₂).2) (norm_pos_iff.mpr (hu _ h₁).1))
  obtain ⟨a,ha,ha',hl⟩ := uniform_pos T f hpos
  have hr : ∀ p ∈ S, 0 < ‖rank p.1 p.2‖ := by
    intro p hp
    rw [norm_rank]
    exact mul_pos (norm_pos_iff.mpr (hu _ hp).2) (norm_pos_iff.mpr (hu _ hp).1)
  obtain ⟨b,hb,_,hk⟩ := uniform_pos S (fun p => ‖rank p.1 p.2‖) hr
  refine ⟨min a b, lt_min ha hb, (min_le_left ..).trans ha',
    fun p hp => (min_le_right ..).trans (hk p hp), ?_⟩
  intro p hp q hq hne
  rw [mul_assoc]
  apply (le_div_iff₀ (mul_pos (norm_pos_iff.mpr (hu q hq).2)
    (norm_pos_iff.mpr (hu p hp).1))).mp
  exact (min_le_left ..).trans (hl (p,q) (mem_filter.mpr ⟨mem_product.mpr ⟨hp,hq⟩, hne⟩))

theorem FiniteTypes.bounds (h : M.FiniteTypes K) :
    ∃ δ : ℝ, M.Bounds K δ := by
  obtain ⟨S,hS,_,hs⟩ := h.elliptic
  obtain ⟨T,hT,ht⟩ := h.fixed
  obtain ⟨R,hR,hr⟩ := h.hyperbolic
  obtain ⟨u,hu,hu',huL⟩ := powers_lower S hS
  obtain ⟨d,hd,_,hdL⟩ := fixed_lower T hT
  obtain ⟨r,hrp,hro,hrL,hadj⟩ := hyper_lower R hR
  refine ⟨min r (d*u), lt_min hrp (mul_pos hd hu), (min_le_left ..).trans hro, ?_, ?_, ?_, ?_⟩
  · intro i j hi hh
    have he := hrL (M.v i j, M.w i j) (hr i j hi hh)
    exact (min_le_left r (d*u)).trans he
  · intro i j hi hh
    exact (hdL _ (ht i j hi hh)).mono ((min_le_right ..).trans (mul_le_of_le_one_right hd.le hu'))
  · intro i j hi hh n
    have hy := hdL _ (ht i j hi hh)
    have hx := huL _ (hs i j hi hh) (n (halfMark j))
    simp only [factor, ite_eq_right hh]
    split
    · exact (hy.mul hx hd.le hu.le).mono (min_le_right ..)
    · exact (hx.mul hy hu.le hd.le).mono (by rw [mul_comm]; exact min_le_right ..)
  · intro i j g
    have h₁ := hr i j (g.covered _ le_rfl g.lt.le) g.left
    have h₂ := hr i (j+1) (g.covered _ g.lt.le le_rfl) g.right
    have hh := hadj (M.v i j, M.w i j) h₁ (M.v i (j+1), M.w i (j+1)) h₂ (h.adjacent i j g)
    exact (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (min_le_left r (d*u)) (norm_nonneg (M.w i (j+1))))
      (norm_nonneg (M.v i j))).trans hh

theorem FiniteTypes.choose [Kirchhoff.Cascade.Growth] (h : M.FiniteTypes K) :
    ∃ δ : ℝ, M.Bounds K δ ∧ ∀ J : ℕ, ∃ n : ℕ → ℕ,
      (∀ m, n m ∈ Icc (Waiting.base J m) (Waiting.base J m + 2 * (2 * K + 1))) ∧
      M.Passed K δ n := by
  obtain ⟨S,hS,hq,hs⟩ := h.elliptic
  obtain ⟨d,hd⟩ := h.bounds
  obtain ⟨c,hc,hpass⟩ := Elliptic.simultaneous K finrank_euclideanSpace_fin S hS hq
  have hmem : ∀ m, ∀ t ∈ waitingTests K M.H m, M.testU m t ∈ S := by
    intro m t ht
    have htest := mem_waitingTests.mp ht
    have hm := htest.both_halves.2.2
    have he : halfMark (2*m) = m := by unfold halfMark; omega
    have hc₁ : (2*m)/2 ∈ bands K t.1 := by simpa using hm
    simpa only [he, testU] using
      hs t.1 (2*m) hc₁ (by rw [he]; exact htest.mark_elliptic)
  refine ⟨min d c, hd.mono (lt_min hd.pos hc) (min_le_left ..), ?_⟩
  intro J
  obtain ⟨n,hn,hall,_⟩ := hpass M.H M.testU hmem M.incoming M.outgoing J
  exact ⟨n,hn, Passed.mono (δ := c) hall (min_le_right ..)⟩

private theorem upper_fin {α : Type*} (S : Finset α) (f : α → ℝ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ a ∈ S, f a ≤ C := by
  by_cases hs : S.Nonempty
  · obtain ⟨a,_,ha⟩ := S.exists_max_image f hs
    exact ⟨max 1 (f a), le_max_left .., fun b hb => (ha b hb).trans (le_max_right ..)⟩
  · exact ⟨1, le_rfl, fun b hb => (hs ⟨b,hb⟩).elim⟩

theorem FiniteTypes.factor_upper (h : M.FiniteTypes K) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ i r, r / 2 ∈ bands K i → ∀ n, ‖M.factor n i r‖ ≤ C := by
  obtain ⟨S,hS,_,hs⟩ := h.elliptic
  obtain ⟨T,_,ht⟩ := h.fixed
  obtain ⟨R,_,hr⟩ := h.hyperbolic
  obtain ⟨a,ha,h₁⟩ := upper_fin S (fun U => 1 + ‖Elliptic.J U‖)
  obtain ⟨b,hb,h₂⟩ := upper_fin T (fun U => ‖U‖)
  obtain ⟨c,hc,h₃⟩ := upper_fin R (fun p => ‖rank p.1 p.2‖)
  refine ⟨max (a*b) c, hc.trans (le_max_right ..), fun i j hi n => ?_⟩
  by_cases hj : M.H i (halfMark j)
  · rw [factor_hyp hj]
    have hq := h₃ (M.v i j, M.w i j) (hr i j hi hj)
    exact hq.trans (le_max_right ..)
  · have hm := hs i j hi hj
    have hu := ((hS _ hm).norm_pow_le finrank_euclideanSpace_fin (n (halfMark j))).trans (h₁ _ hm)
    have hd := h₂ _ (ht i j hi hj)
    apply le_trans _ (le_max_left ..)
    simp only [factor, ite_eq_right hj]
    split
    · rw [mul_comm a b]
      exact (norm_mul_le ..).trans (mul_le_mul hd hu (norm_nonneg _) (zero_le_one.trans hb))
    · exact (norm_mul_le ..).trans (mul_le_mul hu hd (norm_nonneg _) (zero_le_one.trans ha))

/-- Length in half-stays, uniform over both labels and the truncation. -/
def width (K : ℕ) := 2 * (4 * K + 3)

theorem FiniteTypes.segment_upper (h : M.FiniteTypes K) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ i a b, b ≤ width K →
      (∀ j, a ≤ j → j < a+b → j/2 ∈ bands K i) →
      ∀ n, ‖segment (M.factor n i) a b‖ ≤ B := by
  obtain ⟨C,hC,hm⟩ := h.factor_upper
  refine ⟨C ^ width K, one_le_pow₀ hC, ?_⟩
  intro i a b hb hcov n
  apply le_trans _ (pow_le_pow_right₀ hC hb)
  induction b with
  | zero => simp
  | succ b ih =>
    rw [segment_succ, pow_succ']
    exact (norm_mul_le ..).trans (mul_le_mul
      (hm _ _ (hcov _ (by omega) (by omega)) n)
      (ih (by omega) (fun j hj hj' => hcov j hj (by omega))) (norm_nonneg _)
      (zero_le_one.trans hC))

/-- First chronological half-stay. -/
def first (K : ℕ) (i : Label) : BandSide → ℕ
  | .past => 2 * (4 * (i.1 - K))
  | .future => 2 * (removeEdge i + 1)

/-- Number of retained half-stays, including those at either end. -/
def size (K N : ℕ) (i : Label) : BandSide → ℕ
  | .past => 2 * (pastBand K i).card
  | .future => 2 * (futureBand K N i).card

theorem size_le (K N : ℕ) (i : Label) (d : BandSide) : size K N i d ≤ width K := by
  have := past_card_le K i
  have := future_card_le K N i
  cases d <;> simp only [size,width] <;> omega

theorem size_eq (K N : ℕ) (i : Label) (d : BandSide) :
    size K N i d = 2 * (travelBand K N i d).length := by
  cases d <;> simp [size, travelBand, chronologicalBand]

theorem covered (i : Label) (K N : ℕ) (d : BandSide) {j : ℕ}
    (hl : first K i d ≤ j) (hu : j < first K i d + size K N i d) :
    j / 2 ∈ bands K i := by
  cases d with
  | past =>
    apply mem_union_left
    simp only [first, size, past_card] at hl hu
    rw [pastBand, mem_Ico]
    omega
  | future =>
    apply mem_union_right
    simp only [first, size, future_card] at hl hu
    rw [futureBand, mem_Ico]
    omega

/-- Chronological travel in the past, reversed travel in the future. -/
def orientBand (d : BandSide) (P : Op) : Op :=
  match d with
  | .past => P
  | .future => adjugate P

theorem norm_orientBand (d : BandSide) (P : Op) : ‖orientBand d P‖ = ‖P‖ := by
  cases d with
  | past => rfl
  | future => exact norm_adjugate P

theorem norm_orientBand_sub (d : BandSide) (P Q : Op) :
    ‖orientBand d P - orientBand d Q‖ = ‖P - Q‖ := by
  cases d with
  | past => rfl
  | future => exact norm_adjugate_sub P Q

def travel (A : ℕ → Op) (K N : ℕ) (i : Label) (d : BandSide) : Op :=
  orientBand d (segment A (first K i d) (size K N i d))

theorem Bounds.travel_lower (h : M.Bounds K δ) (hp : M.Passed K δ n)
    (N : ℕ) (i : Label) (d : BandSide) :
    δ ^ (2 * width K) ≤ ‖travel (M.factor n i) K N i d‖ := by
  rw [travel, norm_orientBand]
  exact (pow_le_pow_of_le_one h.pos.le h.one (Nat.mul_le_mul_left 2 (size_le K N i d))).trans
    (h.segment_lower hp (fun _ => covered i K N d))


/-- Uniform convergence of the signed normalized physical half-transfers,
with no dependence on an upper bound for the number of waits. -/
def Approximates (M : Model) (K : ℕ) (A : Label → ℕ → ℕ → Op) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ L : ℕ, ∀ n : ℕ → ℕ, (∀ m, L ≤ n m) →
    ∀ i r, r / 2 ∈ bands K i → ‖A i r (n (halfMark r)) - M.factor n i r‖ < ε

/-- The distinguished vector belongs to the incoming image in a past band
or to the outgoing kernel in a future band, both in chronological coordinates. -/
def Inner (M : Model) (i : Label) (d : BandSide) (e : Plane) : Prop :=
  match d with
  | .past =>
    M.H i (introEdge i) ∧
      e ∈ LinearMap.range
        (rank (M.v i (2*introEdge i-1)) (M.w i (2*introEdge i-1))).toLinearMap
  | .future =>
    M.H i (removeEdge i+1) ∧
      rank (M.v i (2*(removeEdge i+1))) (M.w i (2*(removeEdge i+1))) e = 0


private theorem defect_zero {P : Op} {e : Plane} (he : ‖e‖ = 1)
    (h : ∀ x, orient.areaForm e (P x) = 0) : defect P e = 0 := by
  have hne : e ≠ 0 := norm_pos_iff.mp (by rw [he]; exact one_pos)
  apply ContinuousLinearMap.ext
  intro x
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp (mem_span_of_area_zero hne (h x))
  rw [defect_apply, ← hc, real_inner_smul_right, real_inner_self_eq_norm_sq, he]
  simp

theorem Inner.travel_defect {d : BandSide} {e : Plane} (hi : M.Inner i d e)
    (he : ‖e‖ = 1) (hn : size K N i d ≠ 0) (n : ℕ → ℕ) :
    defect (travel (M.factor n i) K N i d) e = 0 := by
  apply defect_zero he
  intro x
  cases d with
  | past =>
    obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero hn
    have hs : first K i .past + k = 2 * introEdge i - 1 := by
      rw [size, past_card] at hk
      rw [first]
      omega
    have hm : halfMark (2 * introEdge i - 1) = introEdge i := by unfold halfMark; omega
    obtain ⟨hh,hspan⟩ := hi
    obtain ⟨u,hu⟩ := hspan
    rw [travel, orientBand, hk, segment_succ, hs, factor_hyp (by rw [hm]; exact hh)]
    rw [← hu]
    let z := segment (M.factor n i) (first K i .past) k x
    let v := M.v i (2 * introEdge i - 1)
    let w := M.w i (2 * introEdge i - 1)
    change orient.areaForm (w u • v) (w z • v) = 0
    simp [map_smul, Orientation.areaForm_apply_self]
  | future =>
    obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero hn
    have hm : halfMark (first K i .future) = removeEdge i + 1 := by
      rw [first, halfMark]
      omega
    obtain ⟨hh,hker⟩ := hi
    rw [travel, orientBand, hk, orient.areaForm_swap, area_adjugate, segment_succ_left,
      factor_hyp (by rw [hm]; exact hh)]
    rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, first, hker, map_zero,
      map_zero, neg_zero]

def physical (A : Label → ℕ → ℕ → Op) (n : ℕ → ℕ) (i : Label) (r : ℕ) :=
  A i r (n (halfMark r))

private theorem small_error (B : ℝ) (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ τ : ℝ, 0 < τ ∧ B * (Real.exp (B * (k * τ)) - 1) < ε := by
  have hc : Continuous (fun τ : ℝ => B * (Real.exp (B * (k * τ)) - 1)) := by fun_prop
  have ht : Tendsto (fun τ : ℝ => B * (Real.exp (B * (k * τ)) - 1)) (𝓝[>] 0) (𝓝 0) := by
    simpa using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  have hp : ∀ᶠ τ : ℝ in 𝓝[>] 0, 0 < τ := self_mem_nhdsWithin
  exact (hp.and (ht.eventually_lt_const hε)).exists

variable {A : Label → ℕ → ℕ → Op}

theorem Approximates.subproducts (ha : M.Approximates K A) (h : M.FiniteTypes K)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ L : ℕ, ∀ n : ℕ → ℕ, (∀ m, L ≤ n m) →
      ∀ i a b, b ≤ width K → (∀ j, a ≤ j → j < a+b → j/2 ∈ bands K i) →
      ‖segment (physical A n i) a b - segment (M.factor n i) a b‖ < ε := by
  obtain ⟨B,hB,hupper⟩ := h.segment_upper
  obtain ⟨τ,hτ,hsmall⟩ := small_error B (width K) hε
  obtain ⟨L,hL⟩ := ha τ hτ
  refine ⟨L, fun n hn i a b hb hcov => ?_⟩
  apply lt_of_le_of_lt _ hsmall
  apply Products.perturbation_le (zero_le_one.trans hB)
  · intro j k hj hk
    exact hupper i j k (by omega) (fun t ht ht' => hcov t (by omega) (by omega)) n
  · calc
      _ ≤ ∑ _j ∈ range b, τ := by
        refine sum_le_sum fun j hj => ?_
        have := mem_range.mp hj
        exact (hL n hn i _ (hcov _ (by omega) (by omega))).le
      _ = b * τ := by rw [sum_const, card_range, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hb) hτ.le

/-- The discrepancy bound holds for both chronological and reversed products,
including the empty product. -/
theorem Approximates.travel_error (ha : M.Approximates K A) (h : M.FiniteTypes K)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ L : ℕ, ∀ n : ℕ → ℕ, (∀ m, L ≤ n m) → ∀ (N : ℕ) (i : Label) (d : BandSide),
      ‖travel (physical A n i) K N i d - travel (M.factor n i) K N i d‖ < ε := by
  obtain ⟨L,hL⟩ := ha.subproducts h hε
  refine ⟨L, fun n hn N i d => ?_⟩
  rw [travel, travel, norm_orientBand_sub]
  exact hL n hn i _ _ (size_le K N i d) (fun _ => covered i K N d)

/-- At every sufficiently long wait, the complete band has a uniform
lower bound and arbitrarily small angular defect at its selected endpoint. -/
theorem Approximates.travel_estimate (ha : M.Approximates K A) (h : M.FiniteTypes K)
    (hb : M.Bounds K δ) {ε : ℝ} (hε : 0 < ε) :
    ∃ L : ℕ, ∀ n : ℕ → ℕ, (∀ m, L ≤ n m) → M.Passed K δ n →
      ∀ (N : ℕ) (i : Label) (d : BandSide),
        δ^(2 * width K) / 2 ≤ ‖travel (physical A n i) K N i d‖ ∧
        (size K N i d ≠ 0 → ∀ e, ‖e‖ = 1 → M.Inner i d e →
          ‖defect (travel (physical A n i) K N i d) e‖ < ε) := by
  have hpos := hb.pos
  obtain ⟨L,hL⟩ := ha.travel_error h (lt_min hε (show 0 < δ^(2 * width K) / 2 by positivity))
  refine ⟨L, fun n hn hp N i d => ?_⟩
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp (hL n hn N i d)
  constructor
  · have hm := hb.travel_lower hp N i d
    have hd := norm_sub_norm_le (travel (M.factor n i) K N i d) (travel (physical A n i) K N i d)
    rw [norm_sub_rev] at hd
    linarith
  · intro hs e he hi
    have hz := norm_defect (travel (physical A n i) K N i d - travel (M.factor n i) K N i d) he
    rw [defect_sub, hi.travel_defect he hs n, sub_zero] at hz
    exact hz.trans_lt h₁

/-- The signed divisor is used only to compute limits of hyperbolic powers. -/
def powers (b : Label → ℕ → ℝ) (n : ℕ → ℕ) (i : Label) (j : ℕ) :=
  b i j ^ n (halfMark j)

def signed (b : Label → ℕ → ℝ) (A : Label → ℕ → ℕ → Op) (i : Label) (j k : ℕ) :=
  (b i j)⁻¹ ^ k • A i j k

/-- Physical divisor product. The sign has been removed. -/
def cost (b : Label → ℕ → ℝ) (n : ℕ → ℕ) (K N : ℕ) (i : Label) (d : BandSide) :=
  |divisor (powers b n i) (first K i d) (size K N i d)|

variable (b₀ : Label → ℕ → ℝ)

theorem cost_ge_one (hb : ∀ i r, r/2 ∈ bands K i → 1 ≤ |b₀ i r|)
    (n : ℕ → ℕ) (N : ℕ) (i : Label) (d : BandSide) :
    1 ≤ cost b₀ n K N i d := by
  rw [cost, divisor, Finset.abs_prod]
  apply Finset.one_le_prod₀
  intro j hj
  have hj' := mem_range.mp hj
  rw [powers, abs_pow]
  exact one_le_pow₀ (hb i _ (covered i K N d (by omega) (by omega)))

theorem scaled_signed (A : Label → ℕ → ℕ → Op) (n : ℕ → ℕ) (i : Label) :
    physical (signed b₀ A) n i = scaled (physical A n i) (powers b₀ n i) := by
  funext j
  simp [physical, signed, scaled, powers, inv_pow]

theorem travel_signed (A : Label → ℕ → ℕ → Op) (n : ℕ → ℕ) (K N : ℕ)
    (i : Label) (d : BandSide) :
    travel (physical (signed b₀ A) n i) K N i d =
      (divisor (powers b₀ n i) (first K i d) (size K N i d))⁻¹ •
      travel (physical A n i) K N i d := by
  rw [scaled_signed, travel, segment_scaled, travel]
  cases d with
  | past => rfl
  | future => exact adjugate_smul _ _

theorem norm_signed (A : Label → ℕ → ℕ → Op) (n : ℕ → ℕ) (K N : ℕ)
    (i : Label) (d : BandSide) :
    ‖travel (physical (signed b₀ A) n i) K N i d‖ =
      ‖(cost b₀ n K N i d)⁻¹ • travel (physical A n i) K N i d‖ := by
  rw [travel_signed, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_inv, abs_inv,
      cost, abs_abs]

theorem defect_signed (A : Label → ℕ → ℕ → Op) (n : ℕ → ℕ) (K N : ℕ)
    (i : Label) (d : BandSide) (e : Plane) :
    ‖defect (travel (physical (signed b₀ A) n i) K N i d) e‖ =
      ‖defect ((cost b₀ n K N i d)⁻¹ • travel (physical A n i) K N i d) e‖ := by
  rw [travel_signed, defect_smul, defect_smul, norm_smul, norm_smul, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_inv, abs_inv, cost, abs_abs]

/-- All choices of waits are made along the infinite itinerary. For each
accuracy the lower bound holds for every sufficiently large base parameter
and *every* truncation. -/
theorem FiniteTypes.uniform [Kirchhoff.Cascade.Growth] (h : M.FiniteTypes K) (ha : M.Approximates K (signed b₀ A))
    (hb : ∀ i r, r/2 ∈ bands K i → 1 ≤ |b₀ i r|) :
    ∃ (c : ℝ) (n : ℕ → ℕ → ℕ), 0 < c ∧ c ≤ 1 ∧
      (∀ J m, n J m ∈ Icc (Waiting.base J m) (Waiting.base J m + 2 * (2*K+1))) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ J in atTop,
      ∀ (N : ℕ) (i : Label) (d : BandSide),
        let P := travel (physical A (n J) i) K N i d
        let D := cost b₀ (n J) K N i d
        1 ≤ D ∧ c ≤ ‖D⁻¹ • P‖ ∧ (size K N i d ≠ 0 →
          ∀ e, ‖e‖ = 1 → M.Inner i d e → ‖defect (D⁻¹ • P) e‖ < ε) := by
  obtain ⟨δ,hδ,hpass⟩ := h.choose
  choose n hw hp using hpass
  have hpos := hδ.pos
  have hone : δ^(2 * width K) ≤ 1 := pow_le_one₀ hpos.le hδ.one
  refine ⟨δ^(2 * width K) / 2,n,by positivity,by linarith,hw,?_⟩
  intro ε hε
  obtain ⟨L,hL⟩ := ha.travel_estimate h hδ hε
  filter_upwards [eventually_ge_atTop L] with J hJ
  have hl : ∀ m, L ≤ n J m := by
    intro m
    have hw' := (mem_Icc.mp (hw J m)).1
    unfold Waiting.base waitBase at hw'
    have hw' := (Nat.le_add_right _ _).trans hw'
    exact hJ.trans ((Nat.le_add_right J (m/4)).trans ((Nat.le_self_pow two_ne_zero _).trans hw'))
  intro N i d
  obtain ⟨h₁,h₂⟩ := hL (n J) hl (hp J) N i d
  refine ⟨cost_ge_one b₀ hb _ _ _ _, ?_, ?_⟩
  · rwa [norm_signed b₀] at h₁
  · intro hs e he hi
    rw [← defect_signed b₀]
    exact h₂ hs e he hi

/-- Physical subproduct bounds with the fixed reference divisors. -/
theorem FiniteTypes.uniform_subproducts (h : M.FiniteTypes K)
    (ha : M.Approximates K (signed b₀ A)) :
    ∃ B : ℝ, 1 ≤ B ∧ ∃ L : ℕ, ∀ n : ℕ → ℕ, (∀ m, L ≤ n m) →
      ∀ i a b, b ≤ width K → (∀ j, a ≤ j → j < a+b → j/2 ∈ bands K i) →
      ∀ d : BandSide,
        ‖|divisor (powers b₀ n i) a b|⁻¹ •
          orientBand d (segment (physical A n i) a b)‖ ≤ B := by
  obtain ⟨C,hC,hbound⟩ := h.segment_upper
  obtain ⟨L,hL⟩ := ha.subproducts h one_pos
  refine ⟨1+C, le_add_of_nonneg_right (zero_le_one.trans hC), L, ?_⟩
  intro n hn i a b hb hcov d
  have he := hL n hn i a b hb hcov
  have hm := hbound i a b hb hcov n
  have h' := (norm_le_norm_sub_add _ _).trans (add_le_add he.le hm)
  rw [scaled_signed, segment_scaled, norm_smul, Real.norm_eq_abs, abs_inv] at h'
  rw [norm_smul, norm_orientBand, Real.norm_eq_abs, abs_inv, abs_abs]
  exact h'

def edge (A : ℕ → Op) (m : ℕ) := A (2*m+1) * A (2*m)

theorem segment_edges (A : ℕ → Op) (a b : ℕ) :
    segment A (2*a) (2*b) = orderedProduct (edge A) (List.range' a b) := by
  induction b with
  | zero => simp [orderedProduct]
  | succ b ih =>
    rw [show 2*(b+1) = 2*b+1+1 by omega, segment_succ, segment_succ, ih,
      List.range'_1_concat, ordered_append]
    simp only [orderedProduct, List.map_singleton, List.reverse_singleton,
      List.prod_singleton, edge, mul_assoc, mul_add, Nat.add_assoc]

theorem adjugate_ordered (T : ℕ → Op) (l : List ℕ) :
    adjugate (orderedProduct T l) = orderedProduct (fun m => adjugate (T m)) l.reverse := by
  induction l with
  | nil => simp [orderedProduct]
  | cons a l ih =>
    rw [List.reverse_cons, ordered_append]
    rw [show orderedProduct T (a::l) = orderedProduct T l * T a by simp [orderedProduct],
      adjugate_prod, ih]
    simp [orderedProduct]

/-- The chronological half-product coincides with the oriented product on
the exact edge list, including the one-edge future band. -/
theorem travel_eq (A : ℕ → Op) (K N : ℕ) (i : Label) (d : BandSide) :
    travel A K N i d = orderedProduct (fun m => orientBand d (edge A m)) (travelBand K N i d) := by
  cases d with
  | past => exact segment_edges A _ _
  | future =>
    rw [travel, orientBand, first, size, segment_edges, adjugate_ordered]
    rfl

theorem empty {d : BandSide} (h : size K N i d = 0) (A : ℕ → Op) (n : ℕ → ℕ) :
    travel A K N i d = 1 ∧ cost b₀ n K N i d = 1 := by
  cases d <;> simp [travel, orientBand, cost, h]

end Model

end Kirchhoff.Cascade.BandLimit
