module

public import Kirchhoff.Gevrey.JointTransferData
public import Kirchhoff.Gevrey.OrbitTaylorAligned
public import Kirchhoff.Gevrey.StationaryOrbit
public import Kirchhoff.Gevrey.JointTerminal
public import Kirchhoff.Gevrey.OrbitTaylor
public import Kirchhoff.Gevrey.ScaleTol

@[expose] public section
/-!
# Error of inserted returns

Every omitted return lies in the central third of its actual half.
-/
noncomputable section
namespace Kirchhoff.Gevrey.Joint

open Cascade Trial EdgeTypes Filter
open OrbitTaylor (read)
open Stationary (activeCost)

variable {B : Box} {K m W L J : ℕ} {p : Pattern B K} {o : Orbit p}
  {w : ℕ → ℕ} {C D δ : ℝ}

def Middle (o : Orbit p) (C : ℝ) : Prop :=
  ∀ s t : Node o.N o.w, Step s t → chart s = chart t → Aligned.Central s →
    activeCost o s t ≤ C * B.tol o.J (gen s)


theorem walk_error (P : Aligned.Plan m W L o.N w o.w)
    (ho : o.J = J) (hC : 0 ≤ C) (hc : Middle o C)
    {s t : Node L w} (h : Step s t) (k : EdgeTypes.K p.p Bool)
    (ht : Fintype.card (S k) = slotCount (edge t)) :
    ‖read o (P.embed t) k ht - read o (P.walk h 0 (Nat.zero_le _)) k ht‖ ≤
      (W:ℝ) * (C * (B.a * B.tol J (m/4))) := by
  have hu : 0 < B.tol J (m/4) := Scale.tol_pos B.ha₀ J (m/4)
  have ha := B.ha₀
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro j
  let i := profileSlot (P.embed t) (I k) ht j
  have hi : profileSlot (P.walk h 0 (Nat.zero_le _)) (I k) ht j = i :=
    Subtype.ext (IdealSlot.mode_label (P.walk h 0 (Nat.zero_le _)) (P.embed t) ht ht rfl
      ((P.walk_chart h 0 _).trans (P.chart_embed t).symm) j)
  change ‖o.x (P.embed t) i -
    o.x (P.walk h 0 (Nat.zero_le _)) (profileSlot (P.walk h 0 (Nat.zero_le _)) (I k) ht j)‖ ≤ _
  rw [hi]
  refine le_trans (P.inserted_cost h (fun a => o.x a i) (C * (B.a * B.tol J (m/4))) ?_)
    (mul_le_mul_of_nonneg_right (by exact_mod_cast P.gap_le h) (by positivity))
  intro hg a b hab he hca hcb hmid _
  have hgen : gen a = gen s := congrArg (fun e : ℕ => e / 4) (he.trans h.1.symm)
  have hia : i.val ∈ activeAt (edge a) := by
    rw [he]
    exact profileSlot_active (s := P.embed t) (I k) ht j
  have htol : B.tol J (gen s) ≤ B.a * B.tol J (m/4) := by
    simpa only [pow_one] using Scale.tol_band B.ha J (P.gap_info h hg).2.2.2.2.2
  have H := hc a b hab (hca.trans hcb.symm) hmid
  rw [ho,hgen] at H
  exact (Stationary.activeCost_bound o a b i hia).trans
    (H.trans (mul_le_mul_of_nonneg_left htol hC))


private theorem combine {E : Type*} [NormedAddCommGroup E] {a a' b b' v : E} {e f : ℝ}
    (ha : ‖a - a'‖ ≤ e) (hb : ‖b - b'‖ ≤ e) (hu : ‖a' - b' - v‖ ≤ f) :
    ‖a - b - v‖ ≤ 2 * e + f := by
  rw [show a - b - v = (a - a' - (b - b')) + (a' - b' - v) by abel]
  exact (norm_add_le ..).trans (add_le_add
    ((norm_sub_le ..).trans ((add_le_add ha hb).trans_eq (two_mul e).symm)) hu)

set_option maxHeartbeats 650000 in
theorem step_defect (z : Joint p) (hC : 0 ≤ C) (hx : Middle z.x C) (hy : Middle z.y C)
    {n : ℕ} {A : ℝ} (ha : OrbitTaylor.Control p A δ n z.J)
    (hw : ∀ j, 3 * n ≤ z.w j) (hD : z.Bound D) :
    ActiveInverse.StepDefect I (kind_card p.p p.tag) p.jac (z.left - z.right)
      (2 * (Causal.budget K:ℝ) * C * B.a * B.tol z.J (z.m/4) + δ * D) := by
  intro e i j hij
  have h : Step (Wiring.node z.w e i) (Wiring.node z.w e j) := Active.step_node hij
  have ht := (z.local_control ha hw hD h).step
  rw [Wiring.time_node] at ht
  have hu := walk_error (o := z.x) z.P z.hx hC hx h (kind p.p p.tag e)
    (kind_card p.p p.tag e)
  have hv := walk_error (o := z.y) z.Q z.hy hC hy h (kind p.p p.tag e)
    (kind_card p.p p.tag e)
  unfold left right
  rw [OrbitTaylor.physical_pull_diff (o := z.x) (o' := z.y) z.P z.Q e j,
    OrbitTaylor.physical_pull_diff (o := z.x) (o' := z.y) z.P z.Q e i]
  exact (combine hu hv ht).trans_eq (by ring)


/-- The row error and the artificial endpoint use the same tolerance. -/
theorem eventually_defects (p : Pattern B K) (hd : 0 < δ) :
    ∃ M : ℝ, 0 < M ∧ ∀ᶠ z in large p, ∀ D : ℝ, z.Bound D →
      ActiveInverse.StepDefect I (kind_card p.p p.tag) p.jac (z.left - z.right)
        (M * B.tol z.J (z.m/4) + δ*D) ∧
      ∀ s, Aligned.Final s → ‖z.left s (Active.core s) - z.right s (Active.core s)‖ ≤
        M * B.tol z.J (z.m/4) + δ*D := by
  have hC := (Stationary.stationarity p).2.2
  have ht := OrbitTaylor.eventually_control p
  obtain ⟨A,hA,hf⟩ := eventually_final p hC ht hd
  obtain ⟨C,hc,hx⟩ := hC
  obtain ⟨_,_,hg⟩ := ht
  obtain ⟨n,_,hn⟩ := hg _ hd
  let H := 2 * (Causal.budget K:ℝ) * C * B.a
  refine ⟨max H A,hA.trans_le (le_max_right ..),?_⟩
  filter_upwards [hf,(tendsto_x p).eventually hx,(tendsto_y p).eventually hx,
    (tendsto_J p).eventually hn,eventually_wait p n] with z hz h₁ h₂ h₃ h₄ D hD
  have htol : 0 ≤ B.tol z.J (z.m/4) := (Scale.tol_pos B.ha₀ _ _).le
  constructor
  · intro e i j h
    exact (z.step_defect hc h₁ h₂ h₃ h₄ hD e i j h).trans
      (add_le_add (mul_le_mul_of_nonneg_right (le_max_left H A) htol) le_rfl)
  · intro s hs
    exact (hz D hD s hs).trans
      (add_le_add (mul_le_mul_of_nonneg_right (le_max_right H A) htol) le_rfl)

#print axioms eventually_defects

end Kirchhoff.Gevrey.Joint
