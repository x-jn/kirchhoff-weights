module

public import Kirchhoff.Slow.Tail
public import Kirchhoff.Slow.MatchingSchedule
public import Kirchhoff.Dynamics.Planar

@[expose] public section

/-!
# Tail convergence for the two concrete word schedules

On the issuing side the translation is by a whole low stay. On the
receiving side it is by both quarter stays, measured from the end
of the finite switch schedule. Both shifts are in elementary hits.
The strict planar tests imply convergence of the translated origins in
the local frames, even when the frames differ from node to node.
-/

noncomputable section

open Set Filter
open scoped Topology ContDiff

namespace Kirchhoff.Slow.Estimate.Route

open Kirchhoff.Itinerary Kirchhoff.Certificate Kirchhoff.Certificate.Symbolic
open Pendulum Schedule Matching

section Locality

variable {ι : Type*} {l : Filter ι} {ρ : ι → ℤ}
  {G : SectionMap} {a b : ℤ → Point} {c e : ℤ → Node}

/-- Directed edges select the two frames of a fast return. -/
def edges (c : ℤ → Node) (i : ℤ) := (c i,c (i+1))

def framed (c : ℤ → Node) (a : ℤ → Point) (i : ℤ) := coords (c i) (a i)

theorem edges_agree (hag : ∀ j, ∀ᶠ n in l, c (ρ n + j) = e j) (i : ℤ) :
    ∀ᶠ n in l, edges c (ρ n + i) = edges e i := by
  filter_upwards [hag i, hag (i+1)] with n h₀ h₁
  simp only [edges, add_assoc, h₀, h₁]

set_option maxRecDepth 4096 in
/-- Pointwise agreement of the translated labels on each finite
window implies convergence in the nominal section frames. -/
theorem origin_limit (hG : Planar.Tested G) (he : Itinerary.Path e)
    (ha : SectionOrbit G c a) (hb : SectionOrbit G e b)
    (hag : ∀ j, ∀ᶠ n in l, c (ρ n + j) = e j) (i : ℤ) :
    Tendsto (fun n => framed c a (ρ n + i)) l (𝓝 (framed e b i)) := by
  obtain ⟨_,hv⟩ := hG.valid
  have hr := tendsto_pow_atTop_nhds_zero_of_lt_one (r := Table.rate)
    (by norm_num [Table.rate]) (by norm_num [Table.rate])
  have ht := (tendsto_const_nhds (x := 2 * Section.radius)).mul hr
  rw [mul_zero] at ht
  rw [Metric.tendsto_nhds]
  intro δ hδ
  obtain ⟨d,hd⟩ := (ht.eventually (gt_mem_nhds hδ)).exists
  have h : ∀ᶠ n in l, ∀ j ∈ Icc (i - (d:ℤ)) (i + d), c (ρ n + j) = e j :=
    (eventually_all_finite (finite_Icc _ _)).mpr fun j _ => hag j
  filter_upwards [h] with n hn
  rw [dist_comm, add_comm (ρ n)]
  exact (hb.locality hv he (ha.shift (ρ n)) i d
    (fun j h₁ h₂ => by rw [add_comm j]; exact (hn j ⟨h₁,h₂⟩).symm)).trans_lt hd

end Locality

section Index

variable {W : Bool → Word} {α L β H ε : ℝ} {p : List Point}

private theorem constant_index (f : ℤ → ℤ) (P : ℤ) (h0 : f 0 = 0)
    (h : ∀ k, f (k + 1) = f k + P) (k : ℤ) : f k = k * P := by
  induction k using Int.induction_on with
  | zero => simp [h0]
  | succ k ih => rw [h, ih, add_mul, one_mul]
  | pred k ih =>
    have he := h (-(k:ℤ) - 1)
    rw [sub_add_cancel, ih] at he
    rw [sub_mul, one_mul]
    omega

theorem issuer_index (W : Bool → Word) (α L β H : ℝ) (p : List Point) (ε : ℝ) (k : ℤ) :
    hitIndex W α L β H p ε issuer k = k * hits W ε past :=
  constant_index _ _ (by simp [hitIndex, wordIndex])
    (hitIndex_next W α L β H p ε issuer) k

theorem receiver_index (W : Bool → Word) (α L β H : ℝ) (p : List Point) (ε : ℝ) (k : ℤ) :
    hitIndex W α L β H p ε receiver k = k * hits W ε (future α L β H) :=
  constant_index _ _ (by simp [hitIndex, wordIndex])
    (hitIndex_next W α L β H p ε receiver) k

theorem connecting_past (W : Bool → Word) (α L β H : ℝ) (p : List Point) (ε : ℝ)
    {k : ℤ} (hk : k ≤ 0) :
    hitIndex W α L β H p ε connecting k = k * hits W ε past := by
  induction k using Int.induction_on with
  | zero => simp only [hitIndex, wordIndex, stream, wordStart_zero, start_zero, zero_mul]
  | succ _ _ => omega
  | pred k ih =>
    have he := hitIndex_next W α L β H p ε connecting (-(k:ℤ) - 1)
    rw [sub_add_cancel, ih (by omega), script, stays, ite_eq_left (by omega)] at he
    rw [sub_mul, one_mul]
    omega

theorem connecting_future (W : Bool → Word) (α L β H : ℝ) (p : List Point) (ε : ℝ)
    {k : ℤ} (hk : 0 ≤ k) :
    hitIndex W α L β H p ε connecting (1 + k) =
      hitStart W α L β H p ε 1 + k * hits W ε (future α L β H) := by
  induction k using Int.induction_on with
  | zero => rw [add_zero, zero_mul, add_zero]; rfl
  | pred _ _ => omega
  | succ k ih =>
    rw [← add_assoc, hitIndex_next, ih (by omega), script, stays, ite_eq_right (by omega),
      ite_eq_right (by omega), add_mul, one_mul, add_assoc]

theorem issuer_period (W : Bool → Word) (ε : ℝ) :
    Function.Periodic (labels (fun _ => W false)) (hits W ε past : ℤ) := by
  have hp : Function.Periodic (fun _ : ℤ => W false) (words ε past : ℤ) := fun _ => rfl
  have hs := (reads W 0 0 0 0 [] ε issuer 0).advance
  simp only [stream, wordIndex, script, zero_mul, zero_add, start_zero] at hs
  rw [← hs]
  exact periodic_labels hp

end Index


section Ends

abbrev Four := Point × Point
abbrev EdgeMap := Node × Node → Four → Four

/-- Labels in elementary time. -/
def nodes (W : Bool → Word) (α L β H : ℝ) (p : List Point) (ε : ℝ) (r : Route) :=
  labels (stream W α L β H p ε r)

/-- Both the unperturbed reference and the perturbed system use
the initial and final frames of every directed edge. -/
structure Coded (r : Route) (W : Bool → Word) (α L β H : ℝ) (p : List Point) (ε : ℝ)
    (G : SectionMap) (F : EdgeMap) (a : ℤ → Point) (S : Matching.System Point Point) : Prop
    extends Aligned r W α L β H p ε S where
  nominal : SectionOrbit G (nodes W α L β H p ε r) a
  centers : S.Centered ε (framed (nodes W α L β H p ε r) a)
    (edges (nodes W α L β H p ε r)) F

variable {W : Bool → Word} {α L β H ε : ℝ} {p : List Point}
  {S R : Matching.System Point Point} {G : SectionMap} {F : EdgeMap}
  {a b : ℤ → Point} {r : Route}

theorem Aligned.issuer_positive (h : Aligned issuer W α L β H p ε R) :
    0 < (hits W ε past : ℤ) := by
  have he := R.blocks.next 0
  rw [h.start, issuer_index, issuer_index, zero_add, zero_mul, one_mul] at he
  exact he

theorem Aligned.receiver_positive (h : Aligned receiver W α L β H p ε R) :
    0 < (hits W ε (future α L β H) : ℤ) := by
  have he := R.blocks.next 0
  rw [h.start, receiver_index, receiver_index, zero_add, zero_mul, one_mul] at he
  exact he

theorem issuer_labels (W : Bool → Word) (α L β H : ℝ) (p : List Point) (ε : ℝ)
    (hP : 0 < (hits W ε past : ℤ)) (i : ℤ) :
    ∀ᶠ n : ℤ in atBot, nodes W α L β H p ε connecting (n * hits W ε past + i) =
      nodes W α L β H p ε issuer i := by
  filter_upwards [eventually_le_atBot (min 0 (-i-1))] with n hn
  have hnn : n ≤ 0 := hn.trans (min_le_left _ _)
  have hn' : n ≤ -i-1 := hn.trans (min_le_right _ _)
  have hneg : n * hits W ε past + i < 0 := by
    have h := mul_le_mul_of_nonpos_left (show 1 ≤ (hits W ε past : ℤ) by omega) hnn
    omega
  simp only [nodes, stream, labels_left W α L β H p ε hneg]
  rw [add_comm]
  exact (issuer_period W ε).int_mul n i

theorem receiver_labels (W : Bool → Word) (α L β H : ℝ) (p : List Point) (ε : ℝ)
    (hP : 0 < (hits W ε (future α L β H) : ℤ)) (i : ℤ) :
    ∀ᶠ n : ℤ in atTop, nodes W α L β H p ε connecting
      (hitStart W α L β H p ε 1 + n * hits W ε (future α L β H) + i) =
        nodes W α L β H p ε receiver i := by
  filter_upwards [eventually_ge_atTop (max 0 (-i))] with n hn
  have hnn : 0 ≤ n := (le_max_left _ _).trans hn
  have hn' : -i ≤ n := (le_max_right _ _).trans hn
  have hpos : 0 ≤ n * hits W ε (future α L β H) + i := by
    have h := mul_le_mul_of_nonneg_left
      (show 1 ≤ (hits W ε (future α L β H) : ℤ) by omega) hnn
    omega
  simp only [nodes, stream, add_assoc, labels_right W α L β H p ε hpos]
  rw [add_comm]
  exact (periodic_hits W α L β H ε).int_mul n i


/-- Translation in the fast frame, with a common slow coordinate system. -/
def offset (c e : ℤ → Node) (a b : ℤ → Point) (ρ : ℤ → ℤ) (n i : ℤ) : Four :=
  (framed c a (ρ n + i) - framed e b i, 0)

namespace Coded

variable (hs : Coded connecting W α L β H p ε G F a S)
  (hG : Planar.Tested G)
  (hc : Connection α L β H p)

include hs hG hc

set_option maxRecDepth 4096 in
theorem issuer_tail (hr : Coded issuer W α L β H p ε G F b R)
    (x : Matching.Pair Point Point) :
    S.Tail R ε x atBot (fun n : ℤ => n * hits W ε past) id
      (offset (nodes W α L β H p ε connecting) (nodes W α L β H p ε issuer)
        a b (fun n => n * hits W ε past)) := by
  have hg := issuer_labels W α L β H p ε hr.toAligned.issuer_positive
  refine System.Tail.of_centered hs.centers hr.centers ?_ ?_
    (origin_limit hG (path_labels _) hs.nominal hr.nominal hg) (edges_agree hg)
  · intro k
    filter_upwards [eventually_le_atBot (-k)] with n hn
    rw [hs.start,hr.start, id_eq, connecting_past W α L β H p ε (by omega),
      issuer_index, add_mul]
  · intro k
    rw [hs.point,hr.point]
    exact hc.left_limit.comp (tendsto_atBot_add_const_right atBot k tendsto_id)

set_option maxRecDepth 4096 in
theorem receiver_tail (hr : Coded receiver W α L β H p ε G F b R)
    (x : Matching.Pair Point Point) :
    S.Tail R ε x atTop
      (fun n : ℤ => hitStart W α L β H p ε 1 + n * hits W ε (future α L β H))
      (fun n => 1 + n)
      (offset (nodes W α L β H p ε connecting) (nodes W α L β H p ε receiver)
        a b (fun n => hitStart W α L β H p ε 1 + n * hits W ε (future α L β H))) := by
  have hg := receiver_labels W α L β H p ε hr.toAligned.receiver_positive
  refine System.Tail.of_centered hs.centers hr.centers ?_ ?_
    (origin_limit hG (path_labels _) hs.nominal hr.nominal hg) (edges_agree hg)
  · intro k
    filter_upwards [eventually_ge_atTop (-k)] with n hn
    rw [hs.start, hr.start, add_assoc 1, connecting_future W α L β H p ε (by omega),
      receiver_index, add_mul, add_assoc]
  · intro k
    rw [hs.point,hr.point]
    exact hc.right_limit.comp (tendsto_atTop_add_const_right atTop k
      (tendsto_atTop_add_const_left atTop 1 tendsto_id))

end Coded


section Repetition

open BoundedContinuousFunction

variable {N : ℤ} {u : Point} {M C D K T : ℝ} {x : Matching.Pair Point Point}

set_option maxRecDepth 4096 in
/-- Closed elementary periods in the local frame.
This also applies to the single low word on the left, even when the
matching block contains more than one such word. -/
theorem Coded.point_periodic (h : Coded r W α L β H p ε G F a S)
    (hG : Planar.Tested G) (hn : Function.Periodic (nodes W α L β H p ε r) N)
    (hp : ∀ k, S.p k = u) (hB : ∀ i z, S.B i (z,u) = 0)
    (hu : ∃! z, Box ε M z ∧ S.Solves ε z)
    (hx : Box ε M x) (hsol : S.Solves ε x) (hv : x.2 = 0) :
    Function.Periodic (framed (nodes W α L β H p ε r) a) N ∧
      Function.Periodic (S.point ε x) N ∧ Function.Periodic (S.hit ε) N := by
  have ha := hG.periodic (path_labels _) h.nominal hn
  have hf : Function.Periodic (framed (nodes W α L β H p ε r) a) N := by
    intro i
    rw [framed, hn i, ha i, framed]
  have he : Function.Periodic (edges (nodes W α L β H p ε r)) N := by
    intro i
    rw [edges, hn i, show i + N + 1 = i + 1 + N by omega, hn, edges]
  have hhit : Function.Periodic (S.hit ε) N := by
    intro i
    funext q
    have heq := h.centers (i+N) q
    rw [he, show i + N + 1 = i + 1 + N by omega,hf,hf,← h.centers i q] at heq
    exact add_right_cancel heq
  refine ⟨hf,?_,hhit⟩
  let z : Matching.Path Point := ofNormedAddCommGroupDiscrete (fun i => x.1 (i + N)) ‖x.1‖
    (fun i => x.1.norm_coe_le_norm (i + N))
  let y : Matching.Pair Point Point := (z,x.2)
  have hy : Box ε M y :=
    ⟨norm_le_of_nonempty.mpr (fun i => (x.1.norm_coe_le_norm (i + N)).trans hx.1), hx.2⟩
  have hy' (i : ℤ) : S.point ε y i = S.point ε x (i + N) := by
    rw [System.point, System.point, System.constant_point hp hB (show y.2 = 0 from hv),
      System.constant_point hp hB hv]
    rfl
  have hsy : S.Solves ε y := by
    apply (S.solves_iff_hit ε y).mpr
    intro i
    rw [hy',hy', show i + 1 + N = i + N + 1 by omega, (S.solves_iff_hit ε x).mp hsol, hhit]
  have hyx := hu.unique ⟨hy,hsy⟩ ⟨hx,hsol⟩
  intro i
  rw [←hy',hyx]

theorem periodic_jacobian (hs : S.LocalBounds ε M C D K T) (hx : Box ε M x)
    (hp : Function.Periodic (S.point ε x) N) (hh : Function.Periodic (S.hit ε) N) :
    Function.Periodic (S.jacobian ε x) N := by
  intro i
  rw [← (hs.jacobian_spec hx (i + N)).fderiv, hp, hh, (hs.jacobian_spec hx i).fderiv]

end Repetition

end Ends

end Kirchhoff.Slow.Estimate.Route
