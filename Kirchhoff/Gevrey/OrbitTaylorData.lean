module

public import Kirchhoff.Gevrey.ArcStabilityData
public import Kirchhoff.Gevrey.IdealTaylorMarks
public import Kirchhoff.Gevrey.FixedResidual
public import Kirchhoff.Gevrey.AlignedSteps

@[expose] public section

/-!
# Coordinates for comparison at a common Jacobian

The section is indexed by a freely specified profile type and a signed
index. The two physical rows may live at different truncations and use
different signed indices on a common tail. In that case the distance of
each chosen profile value to the common reference can be made uniformly
small before choosing the truncations.
-/

noncomputable section
namespace Kirchhoff.Gevrey.OrbitTaylor

open Cascade Cascade.Trial Cascade.EdgeTypes Filter
open Cascade.ActiveSlots (extract)
open Cascade.Gluing (Pair)
open ArcStability (ActiveDiff)

variable {B : Box} {K J n : ℕ} {p : Pattern B K} {i j : ℤ}

/-- Index j either coincides with the reference i, or both indices
belong to the same deep tail. No bound on their separation is needed. -/
def Near (n : ℕ) (i j : ℤ) : Prop :=
  j = i ∨ (i ≤ -(n:ℤ) ∧ j ≤ -(n:ℤ)) ∨ ((n:ℤ) ≤ i ∧ (n:ℤ) ≤ j)

theorem Near.refl (n : ℕ) (i : ℤ) : Near n i i := Or.inl rfl

theorem Near.mono {m : ℕ} (h : Near n i j) (hm : m ≤ n) : Near m i j := by
  unfold Near at *
  omega

theorem Near.cut_tag (h : Near n i j) (hn : 0 < n) : Cut.tag j = Cut.tag i := by
  rcases h with rfl | ⟨hi,hj⟩ | ⟨hi,hj⟩
  · rfl
  · rw [Cut.tag_left (by omega : j < 0), Cut.tag_left (by omega : i < 0)]
  · rw [Cut.tag_right (by omega : 0 < j), Cut.tag_right (by omega : 0 < i)]

/-- The shortening plan displaces only sources at depth at least a
third of the common length. -/
theorem Near.of_embed {m b L N : ℕ} {w v : ℕ → ℕ}
    (P : Aligned.Plan m b L N w v) (s : Node L w) (hw : 3 * n ≤ w (chart s)) :
    Near n (Wiring.time s).val (Wiring.time (P.embed s)).val := by
  rcases P.time_split s with h | ⟨hs,hp,_⟩
  · exact Or.inl h
  have hdepth : n ≤ depth s := by omega
  have hdepth' := hdepth.trans hp
  rw [Wiring.index_time, Wiring.index_time, Aligned.Plan.edge_embed]
  unfold Near
  have hiff := P.pos_iff (k := index s) (edge_lt s)
  rw [Aligned.Plan.index_embed]
  simp only [depth, Aligned.Plan.edge_embed, Aligned.Plan.index_embed, hiff] at hdepth hdepth'
  split at hdepth <;> split at hdepth' <;> omega

/-- The two charts have the same abstract coordinate type. -/
abbrev read (o : Orbit p) (s : Node o.N o.w) (k : EdgeTypes.K p.p Bool)
    (hs : Fintype.card (S k) = slotCount (edge s)) : Gluing.Chart (S k) :=
  extract (profileSlot s (I k) hs) (o.x s)

/-- Trial inputs are uniformly close to their own profile values. -/
theorem read_close (o : Orbit p) (s : Node o.N o.w) {k : EdgeTypes.K p.p Bool}
    (hk : k = kind p.p p.tag s.1) (hs : Fintype.card (S k) = slotCount (edge s)) :
    ‖read o s k hs - p.x k (Wiring.time s).val‖ ≤ Scale.eps o.J := by
  subst k
  have h := FixedResidual.input_error I (kind_card p.p p.tag) o.mem B.hα.le rfl
    (Scale.eps_pos o.J).le s
  have href : Active.reference I (kind_card p.p p.tag) o.data s =
      p.x (kind p.p p.tag s.1) (Wiring.time s).val :=
    EdgeSampling.extract_table p.tag p.x s
  rw [show Active.reference I (kind_card p.p p.tag) (p.data o.J o.R o.N o.w) s = _
    from href] at h
  exact h

theorem nominal_eq (o : Orbit p) (s : Node o.N o.w) {k : EdgeTypes.K p.p Bool}
    (hk : k = kind p.p p.tag s.1) (hs : Fintype.card (S k) = slotCount (edge s))
    (hn : 0 < n) (hi : Near n i (Wiring.time s).val) :
    p.nominal o.x s = p.idealTime k i (read o s k hs) := by
  subst k
  change p.idealTime _ (Wiring.time s).val _ = _
  rw [Pattern.idealTime, Pattern.idealTime, hi.cut_tag hn]

theorem map_eq (p : Pattern B K) (k : EdgeTypes.K p.p Bool)
    (hn : 0 < n) (hi : Near n i j) :
    p.familyMap k i = p.familyMap k j := by
  funext x
  unfold Pattern.familyMap EdgeSampling.maps Cut.F
  rw [hi.cut_tag hn]

/-- The profiles at any two such indices approach each other uniformly
over the finite family. -/
theorem eventually_near (p : Pattern B K) {r : ℝ} (hr : 0 < r) :
    ∃ n : ℕ, 0 < n ∧ ∀ k : EdgeTypes.K p.p Bool, ∀ i j : ℤ,
      Near n i j → ‖p.x k j - p.x k i‖ ≤ r := by
  have hL : ∀ᶠ i : ℤ in atBot, ∀ k : EdgeTypes.K p.p Bool, ‖p.x k i - p.z k‖ ≤ r/2 :=
    eventually_all.mpr fun k =>
      (tendsto_iff_norm_sub_tendsto_zero.mp (p.ideal_left_limit k)).eventually_le_const
        (half_pos hr)
  have hR : ∀ᶠ i : ℤ in atTop, ∀ k : EdgeTypes.K p.p Bool, ‖p.x k i - p.z' k‖ ≤ r/2 :=
    eventually_all.mpr fun k =>
      (tendsto_iff_norm_sub_tendsto_zero.mp (p.ideal_right_limit k)).eventually_le_const
        (half_pos hr)
  obtain ⟨a, ha⟩ := eventually_atBot.mp hL
  obtain ⟨b, hb⟩ := eventually_atTop.mp hR
  let n := a.natAbs + b.natAbs + 1
  refine ⟨n, by unfold n; omega, ?_⟩
  intro k i j h
  rcases h with rfl | ⟨hi,hj⟩ | ⟨hi,hj⟩
  · simpa using hr.le
  · have hji := add_le_add (ha j (by unfold n at hj; omega) k)
      (ha i (by unfold n at hi; omega) k)
    rw [← sub_sub_sub_cancel_right (p.x k j) (p.x k i) (p.z k)]
    exact (norm_sub_le _ _).trans (hji.trans_eq (add_halves r))
  · have hji := add_le_add (hb j (by unfold n at hj; omega) k)
      (hb i (by unfold n at hi; omega) k)
    rw [← sub_sub_sub_cancel_right (p.x k j) (p.x k i) (p.z' k)]
    exact (norm_sub_le _ _).trans (hji.trans_eq (add_halves r))

/-- Uniform neighborhood of the external reference index, even if the
actual signed index of this orbit has shifted. -/
def Close (p : Pattern B K) (r : ℝ) (n J : ℕ) : Prop :=
  ∀ (o : Orbit p), o.J = J → ∀ (s : Node o.N o.w) {k : EdgeTypes.K p.p Bool},
    k = kind p.p p.tag s.1 → ∀ hs, ∀ i, Near n i (Wiring.time s).val →
      ‖read o s k hs - p.x k i‖ ≤ r

theorem eventually_close (p : Pattern B K) {r : ℝ} (hr : 0 < r) :
    ∃ n : ℕ, 0 < n ∧ ∀ᶠ J : ℕ in atTop, Close p r n J := by
  obtain ⟨n, hn, hnear⟩ := eventually_near p (half_pos hr)
  refine ⟨n, hn, ?_⟩
  filter_upwards [Scale.eps_tendsto.eventually_le_const (half_pos hr)] with J hJ
  intro o ho s k hk hs i hi
  have hx := read_close o s hk hs
  rw [ho] at hx
  refine (norm_sub_le_norm_sub_add_norm_sub _ (p.x k (Wiring.time s).val) _).trans ?_
  exact (add_le_add (hx.trans hJ) (hnear k i _ hi)).trans_eq (add_halves r)

/-- Values on the aligned pair of physical steps. The section and
duration comparisons concern the same actual trajectories. -/
structure Result (o o' : Orbit p) (s t : Node o.N o.w) (s' t' : Node o'.N o'.w)
    (k : EdgeTypes.K p.p Bool) (i : ℤ)
    (hs : Fintype.card (S k) = slotCount (edge s))
    (ht : Fintype.card (S k) = slotCount (edge t))
    (hs' : Fintype.card (S k) = slotCount (edge s'))
    (ht' : Fintype.card (S k) = slotCount (edge t'))
    (C δ D : ℝ) : Prop where
  step : ‖read o t k ht - read o' t' k ht' -
    p.jac k i (read o s k hs - read o' s' k hs')‖ ≤ δ * D
  duration : |o.time s - o'.time s'| ≤ C * D
  coefficient : ∀ u ∈ Set.Icc 0 B.D,
    |Modal.coeff B.β (o.arc s u) - Modal.coeff B.β (o'.arc s' u)| ≤ C * D
  time_error : |o.time s - o'.time s' - (p.nominal o.x s - p.nominal o'.x s')| ≤ δ * D

def Control (p : Pattern B K) (C δ : ℝ) (n J : ℕ) : Prop :=
  ∀ (o o' : Orbit p), o.J = J → o'.J = J → o.R = o'.R →
    ∀ (s t : Node o.N o.w) (s' t' : Node o'.N o'.w),
    Step s t → Step s' t' → edge s = edge s' → chart s = chart s' → chart t = chart t' →
    ∀ (k : EdgeTypes.K p.p Bool) (i : ℤ), k = kind p.p p.tag s.1 →
    Near n i (Wiring.time s).val → Near n i (Wiring.time s').val →
    ∀ hs ht hs' ht' (D : ℝ), 0 ≤ D → ActiveDiff o o' s s' D →
    Duhamel.PassiveDiff o o' s s' D → Result o o' s t s' t' k i hs ht hs' ht' C δ D

#print axioms Near.of_embed
#print axioms eventually_close

end Kirchhoff.Gevrey.OrbitTaylor
