module

public import Kirchhoff.Cascade.Neighborhood
public import Kirchhoff.Cascade.FactorBox

@[expose] public section

/-!
# Four normalized marked families

A marked state is a function of the position in the four-edge itinerary
and the two frequencies in the time unit of the generation of the mark.
Only the target of the fourth edge changes time unit. This convention
makes the two descriptions of an interior mark identical, including the
return time in the original units. The coefficient is independent of
the signs of the individual oscillators.
-/

noncomputable section

namespace Kirchhoff.Cascade.MarkTemplates

open Factors Modal Set Function

abbrev Key := Fin 4 × (Fin 2 → ℝ)
abbrev Pair := State (Fin 2)

/-- Generation offset between the edge and its endpoint. -/
def offset (d : Bool) (r : Fin 4) : ℕ := (r.val + d.toNat) / 4

def phase (d : Bool) (r : Fin 4) : Fin 4 := Fin.ofNat 4 (r.val + d.toNat)

def key (a : ℝ) (d : Bool) (e : EdgeData) : Key :=
  (phase d e.1, (a ^ offset d e.1)⁻¹ • endpoint d e)

def duration (a : ℝ) (T : Key → ℝ) (d : Bool) (e : EdgeData) : ℝ :=
  T (key a d e) / a ^ offset d e.1

def signedState (a : ℝ) (y : Key → Pair) (v : Fin 2 → ℝ) (d : Bool)
    (e : EdgeData) : Pair :=
  reflectPairs v (y (key a d e))

theorem continuous_offset (d : Bool) :
    Continuous (fun e : EdgeData => offset d e.1) :=
  (continuous_of_discreteTopology (f := offset d)).comp continuous_fst

theorem continuous_key (a : ℝ) (d : Bool) : Continuous (key a d) := by
  have hp : Continuous (fun e : EdgeData => phase d e.1) :=
    (continuous_of_discreteTopology (f := phase d)).comp continuous_fst
  have hs := (continuous_of_discreteTopology (f := fun n : ℕ => (a ^ n)⁻¹)).comp
    (continuous_offset d)
  exact hp.prodMk (hs.smul (continuous_endpoint d))

variable {a f g β : ℝ} {S : Set EdgeData} {V : Set Key}
  {T : Key → ℝ} {y : Key → Pair} {p : ℕ} [NeZero p]

theorem continuousOn_duration (a : ℝ) (hT : ContinuousOn T V) {d : Bool}
    (h : MapsTo (key a d) S V) : ContinuousOn (duration a T d) S := by
  have hs := (continuous_of_discreteTopology (f := fun n : ℕ => (a ^ n)⁻¹)).comp
    (continuous_offset d)
  unfold duration
  simp only [div_eq_mul_inv]
  exact (hT.comp (continuous_key a d).continuousOn h).mul hs.continuousOn

theorem continuousOn_signedState (v : Fin 2 → ℝ) (hy : ContinuousOn y V) {d : Bool}
    (h : MapsTo (key a d) S V) : ContinuousOn (signedState a y v d) S := by
  have hr : Continuous (reflectPairs v) := by
    unfold reflectPairs
    fun_prop
  exact hr.comp_continuousOn (hy.comp (continuous_key a d).continuousOn h)

theorem duration_pos (ha : 0 < a) (hT : ∀ k ∈ V, 0 < T k)
    {d : Bool} {e : EdgeData} (h : key a d e ∈ V) :
    0 < duration a T d e :=
  div_pos (hT _ h) (pow_pos ha _)


/-- The uniform coordinates of the physical mark, independent of the
incident edge used to describe it. -/
def atMark (a f g : ℝ) (b : Values p) (m : ℕ) : Key :=
  (Fin.ofNat 4 m, (a ^ (m / 4))⁻¹ • markFreq a f g b m)

def physicalDuration (a f g : ℝ) (b : Values p) (T : Key → ℝ) (m : ℕ) : ℝ :=
  T (atMark a f g b m) / a ^ (m / 4)

/-- A source is the even half and a target is the odd half of an edge. -/
def side (r : ℕ) := decide (r % 2 = 1)

theorem phase_half (r : ℕ) :
    phase (side r) (Fin.ofNat 4 (r / 2)) = Fin.ofNat 4 (halfMark r) := by
  apply Fin.ext
  simp only [phase, Fin.val_ofNat, side, halfMark]
  by_cases h : r % 2 = 1
  · rw [decide_eq_true h]; simp; omega
  · rw [decide_eq_false h]; simp; omega

theorem generation_half (r : ℕ) :
    r / 2 / 4 + offset (side r) (Fin.ofNat 4 (r / 2)) = halfMark r / 4 := by
  simp only [offset, Fin.val_ofNat, side, halfMark]
  by_cases h : r % 2 = 1
  · rw [decide_eq_true h]; simp; omega
  · rw [decide_eq_false h]; simp; omega

theorem key_half (a f g : ℝ) (b : Values p) (r : ℕ) :
    key a (side r) (edgeData a f g b (r / 2)) = atMark a f g b (halfMark r) := by
  apply Prod.ext (phase_half r)
  simp only [key, atMark, side, endpoint_half, smul_smul]
  change ((a ^ offset (side r) (Fin.ofNat 4 (r / 2)))⁻¹ * (a ^ (r / 2 / 4))⁻¹) •
    markFreq a f g b (halfMark r) = _
  rw [← mul_inv, ← pow_add, add_comm, generation_half]

theorem duration_half (ha : 0 < a) (f g : ℝ) (b : Values p) (T : Key → ℝ) (r : ℕ) :
    duration a T (side r) (edgeData a f g b (r / 2)) =
      a ^ (r / 2 / 4) * physicalDuration a f g b T (halfMark r) := by
  rw [duration, key_half, physicalDuration, ← generation_half, pow_add]
  simp only [edgeData]
  have := (pow_pos ha (r / 2 / 4)).ne'
  field_simp


theorem atMark_mem {b : Values p} (hS : ∀ m, edgeData a f g b m ∈ S)
    (hV : ∀ d, MapsTo (key a d) S V) (m : ℕ) : atMark a f g b m ∈ V := by
  have h := hV (side (2 * m)) (hS (2 * m / 2))
  rw [key_half, show halfMark (2 * m) = m by unfold halfMark; omega] at h
  exact h

theorem physicalDuration_pos (ha : 0 < a) {b : Values p}
    (hS : ∀ m, edgeData a f g b m ∈ S) (hV : ∀ d, MapsTo (key a d) S V)
    (hT : ∀ k ∈ V, 0 < T k) (m : ℕ) : 0 < physicalDuration a f g b T m :=
  div_pos (hT _ (atMark_mem hS hV m)) (pow_pos ha _)

/-- A local return in normalized coordinates gives a physical period at
every mark. -/
theorem physical_period {b : Values p}
    (hS : ∀ m, edgeData a f g b m ∈ S) (hV : ∀ d, MapsTo (key a d) S V)
    (hret : ∀ k ∈ V, flow β k.2 (y k) (T k) = y k) (m : ℕ) :
    Periodic (flow β (markFreq a f g b m) (y (atMark a f g b m)))
      (physicalDuration a f g b T m) := by
  apply periodic_of_return
  have h := hret _ (atMark_mem hS hV m)
  change flow β ((a ^ (m / 4))⁻¹ • markFreq a f g b m) _ _ = _ at h
  rw [flow_dilate, inv_mul_eq_div] at h
  exact h

/-- Each signed endpoint has exactly the corresponding full return in
that edge's clock. -/
theorem signed_period {v : Fin 2 → ℝ} (hv : ∀ j, v j ^ 2 = 1)
    (hret : ∀ k ∈ V, flow β k.2 (y k) (T k) = y k)
    {d : Bool} {e : EdgeData} (h : key a d e ∈ V) :
    Periodic (flow β (endpoint d e) (signedState a y v d e))
      (duration a T d e) := by
  apply periodic_of_return
  have hp := hret _ h
  change flow β ((a ^ offset d e.1)⁻¹ • endpoint d e) _ _ = _ at hp
  rw [flow_dilate, inv_mul_eq_div] at hp
  rw [signedState, flow_reflect hv, duration, hp]

open Filter Profile
open scoped Topology

/-- In the four nominal edge data, both descriptions of each marked pair
coincide in the normalized coordinates. -/
theorem key_nominal (ha : 0 < a) (f g : ℝ) (r : Fin 4) :
    key a true (nominal a f g r) = key a false (nominal a f g (phase true r)) := by
  fin_cases r <;> try rfl
  change key a true (nominal a f g 3) = key a false (nominal a f g (phase true 3))
  have h := nominal_edges a f g
  rw [show phase true 3 = 0 by decide, h.2.2.2, h.1]
  apply Prod.ext
  · exact show phase true 3 = phase false 0 by decide
  funext i
  fin_cases i <;> simp [key, endpoint, show offset true 3 = 1 by decide,
    show offset false 0 = 0 by decide, inv_mul_cancel_left₀ ha.ne']

/-- One box works for the edge systems and both endpoints, retaining
the exact planar constraints on the two planar edges. -/
theorem compact_box (ha : 0 < a) (f g : ℝ) {U : Set EdgeData}
    (hU : ∀ r : Fin 4, template a f g r ⁻¹' U ∈ 𝓝 (fun _ => 1))
    (hV : ∀ r : Fin 4, V ∈ 𝓝 (key a false (nominal a f g r))) :
    ∃ lo hi : ℝ, 0 < lo ∧ lo < 1 ∧ 1 < hi ∧
      ∃ S : Set EdgeData, IsCompact S ∧ S ⊆ U ∧ (∀ d, MapsTo (key a d) S V) ∧
      ∀ (p : ℕ) [NeZero p], ∀ b : Values p, b ∈ box lo hi → ∀ m, edgeData a f g b m ∈ S := by
  let W := U ∩ ((key a false ⁻¹' V) ∩ (key a true ⁻¹' V))
  have hw (r : Fin 4) : template a f g r ⁻¹' W ∈ 𝓝 (fun _ => 1) := by
    have ht : V ∈ 𝓝 (key a true (nominal a f g r)) := by
      rw [key_nominal ha]
      exact hV _
    unfold W
    rw [preimage_inter, preimage_inter]
    refine inter_mem (hU r) (inter_mem ?_ ?_)
    · exact ((continuous_key a false).comp (continuous_template a f g r)).continuousAt.preimage_mem_nhds
        (hV r)
    · exact ((continuous_key a true).comp (continuous_template a f g r)).continuousAt.preimage_mem_nhds ht
  obtain ⟨lo, hi, hlo, hx, hhi, S, hc, hs, hb⟩ := compact_box_of_preimage ha f g hw
  refine ⟨lo, hi, hlo, hx, hhi, S, hc, fun e he => (hs he).1, ?_, hb⟩
  rintro (_ | _) e he
  · exact (hs he).2.1
  · exact (hs he).2.2

variable {σ : Type*} {v : σ → Bool → Fin 2 → ℝ}

/-- A signed type is used at both ends of the same edge. -/
def branchStates (a : ℝ) (y : Key → Pair) (v : σ → Bool → Fin 2 → ℝ)
    (s : σ × Bool) : EdgeData → Pair :=
  signedState a y (v s.1 s.2) s.2

def branchDurations (a : ℝ) (T : Key → ℝ) (s : σ × Bool) : EdgeData → ℝ :=
  duration a T s.2

def markedCoeffs (β a : ℝ) (y : Key → Pair) (v : σ → Bool → Fin 2 → ℝ) :=
  profiles β (fun s : σ × Bool => endpoint s.2) (branchStates a y v)

def edgeCoeffs (β : ℝ) (w : σ → EdgeData → State (Fin 3)) :=
  profiles β (fun _ : σ × Bool => triple) (fun s => w s.1)

/-- The same physical marked states and durations work with any assignment
of signed edge types along the itinerary. -/
theorem match_branch (ha : 0 < a) (f g : ℝ) (b : Values p) (T : Key → ℝ) (y : Key → Pair)
    (hv : ∀ s d j, v s d j ^ 2 = 1) (s : σ) (r : ℕ) :
    let e := edgeData a f g b (r / 2)
    let t := (s, side r)
    branchDurations a T t e = a ^ (r / 2 / 4) * physicalDuration a f g b T (halfMark r) ∧
      ∃ u : Fin 2 → ℝ, (∀ j, u j ^ 2 = 1) ∧
        branchStates a y v t e = reflectPairs u (y (atMark a f g b (halfMark r))) := by
  refine ⟨duration_half ha f g b T r, v s (side r), hv s (side r), ?_⟩
  simp only [branchStates, signedState, key_half]

end Kirchhoff.Cascade.MarkTemplates
