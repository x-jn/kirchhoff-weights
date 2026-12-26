module

public import Weights.CutOpenFamily

@[expose] public section

/-!
# Openness of the exceptional-frequency exclusion on a continued cut

The trace hypotheses refer to the two original marked motions. Lifting
and reflecting pairs preserve their passive matrices. The test therefore
applies to the native section family, then returns to the ordered triple
used to choose factors.
-/

noncomputable section

namespace Kirchhoff.Weights

open Filter Topology Modal Modal.Mark Hyperbolic Cascade Cascade.Factors Cascade.MarkTemplates

/-- Restrict to the actual active modes of a zero extension. -/
theorem NoPassiveDecay.of_lift {ι κ : Type*} [Fintype ι] [Fintype κ]
    {z : State ι} {β ρ : ℝ} {h : ι → ℝ} {H : κ → ℝ}
    (j : ι ↪ κ) (hh : ∀ i, H (j i) = h i)
    (hn : NoPassiveDecay β H (liftState j z) ρ) : NoPassiveDecay β h z ρ := by
  intro v hl hr
  apply hn v
  · simpa only [passiveTransfer_lift j hh] using hl
  · simpa only [passiveTransfer_lift j hh] using hr

namespace CutOpen

variable {a f g β E ρ : ℝ} {y : Key → Pair} {T : Key → ℝ}
    {e : EdgeData} {P : CutAssembly.System a f g β E y T}

theorem marked_trace {ι : Type} [Fintype ι] {r : Fin 4} {h : ι → ℝ}
    {pair : Bool → Fin 2 ↪ ι} {v : Bool → Fin 2 → ℝ} {d : Bool} {z : State ι} {t : ℝ}
    (he : Cut.edge r pair h = e)
    (hv : ∀ i, v d i ^ 2 = 1)
    (hz : z = Cut.markedState a r pair y v d h)
    (ht : t = Cut.markedTime a r pair T d h) (hp : 0 < t) :
    tr (passiveTransfer β h z ρ t) =
      Hill.trace (profile β (endpoint d e) (y (key a d e))) (duration a T d e) ρ := by
  rw [hz, Cut.markedState, passiveTransfer_lift (pair d) (Cut.endpoint_edge r pair h d),
    signedState, passiveTransfer_reflect hv, passiveTransfer_trace _ _ _ _ hp.le,
    ht, Cut.markedTime, he]
  rfl

private theorem lift_phase (P : CutAssembly.System a f g β E y T)
    {r : Fin 4} (he : e.1 = r)
    (hn : NoPassiveDecay β (activeFreq (placement r) e)
      (Cut.initial β E (activeFreq (placement r) e)
        ((P r).x (activeFreq (placement r) e))) ρ) :
    NoPassiveDecay β (triple e) (CutAssembly.w P e) ρ := by
  subst r
  rw [placement_active] at hn
  exact hn.lift (placement e.1) (fun i => congrFun (placement_active e) i)

/-- Openness holds for the actual two-ended decay test, before passing
to the exceptional set. The phase is locally constant. -/
theorem on_triple (P : CutAssembly.System a f g β E y T)
    (he : e ∈ CutAssembly.U P)
    (hh : ∀ d : Bool, 2 < |Hill.trace (profile β (endpoint d e) (y (key a d e)))
      (duration a T d e) ρ|)
    (hn : NoPassiveDecay β (triple e) (CutAssembly.w P e) ρ) :
    ∀ᶠ z : EdgeData × ℝ in 𝓝 (e,ρ),
      NoPassiveDecay β (triple z.1) (CutAssembly.w P z.1) z.2 := by
  have ha := Cut.edge_active (pair := CutAssembly.pair e.1)
    (placement e.1) (placement_inclusion e.1) he.1
  rw [placement_active] at ha
  have hc := (P e.1).continued (active e) he.2
  obtain ⟨hl,hu,ht,ht'⟩ := (P e.1).marks (active e) he.2
  have htL := marked_trace (β := β) (ρ := ρ) ha ((P e.1).signs false) hl ht hc.first.mem.2
  have htR := marked_trace (β := β) (ρ := ρ) ha ((P e.1).signs true) hu ht' hc.last.mem.2
  have hW := (P e.1).isOpen.mem_nhds he.2
  have hs := family (x := (P e.1).x) ((P e.1).continuous.continuousAt hW)
    (eventually_mem_set.mpr hW |>.mono fun h hh' => ((P e.1).continued h hh').toOrbit)
    hc (P e.1).rate (by rw [htL]; exact hh false) (by rw [htR]; exact hh true)
    (NoPassiveDecay.of_lift (placement e.1)
      (H := triple e) (h := active e) (fun i => congrFun (placement_active e) i) hn)
  have hf : Tendsto (fun z : EdgeData × ℝ => (activeFreq (placement e.1) z.1,z.2))
      (𝓝 (e,ρ)) (𝓝 (active e,ρ)) := by
    rw [← placement_active]
    exact (((continuous_activeFreq (placement e.1)).comp continuous_fst).prodMk
      continuous_snd).tendsto _
  have hp : ∀ᶠ z : EdgeData × ℝ in 𝓝 (e,ρ), z.1.1 = e.1 :=
    ((isOpen_discrete ({e.1} : Set (Fin 4))).preimage continuous_fst.fst).mem_nhds
      (show e.1 ∈ ({e.1} : Set (Fin 4)) from rfl)
  filter_upwards [hf.eventually hs,hp] with z hz hphase
  exact lift_phase P hphase hz

end CutOpen

/-- Joint stability of the first-switch obstruction under a perturbation
of all edge factors and of the passive frequency. -/
theorem cut_open {a f g β E : ℝ} {y : Key → Pair} {T : Key → ℝ}
    (P : CutAssembly.System a f g β E y T) {e : EdgeData} {ρ : ℝ}
    (he : e ∈ CutAssembly.U P)
    (hh : ∀ d : Bool, 2 < |Hill.trace (profile β (endpoint d e) (y (key a d e)))
      (duration a T d e) ρ|)
    (hn : NoPassiveDecay β (triple e) (CutAssembly.w P e) ρ) :
    ∀ᶠ z : EdgeData × ℝ in 𝓝 (e,ρ), z.1 ∈ CutAssembly.U P →
      z.2 ∉ BoundStates.exceptional (profile β (triple z.1) (CutAssembly.w P z.1)) :=
  (CutOpen.on_triple P he hh hn).mono fun _ hz _ => hz.not_exceptional

end Kirchhoff.Weights
