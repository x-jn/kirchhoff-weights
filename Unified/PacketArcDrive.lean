module

public import Damping.ArcsDamped

@[expose] public section

/-!
# Difference of two spectral deviations

At one spectral point and at the marked parameter compare two flights
whose scalar stiffnesses are c and b.  The mixed equation is driven by
the width times the change of the central pair, and by the change of
stiffness times the spectral deviation.  No derivative of a spectral
measure or of the damping function is used.
-/

noncomputable section

namespace Damping.Arcs

open Set

variable {H T ρ η d e a D t : ℝ}
  {c b x y v w X Y V W : ℝ → ℝ}

theorem Damped.packet_difference
    (h : Damped T ρ d c x v) (g : Damped T ρ d b y w)
    (h' : Damped T η e c X V) (g' : Damped T η e b Y W) :
    Driven T ρ d c (fun u => x u - y u - (X u - Y u))
      (fun u => v u - w u - (V u - W u))
      (fun u => (ρ-η)*(V u-W u))
      (fun u => -ρ*(c u-b u)*(y u-Y u) -
        (ρ-η)*(c u*(X u-Y u)+(c u-b u)*Y u) - 2*(d-e)*(V u-W u)) := by
  intro u hu
  obtain ⟨hf,hg⟩ := h.sub_fixed g u hu
  obtain ⟨hf',hg'⟩ := h'.sub_fixed g' u hu
  exact ⟨(hf.sub hf').congr_deriv (by ring), (hg.sub hg').congr_deriv (by ring)⟩

theorem packet_source {C B y X Y V W : ℝ}
    (hρ : |ρ| ≤ H) (ha : |ρ-η| ≤ a) (hd : 2*|d-e| ≤ a)
    (hc : |C| ≤ H) (hb : |C-B| ≤ D)
    (hy : |y-Y| ≤ a) (hY : |Y| ≤ H) (hX : |X-Y| ≤ D) (hV : |V-W| ≤ D) :
    |(ρ-η)*(V-W)| ≤ (3*H+1)*a*D ∧
    |-ρ*(C-B)*(y-Y) - (ρ-η)*(C*(X-Y)+(C-B)*Y) - 2*(d-e)*(V-W)| ≤
      (3*H+1)*a*D := by
  have hH := (abs_nonneg _).trans hρ
  have ha' := (abs_nonneg _).trans ha
  have hD := (abs_nonneg _).trans hX
  constructor
  · rw [abs_mul]
    exact (mul_le_mul ha hV (abs_nonneg _) ha').trans
      (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left ha'
        (le_add_of_nonneg_left (by positivity))) hD)
  have hm : |C*(X-Y)+(C-B)*Y| ≤ H*D+D*H := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul]
    exact add_le_add (mul_le_mul hc hX (abs_nonneg _) hH) (mul_le_mul hb hY (abs_nonneg _) hD)
  refine (abs_sub _ _).trans ((add_le_add (abs_sub _ _) le_rfl).trans ?_)
  rw [abs_mul (-ρ*_),abs_mul (-ρ),abs_neg,abs_mul (ρ-η),abs_mul (2*(d-e)),
    abs_mul (2:ℝ),abs_of_pos (show (0:ℝ) < 2 by norm_num)]
  exact (add_le_add (add_le_add
    (mul_le_mul (mul_le_mul hρ hb (abs_nonneg _) hH) hy (abs_nonneg _) (by positivity))
    (mul_le_mul ha hm (abs_nonneg _) ha')) (mul_le_mul hd hV (abs_nonneg _) ha')).trans_eq
      (by ring)

def packetGain (H T : ℝ) := factor H T * (1+(3*H+1)*T)

theorem packetGain_nonneg (hH : 0 ≤ H) (hT : 0 ≤ T) : 0 ≤ packetGain H T := by
  have := factor_nonneg hH T
  unfold packetGain
  positivity


theorem Control.packet_difference (hc : Control H T c)
    (h : Damped T ρ d c x v) (g : Damped T ρ d b y w)
    (h' : Damped T η e c X V) (g' : Damped T η e b Y W)
    (hρ : |ρ| ≤ H) (hd : 0 ≤ d) (ha : |ρ-η| ≤ a) (he : 2*|d-e| ≤ a)
    (hD : 0 ≤ D) (hb : ∀ u ∈ Icc 0 T, |c u - b u| ≤ D)
    (hy : ∀ u ∈ Icc 0 T, |y u - Y u| ≤ a)
    (hY : ∀ u ∈ Icc 0 T, |Y u| ≤ H)
    (hX : ∀ u ∈ Icc 0 T, amp (X u-Y u) (V u-W u) ≤ D)
    (h0 : amp (x 0-y 0-(X 0-Y 0)) (v 0-w 0-(V 0-W 0)) ≤ a*D)
    (ht : t ∈ Icc 0 T) :
    amp (x t-y t-(X t-Y t)) (v t-w t-(V t-W t)) ≤ packetGain H T * a * D := by
  have hH := hc.pos.le
  have ha' := (abs_nonneg _).trans ha
  have hs (u) (hu : u ∈ Icc 0 T) := packet_source hρ ha he (hc.abs hu) (hb u hu)
    (hy u hu) (hY u hu) ((le_amp_fst _ _).trans (hX u hu)) ((le_amp_snd _ _).trans (hX u hu))
  have hm := hc.forced_const hd (h.packet_difference g h' g')
    (B := (3*H+1)*a*D) (by positivity) hs ht
  exact hm.trans ((mul_le_mul_of_nonneg_left (add_le_add h0 le_rfl)
    (factor_nonneg hH T)).trans_eq (by unfold packetGain; ring))

def packetSquare (H T : ℝ) := 2 * H * packetGain H T + 2

theorem packetSquare_nonneg (hH : 0 ≤ H) (hT : 0 ≤ T) : 0 ≤ packetSquare H T := by
  have := packetGain_nonneg hH hT
  unfold packetSquare
  positivity

theorem packet_square {x y X Y : ℝ}
    (hx : |x| ≤ H) (hy : |y| ≤ H) (hx' : |x-X| ≤ a) (hy' : |y-Y| ≤ a)
    (hD : |X-Y| ≤ D) (hm : |x-y-(X-Y)| ≤ packetGain H T * a * D) :
    |x^2 - X^2 - (y^2 - Y^2)| ≤ packetSquare H T * a * D := by
  have hs := (abs_add_le x y).trans (add_le_add hx hy)
  have hS := (abs_add_le _ _).trans (add_le_add hx' hy')
  rw [show x^2-X^2-(y^2-Y^2) = (x-y-(X-Y))*(x+y) + (X-Y)*((x-X)+(y-Y)) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  exact (add_le_add (mul_le_mul hm hs (abs_nonneg _) ((abs_nonneg _).trans hm))
    (mul_le_mul hD hS (abs_nonneg _) ((abs_nonneg _).trans hD))).trans_eq
      (by unfold packetSquare; ring)

end Damping.Arcs
