module

public import Holsm.Modulated
public import Holsm.DualLift

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate

namespace Holsm

variable {G : Type} [AddCommGroup G] [Fintype G]
variable {q : Site →+ G} {l : G → Site} {u v : Site} {x y : G} {R : ℝ}
variable {a : Plane} {r : ℝ}

def waveStep (i : G) (c : ℂ) (f : G → ℂ) (x : G) := f (x+i) - c * f x

lemma four_step (i : G) (c : ℂ) (f : G → ℂ) (p : AddChar G ℂ) :
    four p (waveStep i c f) = (p i - c)*four p f := by
  have he : ∑ x, p (-x) * f (x+i) = p i * ∑ x, p (-x) * f x := by
    rw [Finset.mul_sum]
    apply Fintype.sum_equiv (Equiv.addRight i)
    intro x
    rw [← mul_assoc,← p.map_add_eq_mul,Equiv.coe_addRight]
    rw [show i + -(x+i) = -x by abel]
  simp only [four,waveStep,smul_eq_mul,mul_sub,Finset.sum_sub_distrib,he,
    mul_left_comm (p (-_)) c,← Finset.mul_sum]
  ring

namespace Shortest

omit [Fintype G] in
lemma step_support (s : Shortest q l) (hu : ‖xy u‖ ≤ 1) (hx : R+1 < ‖disp l x‖)
    (a : Plane) (c : ℂ) : waveStep (q u) c (modulated l a R) x = 0 := by
  have he := abs_le.mp ((s.diff x (q u)).trans ((s.short u).trans hu))
  rw [waveStep,mod_zero (by linarith : R ≤ ‖disp l (x+q u)‖),
    mod_zero (by linarith : R ≤ ‖disp l x‖),mul_zero,sub_zero]

lemma step_bound (s : Shortest q l) (hu : ‖xy u‖ ≤ 1)
    (hd : 2*(R+2) < breadth (disp l)/25) (hx : ‖disp l x‖ ≤ R+1) (a : Plane) :
    ‖waveStep (q u) (phase (pairing a (xy u)) 1) (modulated l a R) x‖ ≤ 1 := by
  have hs : disp l (x+q u) = disp l x + xy u := by
    have hh : ‖xy (l x)‖ ≤ R+1 := hx
    have he := s.period.unique s (u:=l x+u) (by
      rw [xy_add]
      linarith [norm_add_le (xy (l x)) (xy u)])
    rw [map_add,s.section'] at he
    rw [disp,he,xy_add,disp]
  have he : pairing a (disp l (x+q u)) = pairing a (disp l x) + pairing a (xy u) := by
    rw [hs]
    simp only [pairing,Prod.fst_add,Prod.snd_add];ring
  let t (i : G) := max (R-‖disp l i‖) 0
  have hv : waveStep (q u) (phase (pairing a (xy u)) 1) (modulated l a R) x =
      ((t (x+q u)-t x:ℝ):ℂ) * phase (pairing a (disp l x)) 1 * phase (pairing a (xy u)) 1 := by
    rw [waveStep,modulated,modulated,he,phase_sum,Complex.ofReal_sub]
    unfold t; ring
  rw [hv,norm_mul,norm_mul,phase_norm,phase_norm,mul_one,mul_one,
    Complex.norm_real,Real.norm_eq_abs]
  refine (abs_max_sub_max_le_abs ..).trans ?_
  rw [sub_sub_sub_cancel_left,abs_sub_comm]
  exact (s.diff x (q u)).trans ((s.short u).trans hu)

lemma moment (s : Shortest q l) (hu : ‖xy u‖ ≤ 1) (hr : 1 ≤ R)
    (hd : 2*(R+2) < breadth (disp l)/25) (a : Plane) :
    ∑ p : AddChar G ℂ, ‖p (q u)-phase (pairing a (xy u)) 1‖^2 *
        ‖four p (modulated l a R)‖^2 ≤ 25 * R^2 := by
  simp only [← mul_pow,← norm_mul,← four_step,four_parseval]
  rw [← Finset.sum_subset (Finset.subset_univ (patch (disp l) 0 (R+1))) (by
    intro x _ hx
    rw [s.step_support hu (not_le.mp (mt s.ball.mpr hx)),norm_zero,zero_pow (by decide : 2 ≠ 0)])]
  calc
    _ ≤ ∑ _x ∈ patch (disp l) 0 (R+1), (1:ℝ)^2 := Finset.sum_le_sum fun x hx =>
      pow_le_pow_left₀ (norm_nonneg _) (s.step_bound hu hd (s.ball.mp hx) _) _
    _ ≤ _ := by
      rw [Finset.sum_const,nsmul_eq_mul,one_pow,mul_one]
      exact (s.upper 0 (show 0 ≤ R+1 by linarith)).trans
        ((pow_le_pow_left₀ (by linarith) (show 2*(R+1)+1 ≤ 5*R by linarith) 2).trans_eq (by ring))

end Shortest

end Holsm
