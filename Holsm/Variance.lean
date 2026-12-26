module

public import Holsm.Raw

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate

namespace Holsm

lemma half_phase (x : ℝ) (hx : |x| ≤ Real.pi) :
    |x| ≤ 2 * ‖phase x 1 - 1‖ := by
  have ht : |x| ≤ 4*|Real.sin (x/2)| := by
    have hh := Real.mul_le_sin (show 0 ≤ |x|/2 by positivity) (by linarith)
    have hm : Real.sin (|x|/2) ≤ |Real.sin (x/2)| := by
      rcases le_total 0 x with h|h
      · rw [abs_of_nonneg h]; exact le_abs_self _
      rw [abs_of_nonpos h,neg_div,Real.sin_neg]
      exact neg_le_abs _
    have hle : 1/2 ≤ 2/Real.pi := by
      rw [le_div_iff₀ Real.pi_pos]; linarith [Real.pi_le_four]
    linarith only [(mul_le_mul_of_nonneg_right hle (show 0 ≤ |x|/2 by positivity)).trans
      (hh.trans hm)]
  have he : ‖phase x 1 - 1‖ = ‖phase x (1/2) - phase x (-(1/2))‖ := by
    calc
      _ = ‖phase x (-(1/2)) * (phase x 1 - 1)‖ := by rw [norm_mul,phase_norm,one_mul]
      _ = _ := by rw [mul_sub,← phase_add,mul_one]; norm_num
  rw [he]
  refine ht.trans (le_trans ?_ (mul_le_mul_of_nonneg_left (Complex.abs_im_le_norm _) zero_le_two))
  rw [phase_neg,Complex.sub_im,Complex.conj_im,sub_neg_eq_add,← two_mul,
    abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  rw [phase,Complex.exp_mul_I,← Complex.ofReal_sin,← Complex.ofReal_cos]
  simp only [Complex.add_im,Complex.mul_im,Complex.I_re,Complex.I_im,Complex.ofReal_im,
    Complex.ofReal_re,zero_mul,zero_add,mul_one,add_zero,div_eq_mul_inv]
  ring_nf
  exact le_rfl

variable {G : Type} [AddCommGroup G] [Fintype G]

variable {d : G → Plane} {J r t : ℝ} {i j x y : G}

lemma zone_norm {p : AddChar G ℂ} {u : Plane} (hp : matchesAt d p u)
    (hu : ‖u‖ ≤ Real.pi) (hi : d i = axis) (hj : d j = north) :
    ‖u‖^4 ≤ 16 * (‖p (-i)-1‖^4 + ‖p (-j)-1‖^4) := by
  have he (k : G) : ‖p (-k)-1‖ = ‖phase (pairing u (d k)) 1 - 1‖ := by
    rw [AddChar.map_neg_eq_conj,hp k,← Complex.norm_conj (phase _ _ - 1),map_sub,map_one]
  rw [he i,he j,hi,hj,show pairing u axis = u.1 by simp [pairing,axis],
    show pairing u north = u.2 by simp [pairing,north]]
  rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs] at hu ⊢
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp hu
  rcases le_total |u.1| |u.2| with ht|ht
  · rw [max_eq_right ht]
    refine (pow_le_pow_left₀ (abs_nonneg _) (half_phase _ h₂) _).trans ?_
    rw [mul_pow]; norm_num
  · rw [max_eq_left ht]
    refine (pow_le_pow_left₀ (abs_nonneg _) (half_phase _ h₁) _).trans ?_
    rw [mul_pow]; norm_num

def variance (J : ℝ) := 64*J^3 + 32*diffConst J

lemma raw_variance (h : Grid d J) (hr : r ∈ Ioc (0:ℝ) 1)
    (u : AddChar G ℂ → Plane) (hu : ∀ p, matchesAt d p (u p) ∧ ‖u p‖ ≤ Real.pi) :
    ∑ p, (r^4+‖u p‖^4)*‖raw (envelope d r) p‖^2 ≤ vol G * (variance J * r^2) := by
  obtain ⟨i,hi⟩ := h.east
  obtain ⟨j,hj⟩ := h.north
  have ha := raw_second h hr (i:=i) (by simp [hi])
  have hb := raw_second h hr (i:=j) (by simp [hj])
  have hc := raw_mass h hr
  have hp := hr.1
  refine le_trans (Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_right
    (add_le_add le_rfl (zone_norm (hu p).1 (hu p).2 hi hj)) (sq_nonneg _)) ?_
  simp only [add_mul,mul_assoc (16:ℝ),Finset.sum_add_distrib,← Finset.mul_sum]
  refine (add_le_add (mul_le_mul_of_nonneg_left hc (show 0 ≤ r^4 by positivity))
    (mul_le_mul_of_nonneg_left (add_le_add ha hb) (by norm_num))).trans_eq ?_
  unfold variance
  field_simp
  ring

end Holsm
