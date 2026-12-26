module

public import Holsm.Tent

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate

namespace Holsm

variable {G : Type} [AddCommGroup G] [Fintype G]

variable {d : G → Plane} {J r t : ℝ} {i j x y : G}

lemma envelope_pos (d : G → Plane) (r : ℝ) (i : G) : 0 ≤ envelope d r i :=
  mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => mul_nonneg (tent_pos ..) (tent_pos ..))

lemma envelope_bound (h : Grid d J) (hr : r ∈ Ioc (0:ℝ) 1) (i : G) :
    envelope d r i ≤ 4*J := by
  have hp := hr.1
  unfold envelope
  calc
    _ ≤ r^2 * ∑ j, tent d r j := mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun j _ =>
        mul_le_of_le_one_right (tent_pos ..) (tent_le _ hp _)) (sq_nonneg _)
    _ ≤ r^2 * (4*J/r^2) := mul_le_mul_of_nonneg_left (tent_sum_upper h hr) (sq_nonneg _)
    _ = _ := by field_simp

lemma envelope_zero (h : Grid d J) (hr : 0 < r) (hx : 1/(8*r) ≤ ‖d x‖) :
    envelope d r x = 0 := by
  unfold envelope
  rw [Finset.sum_eq_zero, mul_zero]
  intro i _
  have hh := h.add (x-i) i
  rw [sub_add_cancel] at hh
  rcases le_total (1/(16*r)) ‖d i‖ with hi|hi
  · rw [tent_zero hr hi,zero_mul]
  have he : 1/(16*r) ≤ ‖d (x-i)‖ := by
    linarith only [hx,hh,hi,show 1/(8*r) = 2*(1/(16*r)) by ring]
  rw [tent_zero hr he,mul_zero]

lemma envelope_support (h : Grid d J) (hr : 0 < r) (hx : 1/r < ‖d x‖) :
    envelope d r x = 0 :=
  envelope_zero h hr (le_trans (by gcongr; linarith) hx.le)

lemma envelope_lip (h : Grid d J) (hr : r ∈ Ioc (0:ℝ) 1) (x y : G) :
    |envelope d r x - envelope d r y| ≤ 64*J*r*‖d (x-y)‖ := by
  have hp := hr.1
  rw [envelope,envelope,← mul_sub,abs_mul,abs_of_nonneg (sq_nonneg _),← Finset.sum_sub_distrib]
  calc
    _ ≤ r^2 * ∑ i, tent d r i * (16*r*‖d (x-y)‖) := by
      refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs ..).trans
        (Finset.sum_le_sum fun i _ => ?_)) (sq_nonneg _)
      rw [← mul_sub,abs_mul,abs_of_nonneg (tent_pos ..)]
      apply mul_le_mul_of_nonneg_left _ (tent_pos ..)
      simpa using tent_change h hp (x-i) (y-i)
    _ ≤ r^2 * (4*J/r^2 * (16*r*‖d (x-y)‖)) := by
      rw [← Finset.sum_mul]; gcongr; exact tent_sum_upper h hr
    _ = _ := by field_simp; ring

lemma envelope_sum (h : Grid d J) (hr : 0 < r) (hu : r ≤ 1/32)
    (hv : 1/r ≤ breadth d) :
    (2048*J)⁻¹^2 / r^2 ≤ ∑ i, envelope d r i := by
  have hj := h.jpos
  simp only [envelope,← Finset.mul_sum]
  rw [Finset.sum_comm]
  have he (j : G) : ∑ i, tent d r j * tent d r (i-j) =
      tent d r j * ∑ i, tent d r i := by
    rw [← Finset.mul_sum]
    exact congrArg (tent d r j * ·) (Equiv.sum_comp (Equiv.subRight j) (tent d r))
  simp_rw [he,← Finset.sum_mul,← sq]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (tent_sum_lower h hr hu hv) 2) (sq_nonneg _))
  exact le_of_eq (by field_simp)

def diffAt (i : G) (f : G → ℝ) (x : G) := f (x+i) - f x

lemma diff_bound (h : Grid d J) (hr : r ∈ Ioc (0:ℝ) 1) (hi : ‖d i‖ ≤ 1) (x : G) :
    |diffAt i (tent d r) x| ≤ 16*r := by
  have hp := hr.1
  unfold diffAt
  refine (tent_change h hp _ _).trans ?_
  rw [add_sub_cancel_left]
  exact mul_le_of_le_one_right (by positivity) hi

lemma diff_id (d : G → Plane) (r : ℝ) (i x : G) :
    diffAt i (diffAt i (envelope d r)) x =
    r^2 * ∑ j, diffAt i (tent d r) j * diffAt i (tent d r) (x-j) := by
  let f := tent d r
  have he (y : G) : diffAt i (envelope d r) y =
      r^2 * ∑ j, f j * diffAt i f (y-j) := by
    simp only [diffAt,envelope,mul_sub,Finset.sum_sub_distrib,f]
    simp_rw [show ∀ j, y-j+i = y+i-j from fun j => by abel]
  have hh : ∑ j, f j * diffAt i f (x+i-j) = ∑ j, f (j+i) * diffAt i f (x-j) := by
    symm
    exact Fintype.sum_equiv (Equiv.addRight i) _ _ fun j => by simp
  rw [diffAt,he,he,hh,← mul_sub,← Finset.sum_sub_distrib]
  exact congrArg (r^2 * ·) (Finset.sum_congr rfl fun _ _ => (sub_mul ..).symm)

end Holsm
