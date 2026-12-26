module

public import Holsm.Envelope

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate

namespace Holsm

variable {G : Type} [AddCommGroup G] [Fintype G]

variable {d : G → Plane} {J r t : ℝ} {i j x y : G}

lemma diff_support (h : Grid d J) (hr : r ∈ Ioc (0:ℝ) 1)
    {f : G → ℝ} (hs : ∀ y, t/r < ‖d y‖ → f y = 0)
    (hi : ‖d i‖ ≤ 1) (hx : (t+1)/r < ‖d x‖) : diffAt i f x = 0 := by
  have ha := h.add (x+i) (-i)
  rw [add_neg_cancel_right,h.neg] at ha
  rw [add_div] at hx
  have hu := one_le_one_div hr.1 hr.2
  rw [diffAt,hs _ (by linarith),hs _ (by linarith),sub_zero]

lemma diff_second (h : Grid d J) (hr : r ∈ Ioc (0:ℝ) 1) (hi : ‖d i‖ ≤ 1) (x : G) :
    |diffAt i (diffAt i (envelope d r)) x| ≤ 2304*J*r^2 := by
  have hp := hr.1
  have ht (y : G) (hy : 1/r < ‖d y‖) : tent d r y = 0 :=
    tent_zero hp (le_trans (by gcongr; linarith) hy.le)
  rw [diff_id,abs_mul,abs_of_nonneg (sq_nonneg _)]
  refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs ..) (sq_nonneg _)).trans ?_
  refine le_trans (mul_le_mul_of_nonneg_left (h.small_sum hr (t:=1+1) (by norm_num)
    (show 0 ≤ 16*r*(16*r) by positivity) ?_ ?_) (sq_nonneg _)) ?_
  · intro j hj
    rw [diff_support h hr ht hi hj,zero_mul,abs_zero]
  · intro j
    rw [abs_mul]
    exact mul_le_mul (diff_bound h hr hi _) (diff_bound h hr hi _) (abs_nonneg _) (by positivity)
  · exact le_of_eq (by field_simp; ring)

lemma envelope_squares (h : Grid d J) (hr : r ∈ Ioc (0:ℝ) 1) :
    ∑ x, |envelope d r x|^2 ≤ 64*J^3/r^2 := by
  have hb := h.small_sum hr zero_le_one (sq_nonneg (4*J))
    (f:=fun i => |envelope d r i|^2) (fun i hi => by simp [envelope_support h hr.1 hi])
    (fun i => pow_le_pow_left₀ (abs_nonneg _) (by
      rw [abs_of_nonneg (envelope_pos ..)]; exact envelope_bound h hr _) _)
  exact hb.trans_eq (by ring)

def diffConst (J : ℝ) := 16*2304^2*J^3

lemma second_squares (h : Grid d J) (hr : r ∈ Ioc (0:ℝ) 1) (hi : ‖d i‖ ≤ 1) :
    ∑ x, |diffAt i (diffAt i (envelope d r)) x|^2 ≤ diffConst J * r^2 := by
  have hs (x) (hx : (1+1+1)/r < ‖d x‖) : diffAt i (diffAt i (envelope d r)) x = 0 :=
    diff_support h hr (fun _ hy => diff_support h hr (fun _ => envelope_support h hr.1) hi hy)
      hi hx
  have hh := h.small_sum hr (t:=1+1+1) (by norm_num) (sq_nonneg (2304*J*r^2))
    (f:=fun j => |diffAt i (diffAt i (envelope d r)) j|^2)
    (fun j hj => by simp [hs j hj]) (fun j =>
      pow_le_pow_left₀ (abs_nonneg _) (diff_second h hr hi j) _)
  have hp := hr.1
  exact hh.trans_eq (by unfold diffConst; field_simp; ring)

end Holsm
