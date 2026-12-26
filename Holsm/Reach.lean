module

public import Holsm.SelectedPair

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate
open Real

namespace Holsm

variable {J r T D t : ℝ}

def jetReach (J T : ℝ) := 65+32*J+rate J 32*T
def reachTime (J r D : ℝ) := r*D/(1+rate J 32)

lemma reach_one (hj : 0 < J) (ht : 0 < T) : 1 ≤ jetReach J T := by
  have hv := rate_pos hj 32
  unfold jetReach
  linarith [mul_pos hv ht]

lemma reach_width (hj : 0 < J) (ht : 0 < T) (hr : r ∈ Ioc (0:ℝ) 1)
    (hd : jetReach J T ≤ r*D) : 1/r ≤ D ∧ 64/r + 32*J ≤ D ∧ rate J 32*T/r ≤ D := by
  have hp := hr.1
  have hv := rate_pos hj 32
  have hn := mul_pos hv ht
  refine ⟨(div_le_iff₀' hp).mpr ((reach_one hj ht).trans hd),?_,?_⟩
  · rw [← le_sub_iff_add_le,div_le_iff₀' hp]
    unfold jetReach at hd
    nlinarith [mul_le_of_le_one_left hj.le hr.2]
  · rw [div_le_iff₀' hp]
    unfold jetReach at hd
    linarith

lemma reach_nonneg (hj : 0 < J) (hr : 0 < r) (hd : 0 ≤ D) : 0 ≤ reachTime J r D := by
  have hv := rate_pos hj 32
  unfold reachTime
  positivity

lemma reach_est (hj : 0 < J) (ht : 0 < T) (hr : r ∈ Ioc (0:ℝ) 1)
    (hd : jetReach J T ≤ r*D) (hu : |t| ≤ (reachTime J r D+T)/r) :
    rate J 32*|t| ≤ 2*D ∧ |t| ≤ (1+T)*D := by
  have hv := rate_pos hj 32
  have hp := hr.1
  obtain ⟨h₁,_,h₃⟩ := reach_width hj ht hr hd
  have hd' := (by positivity : 0 ≤ 1/r).trans h₁
  have he : reachTime J r D/r = D/(1+rate J 32) := by
    unfold reachTime
    field_simp
  rw [add_div,he] at hu
  constructor
  · have hh : rate J 32*(D/(1+rate J 32)) ≤ D := by
      rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
      linarith
    have hm := mul_le_mul_of_nonneg_left hu hv.le
    rw [mul_add,← mul_div_assoc _ T] at hm
    linarith
  · have hh : D/(1+rate J 32) ≤ D := div_le_self hd' (by linarith)
    have hm := mul_le_mul_of_nonneg_left h₁ ht.le
    rw [← mul_div_assoc,mul_one] at hm
    linarith

lemma reach_tail (hj : 0 < J) (hr : 0 < r) (hd : 0 ≤ D) :
    1/(1+reachTime J r D)^16 ≤ (1+rate J 32)^4 * tail r D := by
  have hv := rate_pos hj 32
  have hh := reach_nonneg hj hr hd
  have hx : 1+r*D ≤ (1+rate J 32)*(1+reachTime J r D) := by
    rw [mul_add,mul_one,reachTime,mul_div_cancel₀ _ (by positivity)]
    linarith
  rw [tail,← mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  refine (pow_le_pow_left₀ (by positivity) hx 4).trans ?_
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) (by decide)) (by positivity)

lemma reach_exp (hr : r ∈ Ioc (0:ℝ) 1) (hd : 0 ≤ D) :
    D^4*exp (-8*D) ≤ tail r D := by
  have hp := hr.1
  have hh : D ≤ exp D := by linarith [add_one_le_exp D]
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hd hh 4) (exp_pos _).le).trans ?_
  rw [← exp_nat_mul,← exp_add,show (↑(4:ℕ):ℝ)*D+-8*D = -4*D by norm_num;ring]
  refine (tail_exp hd).trans ?_
  unfold tail
  rw [one_mul]
  exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (by positivity)
    (add_le_add le_rfl (mul_le_of_le_one_left hd hr.2)) _)

end Holsm
