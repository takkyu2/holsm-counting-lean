module

public import Holsm.Lattice

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate
open Real

namespace Holsm

def tail (r d : ℝ) := 1 / (1+r*d)^4

variable {r a b : ℝ}
lemma tail_pos (hr : 0 < r) (ha : 0 ≤ a) : 0 < tail r a := by unfold tail; positivity
lemma tail_le_one (hr : 0 < r) (ha : 0 ≤ a) : tail r a ≤ 1 := by
  unfold tail
  exact div_le_self zero_le_one (one_le_pow₀ (le_add_of_nonneg_right (mul_nonneg hr.le ha)))

lemma tail_step (hr : 0 < r) (ha : 0 ≤ a) (ht : 6/r < a) : tail r a ≤ tail (r/2) a / 8 := by
  have hh := (div_lt_iff₀ hr).mp ht
  have h1 : 7/4*(1+r/2*a) ≤ 1+r*a := by linarith
  unfold tail
  rw [div_div,div_le_div_iff₀ (by positivity) (by positivity)]
  have h2 := pow_le_pow_left₀ (by positivity) h1 4
  rw [mul_pow] at h2
  linarith only [h2,show 0 ≤ (1+r/2*a)^4 from by positivity]

lemma tail_anti (hr : 0 < r) (ha : 0 ≤ a) (h : a ≤ b) : tail r b ≤ tail r a := by
  unfold tail; gcongr

lemma tail_exp (ha : 0 ≤ a) : exp (-4*a) ≤ tail 1 a := by
  rw [show -4*a = -(4*a) by ring,exp_neg,tail,one_mul,one_div,← Nat.cast_ofNat (n:=4),
    exp_nat_mul,inv_le_inv₀ (by positivity) (by positivity)]
  exact pow_le_pow_left₀ (by positivity) (by linarith [add_one_le_exp a]) _

variable {G : Type} [AddCommGroup G] [Fintype G]
variable {d : G → Plane} {J : ℝ}

lemma sum_tail_step (h : Grid d J) (x : G) (hr : 0 < r) (hr' : r ≤ 1) :
    ∑ i, tail r (sep d x i) ≤ 49*J/r^2 + (∑ i, tail (r/2) (sep d x i)) / 8 := by
  classical
  have hc := h.upper x (6/r) (by positivity)
  have hc' : ((patch d x (6/r)).card:ℝ) ≤ 49*J/r^2 := by
    refine hc.trans ?_
    have hj := h.jpos
    rw [show 49*J/r^2 = J*(7/r)^2 by ring]
    gcongr
    rw [show 1+6/r = (r+6)/r by field_simp]
    exact div_le_div_of_nonneg_right (by linarith) hr.le
  refine le_trans ?_ (add_le_add hc' le_rfl)
  have he : ((patch d x (6/r)).card:ℝ) =
      ∑ i : G, if sep d x i ≤ 6/r then (1:ℝ) else 0 := by
    rw [← Finset.sum_filter]
    simp [patch]
  rw [he,Finset.sum_div,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  split_ifs with hi
  · exact (tail_le_one hr (sep_nn _ _ _)).trans
      (le_add_of_nonneg_right (div_nonneg (tail_pos (by positivity) (sep_nn _ _ _)).le (by norm_num)))
  · simpa using tail_step hr (sep_nn d x i) (not_le.mp hi)

lemma sum_tail (h : Grid d J) (x : G) (hr : 0 < r) (hr' : r ≤ 1) :
    ∑ i, tail r (sep d x i) ≤ 98*J/r^2 := by
  have hj := h.one
  have hj' := h.jpos
  suffices ∀ n : ℕ, ∀ t : ℝ, 0 < t → t ≤ 1 → vol G * t^2 ≤ 4^n →
      ∑ i, tail t (sep d x i) ≤ 98*J/t^2 by
    obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (vol G*r^2) (by norm_num : (1:ℝ) < 4)
    exact this n r hr hr' hn.le
  intro n
  induction n with
  | zero =>
    intro t ht _ h1
    have hu : ∑ i, tail t (sep d x i) ≤ vol G := by
      unfold vol
      simpa using Finset.sum_le_sum (s:=Finset.univ) (fun i _ => tail_le_one ht (sep_nn d x i))
    exact hu.trans ((le_div_iff₀ (by positivity)).mpr (by linarith [pow_zero (4:ℝ)]))
  | succ n ih =>
    intro t ht ht' h1
    rw [pow_succ (4:ℝ)] at h1
    have hu := ih (t/2) (by positivity) (by linarith) (by linarith only [h1])
    exact (sum_tail_step h x ht ht').trans ((add_le_add le_rfl
      (div_le_div_of_nonneg_right hu (by norm_num : (0:ℝ) ≤ 8))).trans_eq (by field_simp; ring))

lemma sum_exp (h : Grid d J) (x : G) :
    ∑ i, exp (-4*sep d x i) ≤ 98*J := by
  simpa using (Finset.sum_le_sum (s:=Finset.univ) (fun i _ => tail_exp (sep_nn d x i))).trans
    (sum_tail h x zero_lt_one le_rfl)

end Holsm
