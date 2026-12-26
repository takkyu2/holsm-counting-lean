module

public import Holsm.Combination

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate

namespace Holsm

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

variable {X Y Z W A D F : Op E} {a b M d η δ : ℝ}

lemma contract_product (hx : ‖X‖ ≤ 1) (hy : ‖Y‖ ≤ 1) : ‖X*Y‖ ≤ 1 :=
  (norm_mul_le ..).trans ((mul_le_of_le_one_left (norm_nonneg _) hx).trans hy)

lemma contract_bracket (hx : ‖X‖ ≤ 1) (hy : ‖Y‖ ≤ 1)
    (ha : ‖bracket X A‖ ≤ a) (hb : ‖bracket Y A‖ ≤ b) :
    ‖bracket (X*Y) A‖ ≤ a+b := by
  rw [show bracket (X*Y) A = bracket X A * Y + X * bracket Y A by unfold bracket; noncomm_ring]
  exact (norm_add_le ..).trans (add_le_add
    ((norm_mul_le ..).trans ((mul_le_of_le_one_right (norm_nonneg _) hy).trans ha))
    ((norm_mul_le ..).trans ((mul_le_of_le_one_left (norm_nonneg _) hx).trans hb)))

lemma move_first (hx : ‖X‖ ≤ 1) (hy : ‖Y‖ ≤ 1)
    (ha : ‖bracket X Z‖ ≤ a) (hb : ‖bracket Y Z‖ ≤ a) :
    ‖X*(Y*Z) - Z*(X*Y)‖ ≤ 2*a := by
  rw [← mul_assoc,two_mul]
  exact contract_bracket hx hy ha hb

lemma move_middle (hz : ‖Z‖ ≤ 1)
    (ha : ‖bracket X Y‖ ≤ a) :
    ‖X*(Y*Z) - Y*(X*Z)‖ ≤ 2*a := by
  rw [← mul_assoc,← mul_assoc,← sub_mul]
  refine (norm_mul_le ..).trans ((mul_le_of_le_one_right (norm_nonneg _) hz).trans ?_)
  change ‖bracket X Y‖ ≤ _
  linarith [norm_nonneg (bracket X Y)]

omit [FiniteDimensional ℂ E] in
lemma energy_contract_diff (hx : ‖X‖ ≤ 1) (hy : ‖Y‖ ≤ 1) (hD : ‖D‖ ≤ M)
    (h : ‖X-Y‖ ≤ η) (v : E) :
    energy D (X v) - energy D (Y v) ≤ 2*M*η*‖v‖^2 := by
  have he : energy D (X v) - energy D (Y v) =
      (⟪(X-Y) v, D (X v)⟫_ℂ).re + (⟪Y v,D ((X-Y) v)⟫_ℂ).re := by
    simp only [energy,sub_apply,map_sub,inner_sub_left,inner_sub_right,Complex.sub_re]
    ring
  have hd := (norm_nonneg _).trans hD
  have hn := (norm_nonneg _).trans h
  have hb := ((X-Y).le_opNorm v).trans (mul_le_mul_of_nonneg_right h (norm_nonneg _))
  have hh (u w : E) : (⟪u,D w⟫_ℂ).re ≤ ‖u‖ * (M*‖w‖) :=
    (Complex.re_le_norm _).trans ((norm_inner_le_norm ..).trans
      (mul_le_mul_of_nonneg_left ((D.le_opNorm _).trans
        (mul_le_mul_of_nonneg_right hD (norm_nonneg _))) (norm_nonneg _)))
  rw [he]
  refine (add_le_add (hh _ _) (hh _ _)).trans ?_
  exact (add_le_add (mul_le_mul hb (mul_le_mul_of_nonneg_left (act_contract hx v) hd)
    (by positivity) (by positivity))
    (mul_le_mul (act_contract hy v) (mul_le_mul_of_nonneg_left hb hd)
      (by positivity) (norm_nonneg _))).trans_eq (by ring)

omit [FiniteDimensional ℂ E] in
lemma contract_norm_diff (hx : ‖X‖ ≤ 1) (hy : ‖Y‖ ≤ 1)
    (h : ‖X-Y‖ ≤ η) (v : E) : ‖X v‖^2 - ‖Y v‖^2 ≤ 2*η*‖v‖^2 := by
  rw [sq_sub_sq]
  have hb : ‖X v‖ - ‖Y v‖ ≤ η * ‖v‖ := by
    refine (norm_sub_norm_le ..).trans ?_
    exact ((X-Y).le_opNorm v).trans (mul_le_mul_of_nonneg_right h (norm_nonneg _))
  have ht : ‖X v‖ + ‖Y v‖ ≤ 2 * ‖v‖ := by
    rw [two_mul]; exact add_le_add (act_contract hx v) (act_contract hy v)
  have hn := (norm_nonneg _).trans h
  rw [mul_comm]
  exact (mul_le_mul hb ht (by positivity) (by positivity)).trans_eq (by ring)

omit [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] in
lemma control_square (x y : E) (hc : ‖x-y‖ ≤ b) : ‖x‖^2 ≤ 2*‖y‖^2 + 2*b^2 := by
  have he := (norm_sub_norm_le x y).trans hc
  have hn := (norm_nonneg _).trans hc
  nlinarith [sq_nonneg (‖y‖-b), norm_nonneg x, norm_nonneg y]

/-- A simultaneous detector can be commuted past a creation operator.
All errors here multiply the norm of its input, even if the creation
operator has no uniform operator norm. -/
lemma through (hx : ‖X‖ ≤ 1) (hy : ‖Y‖ ≤ 1) (hD : ‖D‖ ≤ M) (hd : 0 < d)
    (h : ‖X-Y‖ ≤ η) (hlo : ∀ v : E, d*‖Y v‖^2 ≤ energy D (Y v))
    (ha : ∀ v : E, energy D v ≤ ‖A v‖^2 + d/2*‖v‖^2) (hc : ‖bracket X A‖ ≤ δ)
    (v : E) :
    d/4*‖X v‖^2 ≤ ‖X (A v)‖^2 + ((M+d)*η + δ^2)*‖v‖^2 := by
  have he := energy_contract_diff hy hx hD ((norm_sub_rev Y X).le.trans h) v
  have hn := contract_norm_diff hx hy h v
  have hs : ‖A (X v) - X (A v)‖ ≤ δ*‖v‖ := by
    rw [norm_sub_rev]
    exact ((bracket X A).le_opNorm v).trans (mul_le_mul_of_nonneg_right hc (norm_nonneg _))
  have ht := control_square _ _ hs
  linear_combination he/2 + d/2*hn + hlo v/2 + ha (X v)/2 + ht/2

end Holsm
