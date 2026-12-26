module

public import Holsm.Discrepancy

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate

namespace Holsm

variable {G : Type} [AddCommGroup G] [Fintype G]
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

variable {H : Op E} {A : G → Op E} {x : E} {D δ : ℝ}

lemma four_sq_bound (h : ∀ i, ‖A i x‖ ≤ D) :
    ∑ p : AddChar G ℂ, ‖four p A x‖^2 ≤ vol G*D^2 := by
  simp only [four_act,four_parseval]
  simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,vol] using
    Finset.sum_le_sum (s:=Finset.univ) fun i _ => pow_le_pow_left₀ (norm_nonneg _) (h i) 2

omit [FiniteDimensional ℂ E] in
lemma cross_four {V W : G → E} (hv : ∀ i, ‖V i‖ ≤ D) (hw : ∀ i, ‖W i‖ ≤ δ)
    (hd : 0 ≤ D) (he : 0 ≤ δ) :
    ∑ p : AddChar G ℂ, (‖four p V‖ * ‖four p W‖) ≤ vol G * (D*δ) := by
  have ht (X : G → E) (R : ℝ) (hx : ∀ i, ‖X i‖ ≤ R) :
      ∑ p : AddChar G ℂ, ‖four p X‖^2 ≤ vol G*R^2 := by
    rw [four_parseval]
    simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,vol] using
      Finset.sum_le_sum (s:=Finset.univ) fun i _ => pow_le_pow_left₀ (norm_nonneg _) (hx i) 2
  have hp := vol_pos G
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  exact (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun p => ‖four p V‖)
    (fun p => ‖four p W‖)).trans ((mul_le_mul (ht V D hv) (ht W δ hw) (by positivity)
      (by positivity)).trans_eq (by ring))

omit [FiniteDimensional ℂ E] in
lemma inner_diff (x y z : E) : |(⟪x,y⟫_ℂ).re - (⟪x,z⟫_ℂ).re| ≤ ‖x‖*‖y-z‖ := by
  rw [← Complex.sub_re,← inner_sub_right]
  exact (Complex.abs_re_le_norm _).trans (norm_inner_le_norm ..)

omit [FiniteDimensional ℂ E] [InnerProductSpace ℂ E] in
lemma norm_sq_diff (x y : E) : |‖x‖^2 - ‖y‖^2| ≤ (‖x‖+‖y‖)*‖x-y‖ := by
  rw [sq_sub_sq,abs_mul,abs_of_nonneg (by positivity : 0 ≤ ‖x‖+‖y‖)]
  exact mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le ..) (by positivity)

variable {f : ℝ → ℂ} {r : ℝ}

lemma disc_cross (h : IsSelfAdjoint H)
    (hy : ∀ i, ‖A i x‖ ≤ D) (hu : ∀ i, ‖discrepancy h f r (A i) x‖ ≤ δ)
    (hd : 0 ≤ D) (he : 0 ≤ δ) :
    ∑ p : AddChar G ℂ, ‖four p A x‖ * ‖discrepancy h f r (four p A) x‖ ≤ vol G*(D*δ) := by
  simp only [disc_four,four_act]
  exact cross_four hy hu hd he

lemma disc_squared (h : IsSelfAdjoint H)
    (hy : ∀ i, ‖A i x‖ ≤ D) (hu : ∀ i, ‖discrepancy h f r (A i) x‖ ≤ δ)
    (hd : 0 ≤ D) (he : 0 ≤ δ) (hf : ∀ z, ‖f z‖ ≤ 1) :
    ∑ p : AddChar G ℂ, |‖mult h f r (four p A) x‖^2 -
      ‖diag h (fun t => f (t/r)) (four p A x)‖^2| ≤ vol G*(2*D*δ+δ^2) := by
  let Z := fun p : AddChar G ℂ => discrepancy h f r (four p A) x
  have hZ (p) : ‖mult h f r (four p A) x‖ + ‖diag h (fun t => f (t/r)) (four p A x)‖ ≤
      2*‖four p A x‖ + ‖Z p‖ := by
    let L := diag h (fun t => f (t/r))
    have hh : ‖L (four p A x)‖ ≤ ‖four p A x‖ :=
      (L.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _)
        (diag_bound h zero_le_one (fun i => hf _)))
    have hh' : ‖mult h f r (four p A) x‖ - ‖L (four p A x)‖ ≤ ‖Z p‖ := norm_sub_norm_le ..
    unfold L at *
    linarith
  have hs : ∑ p, ‖Z p‖^2 ≤ vol G * (δ*δ) := by
    simp only [Z,disc_four]
    simpa only [sq] using cross_four hu hu he he
  refine (Finset.sum_le_sum (s:=Finset.univ) (fun p _ => (norm_sq_diff ..).trans
    (mul_le_mul_of_nonneg_right (hZ p) (norm_nonneg _)))).trans ?_
  change ∑ p, (2*‖four p A x‖ + ‖Z p‖)*‖Z p‖ ≤ _
  simp only [add_mul,mul_assoc,Finset.sum_add_distrib,← Finset.mul_sum]
  have hh : ∑ p, ‖four p A x‖ * ‖Z p‖ ≤ vol G*(D*δ) := disc_cross h hy hu hd he
  simp only [sq] at hs ⊢
  linarith

end Holsm
