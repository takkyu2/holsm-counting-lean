module

public import Holsm.Micro

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate

namespace Holsm

variable {G : Type} [AddCommGroup G] [Fintype G]

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

def four (p : AddChar G ℂ) (f : G → V) : V :=
  (side G : ℂ)⁻¹ • ∑ x, p (-x) • f x

lemma four_sum (p : AddChar G ℂ) (f : G → V) :
    four p f = ∑ x, ((side G:ℂ)⁻¹ * p (-x)) • f x := by
  simp only [four,Finset.smul_sum,mul_smul]

lemma four_bound (p : AddChar G ℂ) (f : G → V) {B : ℝ} (h : ∀ x, ‖f x‖ ≤ B) :
    ‖four p f‖ ≤ side G*B := by
  have hs := side_pos G
  rw [four,norm_smul,norm_inv,Complex.norm_real,Real.norm_of_nonneg hs.le,inv_mul_le_iff₀ hs,
    ← mul_assoc,← sq,side_sq]
  refine (norm_sum_le ..).trans ?_
  simpa only [norm_smul,AddChar.norm_apply,one_mul,Finset.sum_const,Finset.card_univ,
    nsmul_eq_mul,vol] using (Finset.sum_le_sum (s:=Finset.univ) (fun i _ => h i))

lemma four_map {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
    (L : V →ₗ[ℂ] W) (p : AddChar G ℂ) (f : G → V) :
    L (four p f) = four p (fun i => L (f i)) := by simp only [four,map_smul,map_sum]

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

lemma four_act (p : AddChar G ℂ) (f : G → Op E) (v : E) :
    four p f v = four p (fun x => f x v) := by simp only [four,smul_apply,sum_apply]

lemma four_star (p : AddChar G ℂ) (f : G → Op E) :
    star (four p f) = four (-p) (fun i => star (f i)) := by
  rw [four,four,star_smul,star_sum]
  simp only [star_smul,star_inv₀,Complex.star_def,Complex.conj_ofReal,
    AddChar.neg_apply,AddChar.map_neg_eq_conj]

omit [FiniteDimensional ℂ E] in
lemma four_inner_aux (p : AddChar G ℂ) (f g : G → E) :
    ⟪four p f,four p g⟫_ℂ =
      (vol G:ℂ)⁻¹ * ∑ i, ∑ j, p (i-j) * ⟪f i,g j⟫_ℂ := by
  rw [four,four,inner_smul_left,inner_smul_right,← mul_assoc,map_inv₀,Complex.conj_ofReal,
    ← mul_inv,← sq,← Complex.ofReal_pow,side_sq]
  simp only [sum_inner,inner_sum,inner_smul_left,inner_smul_right,Finset.mul_sum,
    sub_eq_add_neg,AddChar.map_add_eq_mul,mul_assoc,← AddChar.map_neg_eq_conj,neg_neg]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

omit [FiniteDimensional ℂ E] in
lemma four_parseval (f : G → E) :
    ∑ p : AddChar G ℂ, ‖four p f‖^2 = ∑ i, ‖f i‖^2 := by
  classical
  have hh : ∑ p : AddChar G ℂ, ⟪four p f,four p f⟫_ℂ = ∑ i, ⟪f i,f i⟫_ℂ := by
    simp only [four_inner_aux,← Finset.mul_sum]
    rw [Finset.sum_comm]
    conv_lhs =>
      rhs
      arg 2
      ext i
      rw [Finset.sum_comm]
    have hv : (vol G:ℂ) ≠ 0 := by exact_mod_cast (vol_pos G).ne'
    simp only [← Finset.sum_mul,AddChar.sum_apply_eq_ite,sub_eq_zero,ite_mul,zero_mul,
      Finset.sum_ite_eq,Finset.mem_univ,ite_true,← Finset.mul_sum,← Complex.ofReal_natCast]
    exact inv_mul_cancel_left₀ hv _
  have hc := congrArg Complex.re hh
  rw [Complex.re_sum,Complex.re_sum] at hc
  have he (x : E) : (⟪x,x⟫_ℂ).re = ‖x‖^2 := inner_self_eq_norm_sq (𝕜:=ℂ) _
  simpa only [he] using hc

lemma star_parseval (A : G → Op E) (x : E) :
    ∑ p : AddChar G ℂ, ‖star (four p A) x‖^2 = ∑ i, ‖star (A i) x‖^2 := by
  simp only [four_star,four_act]
  exact (Equiv.sum_comp (Equiv.neg _) (fun p : AddChar G ℂ =>
    ‖four p (fun i => star (A i) x)‖^2)).trans (four_parseval _)

end Holsm
