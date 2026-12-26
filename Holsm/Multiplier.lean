module

public import Holsm.Levels
public import Holsm.Ramp
public import Holsm.Damped
public import Holsm.Smooth

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate
open ContinuousLinearMap

namespace Holsm

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
variable {H K A B U : Op E} {f g : ℝ → ℂ} {x y : E} {e d r a b : ℝ}

lemma line_apply (h : IsSelfAdjoint H) (i : Idx E) (x : E) :
    line h i x = ⟪basisH h i,x⟫_ℂ • basisH h i := InnerProductSpace.rankOne_apply ..

lemma line_eig (h : IsSelfAdjoint H) (i : Idx E) (x : E) :
    H (line h i x) = (ev h i : ℂ) • line h i x := by
  rw [line_apply,map_smul,apply_basis,smul_comm]

lemma line_sum (h : IsSelfAdjoint H) : ∑ i, line h i = 1 := by
  ext x
  rw [sum_apply]
  simp only [line_apply]
  exact basis_expand h _

lemma line_star (h : IsSelfAdjoint H) (i : Idx E) : star (line h i) = line h i := by
  ext x
  apply basis_ext h
  intro j
  rw [star_eq_adjoint,adjoint_inner_right,line_apply,line_apply,inner_smul_left,
    inner_smul_right,inner_conj_symm,mul_comm]

lemma sandwich (h : IsSelfAdjoint H) (A : Op E) :
    ∑ k : Idx E × Idx E, line h k.1 * A * line h k.2 = A := by
  rw [Fintype.sum_prod_type]
  simp only [← Finset.sum_mul,← Finset.mul_sum,line_sum,mul_one,one_mul]

lemma mult_elem (h : IsSelfAdjoint H) (f : ℝ → ℂ) (r : ℝ) (A : Op E)
    (hx : H x = (e:ℂ) • x) (hy : H y = (d:ℂ) • y) :
    ⟪y,mult h f r A x⟫_ℂ = f ((d-e)/r) * ⟪y,A x⟫_ℂ := by
  conv_rhs => rw [← sandwich h A]
  rw [mult,sum_apply,sum_apply,inner_sum,inner_sum,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [smul_apply,inner_smul_right,eval_mul,eval_mul]
  by_cases hd : ev h k.1 = d
  · by_cases he : ev h k.2 = e
    · rw [gapAt,hd,he]
    · simp [line_apply,level_orth h (apply_basis h k.2) hx he]
  · rw [level_orth h hy (line_eig ..) (Ne.symm hd),mul_zero,mul_zero]

lemma mult_ext (h : IsSelfAdjoint H)
    (he : ∀ i j, ⟪basisH h i,A (basisH h j)⟫_ℂ = ⟪basisH h i,B (basisH h j)⟫_ℂ) : A = B := by
  ext x
  conv_lhs => rw [← basis_expand h x]
  conv_rhs => rw [← basis_expand h x]
  simp only [map_sum,map_smul]
  exact Finset.sum_congr rfl fun j _ => congrArg _ (basis_ext h fun i => he i j)

lemma mult_transfer (h : IsSelfAdjoint H) (hw : WindowFn f a b) (hr : 0 < r) (A : Op E) :
    transfer H (mult h f r A) (Icc (a*r) (b*r)) := by
  intro e d x y hx hy ht
  rw [mult_elem h f r A hx hy,hw.2.2.1 _ (fun hs =>
    ht ⟨(le_div_iff₀ hr).mp hs.1,(div_le_iff₀ hr).mp hs.2⟩),zero_mul]

lemma rot_eig (hx : H x = (e:ℂ) • x) (t : ℝ) :
    rot H t x = phase e t • x := by
  by_cases hz : x = 0
  · simp [hz]
  let X : Op E := InnerProductSpace.rankOne ℂ x x
  have hX : X * (e • (1:Op E)) = H * X := by
    ext y
    rw [eval_mul,eval_mul,smul_apply,show (1:Op E) y = y from rfl,
      ← Complex.coe_smul,map_smul]
    unfold X
    rw [InnerProductSpace.rankOne_apply,map_smul,hx,smul_comm]
  have he := congrArg (fun U : Op E => U x) (rot_cov hX t)
  change (X * rot (e • (1:Op E)) t) x = (rot H t * X) x at he
  rw [rot_scalar,eval_mul,eval_mul,smul_apply,show (1:Op E) x = x from rfl,map_smul,
    show X x = ⟪x,x⟫_ℂ • x from rfl,map_smul,smul_comm,mul_comm t] at he
  exact smul_right_injective _ (inner_self_ne_zero.mpr hz) he.symm

lemma evo_elem (h : IsSelfAdjoint H) (A : Op E) (t : ℝ)
    (hx : H x = (e:ℂ) • x) (hy : H y = (d:ℂ) • y) :
    ⟪y,evolve (Complex.I • H) A t x⟫_ℂ = phase (d-e) t * ⟪y,A x⟫_ℂ := by
  rw [evo_rot h.star_eq,eval_mul,eval_mul,← adjoint_inner_left,← star_eq_adjoint,
    rot_star h.star_eq,rot_eig hx,rot_eig hy,map_smul,inner_smul_left,inner_smul_right,
    ← phase_neg,neg_neg,← mul_assoc]
  simp only [phase,← Complex.exp_add]
  push_cast
  ring_nf

lemma mult_osc (h : IsSelfAdjoint H) (A : Op E) (r t : ℝ) :
    mult h (fun z => phase z t) r A = evolve (Complex.I • H) A (t/r) := by
  apply mult_ext h
  intro i j
  rw [mult_elem h _ r A (apply_basis h j) (apply_basis h i),
    evo_elem h A _ (apply_basis h j) (apply_basis h i)]
  simp only [phase,div_mul_eq_mul_div,mul_div_assoc]

lemma mult_cov (h : IsSelfAdjoint H) (hu : Commute U H) (ha : U * A = B * U)
    (f : ℝ → ℂ) (r : ℝ) : U * mult h f r A = mult h f r B * U := by
  apply mult_ext h
  intro i j
  have hS : Commute H (star U) := by
    change H * star U = star U * H
    simpa only [star_mul,h.star_eq] using congrArg star hu.eq
  have he {Y : Op E} (hy : Commute H Y) (k : Idx E) :
      H (Y (basisH h k)) = (ev h k:ℂ) • Y (basisH h k) := by
    rw [← eval_mul,hy.eq,eval_mul,apply_basis,map_smul]
  rw [eval_mul,eval_mul,← adjoint_inner_left,← star_eq_adjoint,
    mult_elem h _ r A (apply_basis h j) (he hS i),
    mult_elem h _ r B (he hu.symm j) (apply_basis h i),star_eq_adjoint,adjoint_inner_left,
    ← eval_mul,ha,eval_mul]

lemma mult_comm (h : IsSelfAdjoint H) (hu : Commute U H) (ha : Commute U A)
    (f : ℝ → ℂ) (r : ℝ) : Commute U (mult h f r A) := mult_cov h hu ha.eq f r

def multL (h : IsSelfAdjoint H) (f : ℝ → ℂ) (r : ℝ) : Op E →ₗ[ℂ] Op E where
  toFun := mult h f r
  map_add' A B := by simp [mult,mul_add,add_mul,smul_add,Finset.sum_add_distrib]
  map_smul' c A := by
    simp only [mult,RingHom.id_apply,mul_smul_comm,smul_mul_assoc,Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => smul_comm ..

lemma mult_apply (h : IsSelfAdjoint H) (f : ℝ → ℂ) (r : ℝ) (A : Op E) :
    multL h f r A = mult h f r A := rfl

lemma mult_star (h : IsSelfAdjoint H) (f : ℝ → ℂ) (r : ℝ) (A : Op E) :
    star (mult h f r A) = mult h (fun z => conj (f (-z))) r (star A) := by
  apply mult_ext h
  intro i j
  rw [star_eq_adjoint,adjoint_inner_right,← inner_conj_symm,mult_elem h _ r A
    (apply_basis h i) (apply_basis h j),mult_elem h _ _ _ (apply_basis h j) (apply_basis h i),
    star_eq_adjoint,adjoint_inner_right,map_mul,inner_conj_symm,← neg_div,neg_sub]

end Holsm
