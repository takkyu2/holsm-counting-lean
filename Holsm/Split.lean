module

public import Holsm.Momentum

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate

namespace Holsm

variable {A : Type*} [CStarAlgebra A] {T : ℝ} {K J X Y Z U V : A}

def rotated (T : ℝ) (k : ℕ) (K X : A) (t : ℝ) :=
  rot X t * rot (smear T (Complex.I • K) X k) (-t)

lemma rotated_mem (hk : star K = K) (hx : star X = X) (T : ℝ) (k : ℕ) (t : ℝ) :
    rotated T k K X t ∈ unitary A :=
  mul_mem (rot_mem hx _) (rot_mem (smear_star (iskew hk) hx _ _) _)

lemma rotated_cont (T : ℝ) (k : ℕ) (K X : A) : Continuous (rotated T k K X) :=
  (rot_cont _).mul ((rot_cont _).comp continuous_id.neg)

@[simp] lemma rotated_zero (T : ℝ) (k : ℕ) (K X : A) : rotated T k K X 0 = 1 := by
  simp [rotated]

lemma rotated_cov (hg : U*K=J*U) (hx : U*X=Y*U) (T : ℝ) (k : ℕ) (t : ℝ) :
    U * rotated T k K X t = rotated T k J Y t * U := by
  have he : U * (Complex.I • K) = (Complex.I • J) * U := by
    rw [mul_smul_comm,hg,smul_mul_assoc]
  rw [rotated,rotated,← mul_assoc,rot_cov hx,mul_assoc,rot_cov (smear_cov he hx _ _),mul_assoc]

lemma rotated_comm (hg : Commute U K) (hx : Commute U X) (T : ℝ) (k : ℕ) (t : ℝ) :
    Commute U (rotated T k K X t) :=
  rotated_cov hg.eq hx.eq T k t

lemma separated_comm (hkj : Commute K J) (hky : Commute K Y) (hxj : Commute X J)
    (hxy : Commute X Y) (T : ℝ) (k : ℕ) (t : ℝ) :
    Commute (rotated T k K X t) (rotated T k J Y t) :=
  rotated_comm (rotated_comm hkj.symm hxj.symm T k t).symm
    (rotated_comm hky.symm hxy.symm T k t).symm T k t

lemma smear_restrict (hj : star J = -J) (hc : Commute K J) (hx : Commute J X)
    (T : ℝ) (k : ℕ) : smear T (K+J) X k = smear T K X k := by
  let _ : NormedAlgebra ℚ A := .restrictScalars ℚ ℂ A
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [smear,ih,smear]
    congr 1
    funext s
    have hi := smear_comm hc.symm hx T k
    have he := ((hi.smul_left s).exp_left).eq
    have hj' : NormedSpace.exp (s • -J) = star (NormedSpace.exp (s • J)) := by
      rw [NormedSpace.star_exp,star_smul,star_trivial,hj]
    rw [evolve,evolve,smul_add,neg_add_rev,smul_add,NormedSpace.exp_add_of_commute
      ((hc.smul_left s).smul_right s),NormedSpace.exp_add_of_commute
      ((hc.symm.neg_left.neg_right.smul_left s).smul_right s),
      mul_assoc _ (NormedSpace.exp (s • J)),he,hj']
    simp only [mul_assoc,ucancel (unitary_t hj s)]

lemma split_rotation (hk : star K = K) (hj : star J = J)
    (hz : star Z = Z)
    (hkj : Commute K J) (hky : Commute K Y) (hxj : Commute X J) (hxy : Commute X Y)
    (hkz : Commute K Z) (hjz : Commute J Z) (hxz : Commute X Z) (hyz : Commute Y Z)
    (ht : 0 < T) (k : ℕ) (t : ℝ) :
    rotated T k (K+J) (X+Y+Z) t = rotated T k K X t * rotated T k J Y t := by
  let P := Complex.I • K
  let Q := Complex.I • J
  have hPQ : Commute P Q := (hkj.smul_left _).smul_right _
  have hz' := smear_idle (iskew (X:=K+J) (by rw [star_add,hk,hj]))
    (X:=Z) ((hkz.add_left hjz).smul_left _) ht k
  have hx' : smear T (Complex.I • (K+J)) X k = smear T P X k := by
    rw [smul_add]
    exact smear_restrict (iskew hj) hPQ (hxj.symm.smul_left _) T k
  have hy' : smear T (Complex.I • (K+J)) Y k = smear T Q Y k := by
    rw [smul_add,add_comm]
    exact smear_restrict (iskew hk) hPQ.symm (hky.smul_left _) T k
  have hzP := (smear_comm (hkz.symm.smul_right Complex.I) hxz.symm T k).symm
  have hzQ := (smear_comm (hjz.symm.smul_right Complex.I) hyz.symm T k).symm
  have hY := smear_comm (hky.symm.smul_right Complex.I) hxy.symm T k
  have hJ := smear_comm (hkj.symm.smul_right Complex.I) hxj.symm T k
  have hh := smear_comm (hJ.symm.smul_right Complex.I) hY.symm T k
  rw [rotated,smear_add,smear_add,hz',hx',hy',rot_add (hxz.add_left hyz),rot_add hxy,
    rot_add (hzP.add_left hzQ),← rot_star hz,
    mul_assoc _ (rot Z t),← mul_assoc (rot Z t),
    (rot_comm (rot_comm (hzP.add_left hzQ) (-t)).symm t).eq,rot_add hh]
  simp only [mul_assoc,Unitary.mul_star_self_of_mem (rot_mem hz t),mul_one,rotated]
  rw [← mul_assoc (rot Y t),(rot_comm (rot_comm hY.symm (-t)).symm t).eq,mul_assoc]

lemma separate_energy (hu : U ∈ unitary A) (hc : Commute U V)
    {ι : Type*} [Fintype ι] (X : ι → A)
    (h : ∀ i, Commute U (X i) ∨ Commute V (X i)) :
    Commute V (star U * (∑ i, X i) * U - ∑ i, X i) := by
  rw [Finset.mul_sum,Finset.sum_mul,← Finset.sum_sub_distrib]
  apply Commute.sum_right
  intro i _
  rcases h i with hi|hi
  · rw [mul_assoc,← hi.eq,scancel hu,sub_self]
    exact Commute.zero_right _
  · exact (((ustar_comm hu hc).symm.mul_right hi).mul_right hc.symm).sub_right hi

end Holsm
