module

public import Holsm.Representation

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate
open Classical
open ContinuousLinearMap

namespace Holsm

namespace Spin

variable {σ ι : Type} [Fintype σ] [DecidableEq σ] [Fintype ι]
variable {A : Model σ ι} {p p' : Period} {J M : ℝ}
variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
variable {I K : Type} [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K]
variable {r : Representation σ F} {X X' Y Y' : Op F} {t : Site}

def sandwich (B : Op F) : Module.End ℂ (Op F) where
  toFun X := star B * X * B
  map_add' X Y := by simp only [mul_add,add_mul]
  map_smul' c X := by simp only [RingHom.id_apply,mul_smul_comm,smul_mul_assoc]

lemma sandwich_eval (B X : Op F) : sandwich B X = star B * X * B := rfl

lemma sandwich_comm (h : Commute X Y) : Commute (sandwich X) (sandwich Y) := by
  change sandwich X * sandwich Y = sandwich Y * sandwich X
  refine LinearMap.ext fun Z => ?_
  change sandwich X (sandwich Y Z) = sandwich Y (sandwich X Z)
  have he : star X * star Y = star Y * star X := by rw [← star_mul,h.eq.symm,star_mul]
  simp only [sandwich_eval,← mul_assoc,he]
  rw [mul_assoc _ Y X,h.eq.symm,mul_assoc _ X Y]

def positive (X : Op F) := ∀ v, (⟪v,X v⟫_ℂ).im = 0 ∧ 0 ≤ (⟪v,X v⟫_ℂ).re

lemma positive_square (X : Op F) : positive (star X * X) := by
  intro v
  rw [eval_mul,star_eq_adjoint,adjoint_inner_right]
  constructor
  · have h := congrArg Complex.im (inner_conj_symm (𝕜:=ℂ) (X v) (X v))
    rw [Complex.conj_im] at h
    linarith
  · exact (sq_nonneg _).trans_eq (inner_self_eq_norm_sq (𝕜:=ℂ) _).symm

lemma positive_sandwich (h : positive X) (Y : Op F) : positive (sandwich Y X) := by
  intro v
  rw [sandwich_eval,eval_mul,eval_mul,star_eq_adjoint,adjoint_inner_right]
  exact h _

structure Operation (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] where
  a : Op E
  b : Op E
  total : star a*a + star b*b = 1

namespace Operation

def act (u : Operation F) := sandwich u.a + sandwich u.b

lemma apply (u : Operation F) (Z : Op F) :
    u.act Z = star u.a * Z * u.a + star u.b * Z * u.b := rfl

lemma unit (u : Operation F) : u.act 1 = 1 := by rw [apply,mul_one,mul_one,u.total]

lemma fixed (u : Operation F) (ha : Commute X u.a) (hb : Commute X u.b) :
    u.act X = X := by
  rw [apply,mul_assoc,ha.eq,mul_assoc _ X,hb.eq,← mul_assoc,← mul_assoc,
    ← add_mul,u.total,one_mul]

lemma pos (u : Operation F) (h : positive X) : positive (u.act X) := by
  intro v
  change (⟪v,(sandwich u.a X + sandwich u.b X) v⟫_ℂ).im = 0 ∧ _
  simp only [act,LinearMap.add_apply,add_apply,inner_add_right,Complex.add_re,Complex.add_im]
  rw [(positive_sandwich h u.a v).1,(positive_sandwich h u.b v).1,add_zero]
  exact ⟨rfl,add_nonneg (positive_sandwich h u.a v).2 (positive_sandwich h u.b v).2⟩

def atPoint (u : Operation (Spins σ I)) (r : Representation σ F) (f : I ↪ Site) : Operation F where
  a := r.π f u.a
  b := r.π f u.b
  total := by rw [← map_star,← map_star,← map_mul,← map_mul,← map_add,u.total,map_one]

variable (u : Operation (Spins σ I))

lemma disjoint (r : Representation σ F) (f g : I ↪ Site) (h : ∀ i j, f i ≠ g j) :
    Commute (u.atPoint r f).act (u.atPoint r g).act := by
  apply Commute.add_left <;> apply Commute.add_right <;> apply sandwich_comm <;>
    exact r.comm f g h _ _

lemma equivariant (f : I ↪ Site) (h : r.Along t X X') :
    r.Along t ((u.atPoint r f).act X) ((u.atPoint r (move t f)).act X') := by
  have hh (Y) := Representation.Along.localOp r f Y t
  exact (((hh u.a).adj.mul h).mul (hh u.a)).add (((hh u.b).adj.mul h).mul (hh u.b))

end Operation

end Spin

end Holsm
