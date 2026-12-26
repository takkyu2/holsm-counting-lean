module

public import Holsm.CurrentNorm

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate

namespace Holsm

namespace Ward

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
variable {V : Type} [AddCommGroup V] [Module ℂ V]

def quadratic (F : V → Op E) :=
  ∀ (x y : V) (t : ℝ), F ((t:ℂ) • x + y) =
    (t:ℂ)^2 • F x + F y + (t:ℂ) • (F (x+y) - F x - F y)

lemma quadratic.commutator {U V' : V → Op E} (z : ℂ)
    (ha : ∀ x y, U (x+y) = U x + U y) (hs : ∀ t : ℂ, ∀ x, U (t • x) = t • U x)
    (hb : ∀ x y, V' (x+y) = V' x + V' y) (ht : ∀ t : ℂ, ∀ x, V' (t • x) = t • V' x) :
    quadratic (fun x => z • bracket (star (U x)) (V' x)) := by
  intro x y t
  simp only [ha,hb,hs,ht,bracket,star_add,star_smul,Complex.star_def,Complex.conj_ofReal,
    add_mul,mul_add,smul_mul_assoc,mul_smul_comm,smul_add,smul_sub,smul_smul,sq]
  simp only [mul_comm z (t:ℂ),mul_left_comm z (t:ℂ),mul_assoc _ _ z]
  abel

variable {F : V → Op E} {D t : ℝ} {x y : V}

omit [FiniteDimensional ℂ E] in
lemma quadratic.remainder (h : quadratic F) (ht : t ∈ Ioc (0:ℝ) 1)
    (hx : ‖F x‖ ≤ D) (hy : ‖F y‖ ≤ D) (hp : ‖F (x+y)‖ ≤ D) :
    ‖F ((t:ℂ) • x + y) - (t:ℂ)^2 • F x‖ ≤ 4*D ∧
      ‖F ((t:ℂ) • x + y) - F y‖ ≤ t*(4*D) := by
  have hf : ‖F (x+y) - F x - F y‖ ≤ 3*D :=
    (norm_sub_le ..).trans (by linarith [norm_sub_le (F (x+y)) (F x)])
  have hd := (norm_nonneg _).trans hx
  have hh : ‖(t:ℂ) • (F (x+y)-F x-F y)‖ ≤ t*(3*D) := by
    rw [norm_smul,Complex.norm_real,Real.norm_of_nonneg ht.1.le]
    exact mul_le_mul_of_nonneg_left hf ht.1.le
  rw [h]
  constructor
  · rw [add_assoc,add_sub_cancel_left]
    refine (norm_add_le ..).trans ?_
    linarith only [hy,hh,mul_le_of_le_one_left (by positivity : 0 ≤ 3*D) ht.2]
  · rw [add_right_comm,add_sub_cancel_right]
    refine (norm_add_le ..).trans (le_trans (add_le_add le_rfl hh) ?_)
    rw [norm_smul,norm_pow,Complex.norm_real,Real.norm_of_nonneg ht.1.le]
    have h₂ : t^2 ≤ t := by nlinarith [ht.1,ht.2]
    linarith only [mul_le_mul h₂ hx (norm_nonneg _) ht.1.le]

end Ward

end Holsm
