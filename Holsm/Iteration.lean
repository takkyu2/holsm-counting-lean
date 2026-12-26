module

public import Holsm.Descent

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate
open ContinuousLinearMap

namespace Holsm

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
variable {ι : Type*} [Fintype ι] {A B : ι → Op E} {R S : ℝ} {x : E}

def iter (A : ι → Op E) : ℕ → (E → ℝ) → E → ℝ
  | 0, F, x => F x
  | n+1, F, x => ∑ i, iter A n F (A i x)

def mass (A : ι → Op E) (n : ℕ) (x : E) := iter A n (fun w => ‖w‖^2) x

omit [FiniteDimensional ℂ E] in
lemma mass_zero (A : ι → Op E) (x : E) : mass A 0 x = ‖x‖^2 := rfl

omit [FiniteDimensional ℂ E] in
lemma mass_succ (A : ι → Op E) (n : ℕ) (x : E) :
    mass A (n+1) x = ∑ i, mass A n (A i x) := by rw [mass,iter]; rfl

omit [FiniteDimensional ℂ E] in
lemma mass_nonneg (A : ι → Op E) (n : ℕ) (x : E) : 0 ≤ mass A n x := by
  induction n generalizing x with
  | zero => exact sq_nonneg _
  | succ n ih => rw [mass_succ]; exact Finset.sum_nonneg fun _ _ => ih _

lemma recurrence (ha : rowBound A R) {t : ℝ} (ht : 0 ≤ t) (n : ℕ) (x : E) :
    (2*t-R)*mass A (n+1) x - t^2*mass A n x ≤ mass A (n+2) x := by
  induction n generalizing x with
  | zero => exact gram_tangent ha x ht
  | succ n ih =>
    rw [mass_succ A (n+1),mass_succ A n,mass_succ A (n+2),Finset.mul_sum,Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum fun i _ => ih _

lemma step_lower (ha : rowBound A R) (hr : 0 ≤ R) (hx : S * ‖x‖^2 ≤ weight A x)
    {n : ℕ} (hn : n * R ≤ S) : (S-n*R)*mass A n x ≤ mass A (n+1) x := by
  induction n with
  | zero =>
    rw [Nat.cast_zero,zero_mul,sub_zero]
    exact hx
  | succ n ih =>
    push_cast at hn ⊢
    have ht : n*R ≤ S := by linarith
    refine le_trans ?_ (recurrence ha (sub_nonneg.mpr ht) n x)
    linarith only [mul_le_mul_of_nonneg_left (ih ht) (sub_nonneg.mpr ht)]

lemma exponential_mass (ha : rowBound A R) (hr : 0 ≤ R) (hx : S * ‖x‖^2 ≤ weight A x)
    {n : ℕ} (hn : n * R ≤ S/2) : (S/2)^n * ‖x‖^2 ≤ mass A n x := by
  induction n with
  | zero => rw [pow_zero,one_mul,mass_zero]
  | succ n ih =>
    push_cast at hn
    have ht : n*R ≤ S/2 := by linarith
    have hs := (mul_nonneg (Nat.cast_nonneg n) hr).trans ht
    rw [pow_succ',mul_assoc]
    exact (mul_le_mul_of_nonneg_left (ih ht) hs).trans
      ((mul_le_mul_of_nonneg_right (by linarith : S/2 ≤ S-n*R) (mass_nonneg ..)).trans
        (step_lower ha hr hx (by linarith)))

variable {H : Op E} {a b e : ℝ}
lemma load_bound (h : PositiveH H) (ht : ∀ i, transfer H (A i) (Icc a b))
    (hrow : rowBound A R) (hr : 0 ≤ R) (ha : 0 ≤ a) {n : ℕ} (he : e < n*a)
    (hx : x ∈ levels H (Iic e)) (m : ℕ) : mass (star A) m x ≤ (n * R)^m * ‖x‖^2 := by
  induction m generalizing x e with
  | zero => rw [mass_zero,pow_zero,one_mul]
  | succ m ih =>
    rw [mass_succ,pow_succ,mul_assoc]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (lowering_bound h ht hrow hr he hx) (by positivity))
    rw [weight,Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => ih (e:=e-a) (by linarith) ((ht i).down h.1 hx)

def overlap (A : ι → Op E) (n : ℕ) (x y : E) : ℝ := iter A n (fun w => ‖⟪y,w⟫_ℂ‖^2) x

omit [FiniteDimensional ℂ E] in
lemma overlap_succ (A : ι → Op E) (n : ℕ) (x y : E) :
    overlap A (n+1) x y = ∑ i, overlap A n (A i x) y := by rw [overlap,iter]; rfl

lemma overlap_rev (A : ι → Op E) (n : ℕ) (x y : E) :
    overlap A (n+1) x y = ∑ i, overlap A n x (star (A i) y) := by
  induction n generalizing x with
  | zero =>
    rw [overlap_succ]
    simp only [overlap,iter,star_eq_adjoint,adjoint_inner_left]
  | succ n ih =>
    rw [overlap_succ]
    simp only [ih]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => (overlap_succ ..).symm

lemma overlap_le (A : ι → Op E) (n : ℕ) (x y : E) :
    overlap A n x y ≤ mass (star A) n y * ‖x‖^2 := by
  induction n generalizing y with
  | zero =>
    rw [mass_zero,← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm ..) _
  | succ n ih =>
    rw [overlap_rev,mass_succ,Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ => ih _

end Holsm
