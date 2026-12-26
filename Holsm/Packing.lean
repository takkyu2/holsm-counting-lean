module

public import Holsm.Iteration

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate
open Module

namespace Holsm

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
variable {ι : Type*} [Fintype ι] {A B : ι → Op E} {R S : ℝ} {x : E}
variable {H : Op E} {a b e f : ℝ} {W : Submodule ℂ E}

lemma trace_mass (h : IsSelfAdjoint H) (ht : ∀ i, transfer H (A i) (Icc a b))
    (hw : ∀ i, ∀ y ∈ W, A i y ∈ W) (hx : x ∈ band H W e f) (m : ℕ)
    (S : Submodule ℂ E) (hs : band H W (e+m*a) (f+m*b) ≤ S) :
    mass A m x = ∑ j, overlap A m x (stdOrthonormalBasis ℂ S j) := by
  induction m generalizing x e f with
  | zero =>
    have hxs : x ∈ S := hs (by simpa using hx)
    exact ((stdOrthonormalBasis ℂ S).sum_sq_norm_inner_right (⟨x,hxs⟩ : S)).symm
  | succ m ih =>
    rw [mass_succ]
    simp only [overlap_succ]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ih (e:=e+a) (f:=f+b)
      ⟨(ht i).up h hx.1,hw i _ hx.2⟩ ?_
    push_cast at hs
    rwa [show e+a+m*a = e+((m:ℝ)+1)*a by ring, show f+b+m*b = f+((m:ℝ)+1)*b by ring]

lemma trace_mass_upper (h : PositiveH H) (ht : ∀ i, transfer H (A i) (Icc a b))
    (hrow : rowBound A R) (hr : 0 ≤ R) (ha : 0 ≤ a)
    (hw : ∀ i, ∀ y ∈ W, A i y ∈ W) (hx : x ∈ band H W e f)
    {m n : ℕ} (he : f+m*b < n*a) :
    mass A m x ≤ (finrank ℂ (band H W (e+m*a) (f+m*b)) : ℝ) * ((n*R)^m * ‖x‖^2) := by
  let U := band H W (e+m*a) (f+m*b)
  let v := stdOrthonormalBasis ℂ U
  rw [trace_mass h.1 ht hw hx m U le_rfl]
  refine (Finset.sum_le_sum (g:=fun _ => (n*R)^m * ‖x‖^2) (fun j _ => ?_)).trans_eq
    (by simp [U])
  have hy : (v j : E) ∈ levels H (Iic (f+m*b)) :=
    levels_mono H (Icc_subset_Iic_self) (v j).property.1
  refine (overlap_le ..).trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
  simpa only [Submodule.norm_coe,v.orthonormal.norm_eq_one,one_pow,mul_one] using
    load_bound h ht hrow hr ha he hy m

/-- Exponential state count, within the same reducing sector W.
Neither orthogonality nor statistical independence of the insertions is assumed. -/
theorem packing (h : PositiveH H) (ht : ∀ i, transfer H (A i) (Icc a b))
    (hrow : rowBound A R) (hr : 0 < R) (ha : 0 ≤ a)
    (hw : ∀ i, ∀ y ∈ W, A i y ∈ W) (hx : x ∈ band H W e f) (hz : x ≠ 0)
    {m n : ℕ} (hn : 0 < n) (hm : m ≤ n) (he : f+m*b < n*a)
    (hs : 4 * (n:ℝ) * R * ‖x‖^2 ≤ weight A x) :
    (2:ℝ)^m ≤ finrank ℂ (band H W (e+m*a) (f+m*b)) := by
  have hmn : (m:ℝ)*R ≤ (4*(n:ℝ)*R)/2 := by
    nlinarith [mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hm : (m:ℝ) ≤ n) hr.le]
  have hu := (exponential_mass hrow hr.le hs hmn).trans (trace_mass_upper h ht hrow hr.le ha hw hx he)
  apply le_of_mul_le_mul_right _ (show 0 < ((n:ℝ)*R)^m*‖x‖^2 from by have := norm_pos_iff.mpr hz; positivity)
  rw [← mul_assoc,← mul_pow,show 2*((n:ℝ)*R) = 4*n*R/2 by ring]
  exact hu

end Holsm
