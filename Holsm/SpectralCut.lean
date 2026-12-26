module

public import Holsm.Zone
public import Holsm.Selector

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate
open Module

namespace Holsm

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
variable {H : Op E} {I : Set ℝ} {x : E} {b g M : ℝ}

lemma proj_fixed (h : IsSelfAdjoint H) : proj h I x = x ↔ x ∈ levels H I := by
  classical
  constructor
  · intro hx
    exact hx ▸ proj_mem h I x
  · intro hx
    apply basis_ext h
    intro i
    rw [proj,diag_inner]
    by_cases hi : ev h i ∈ I
    · rw [ite_eq_left hi,one_mul]
    rw [levels_orth h hx (apply_basis h i) hi,mul_zero]

lemma proj_proj (h : IsSelfAdjoint H) (I : Set ℝ) : IsStarProjection (proj h I) := by
  refine ⟨?_,proj_star ..⟩
  change proj h I * proj h I = proj h I
  ext x
  exact (proj_fixed h).mpr (proj_mem h I x)

lemma proj_count {G : Type} [AddCommGroup G] [Fintype G] (h : IsSelfAdjoint H) (I : Set ℝ)
    (T : G → Op E) (k : AddChar G ℂ) :
    multiplicity T (proj h I) k = countAt H T k I := by
  have he : fiber T (proj h I) k = inWindow H T k I := by
    ext x
    exact and_congr (proj_fixed h) mom_iff.symm
  rw [multiplicity,he]
  rfl

lemma shifted_diag (h : IsSelfAdjoint H) (M : ℝ) :
    H+(M:ℂ) • 1 = diag h (fun t => ((t+M:ℝ):ℂ)) := by
  simp only [Complex.ofReal_add,diag_add,diag_self,diag_const]

lemma spectral_cut (h : IsSelfAdjoint H) (hM : ‖H‖ ≤ M) (hb : -M ≤ b) (hg : 0 < g)
    (hv : vacant H b g) :
    Cut (H+(M:ℂ) • 1) (proj h (Iic b)) (b+M) g := by
  classical
  have hs : 0 ≤ b+M := by linarith
  refine ⟨proj_proj ..,?_,?_,hs,hg,?_,?_⟩
  · rw [shifted_diag h,diag_real]
  · rw [shifted_diag h]
    change proj h (Iic b) * _ = _ * proj h (Iic b)
    rw [proj,diag_mul,diag_mul]
    simp only [mul_comm]
  · rw [shifted_diag h,proj,diag_mul]
    apply diag_bound h hs
    intro i
    have hi := (abs_le.mp ((ev_abs h i).trans hM)).1
    split
    · rename_i hh
      rw [mul_one,Complex.norm_real,Real.norm_of_nonneg (by linarith)]
      exact add_le_add hh le_rfl
    rw [mul_zero,norm_zero]
    exact hs
  · intro x hx
    rw [shifted_diag h,diag_energy,← spect_const h]
    apply Finset.sum_le_sum
    intro i _
    rcases hv _ ((basisH h).orthonormal.ne_zero i) _ (apply_basis h i) with hi|hi
    · have hh := diag_inner h (fun t => if t ∈ Iic b then 1 else 0) x i
      have hh' : ⟪basisH h i,x⟫_ℂ = 0 := by
        rw [← proj,hx,inner_zero_right,ite_eq_left (show ev h i ∈ Iic b from hi),one_mul] at hh
        exact hh.symm
      simp [hh']
    simp only [Complex.ofReal_re]
    exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)

lemma empty_below {G : Type} [AddCommGroup G] [Fintype G] (h : IsSelfAdjoint H)
    (hM : ‖H‖ ≤ M) (hb : b < -M) (T : G → Op E) (k : AddChar G ℂ) :
    countAt H T k (Iic b) = 0 := by
  have he : inWindow H T k (Iic b) = ⊥ := by
    apply le_bot_iff.mp
    intro x hx
    change x = 0
    apply basis_ext h
    intro i
    rw [inner_zero_right]
    exact levels_orth h hx.1 (apply_basis h i) (not_le.mpr
      (hb.trans_le (abs_le.mp ((ev_abs h i).trans hM)).1))
  rw [countAt,he,finrank_bot]

end Holsm
