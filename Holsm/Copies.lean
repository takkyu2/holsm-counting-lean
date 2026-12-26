module

public import Holsm.Reset

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate
open ContinuousLinearMap

namespace Holsm

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
variable {ι : Type} {H : Op E} {φ : ι → Op E →⋆ₐ[ℂ] Op F}

lemma line_reset (h : IsSelfAdjoint H) (a b : Idx E) :
    line h a * resetOp h (basisH h a) b = resetOp h (basisH h a) b := by
  apply ContinuousLinearMap.ext
  intro x
  rw [eval_mul,resetOp,InnerProductSpace.rankOne_apply,map_smul,line_apply]
  simp

lemma Copies.joint (c : Copies φ) (h : IsSelfAdjoint H) {x : F} (hx : ‖x‖ = 1)
    (u : ι → Idx E) (S : Finset ι) :
    ∃ y : F, y ≠ 0 ∧ ∀ i ∈ S, φ i (line h (u i)) y = y := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨x,by intro he; simp [he] at hx,by simp⟩
  | @insert i S hi ih =>
    obtain ⟨y,hy,hz⟩ := ih
    let r := resetOp h (basisH h (u i))
    obtain ⟨j,hj⟩ : ∃ j : Idx E, φ i (r j) y ≠ 0 := by
      by_contra! hn
      have hh := reset_mass (φ:=φ i) h ((basisH h).orthonormal.norm_eq_one (u i)) y
      change ∑ j, ‖φ i (r j) y‖^2 = ‖y‖^2 at hh
      simp [hn] at hh
      exact (sq_pos_of_pos (norm_pos_iff.mpr hy)).ne hh
    refine ⟨_,hj,?_⟩
    intro k hk
    rw [← eval_mul]
    rcases Finset.mem_insert.mp hk with rfl|hk
    · rw [← map_mul,line_reset]
    · have hki : k ≠ i := by rintro rfl; contradiction
      rw [(c k i hki _ _).eq,eval_mul,hz k hk]

lemma line_cross (h : IsSelfAdjoint H) {a b : Idx E} (hab : a ≠ b) :
    line h a * line h b = 0 := by
  apply ContinuousLinearMap.ext
  intro x
  rw [eval_mul,line_apply,line_apply,inner_smul_right,OrthonormalBasis.inner_eq_ite]
  simp [hab]

lemma Copies.eigen [Fintype ι] (c : Copies φ) (h : IsSelfAdjoint H) {x : F} (hx : ‖x‖ = 1) :
    ∃ y : (ι → Idx E) → F, Orthonormal ℂ y ∧ ∀ u i,
      φ i H (y u) = (ev h (u i):ℂ) • y u := by
  classical
  choose z hz he using fun u => c.joint h hx u Finset.univ
  let y u := (‖z u‖:ℂ)⁻¹ • z u
  have hi u i : φ i (line h (u i)) (y u) = y u := by
    unfold y
    rw [map_smul,he u i (Finset.mem_univ _)]
  refine ⟨y,⟨fun u => norm_smul_inv_norm (hz u),?_⟩,?_⟩
  · intro u v huv
    obtain ⟨i,hi'⟩ := Function.ne_iff.mp huv
    have ha : ⟪φ i (line h (u i)) (y u),φ i (line h (v i)) (y v)⟫_ℂ = 0 := by
      rw [← adjoint_inner_right,← star_eq_adjoint,← eval_mul,← map_star,← map_mul,
        line_star,line_cross h hi',map_zero]
      simp
    rwa [hi,hi] at ha
  · intro u i
    have hh : H * line h (u i) = (ev h (u i):ℂ) • line h (u i) :=
      ContinuousLinearMap.ext fun v => line_eig h _ _
    conv_lhs => rw [← hi u i]
    rw [← eval_mul,← map_mul,hh,map_smul (φ i),smul_apply,hi]

end Holsm
