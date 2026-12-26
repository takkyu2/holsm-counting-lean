module

public import Holsm.CayleyStep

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
variable {H Z : Op F}

lemma translated_change (h : IsSelfAdjoint Z) (H : Op F) (t : ℝ) :
    changeOp (Z + ((t:ℂ)*Complex.I) • 1) H = changeOp Z H +
      (2*(t:ℂ)*Complex.I) • (Z * H - H * Z) := by
  simp only [changeOp,star_add,star_smul,star_one,h.star_eq,Complex.star_def,map_mul,
    Complex.conj_ofReal,Complex.conj_I,add_mul,mul_add,mul_one,one_mul,smul_mul_assoc,
    mul_smul_comm]
  module

lemma flip_product (hz : IsSelfAdjoint Z) (hh : IsSelfAdjoint H) (v : F) :
    ⟪v,(H*Z) v⟫_ℂ = conj ⟪v,(Z*H) v⟫_ℂ := by
  have he : H*Z = star (Z*H) := by rw [star_mul,hz.star_eq,hh.star_eq]
  rw [he,star_eq_adjoint,adjoint_inner_right,inner_conj_symm]

lemma zero_variation (hz : IsSelfAdjoint Z) (hh : IsSelfAdjoint H) (v : F)
    (h : ∀ t : ℝ, 0 ≤ energy (changeOp (Z + ((t:ℂ)*Complex.I) • 1) H) v) :
    (⟪v,(Z*H) v⟫_ℂ).im = 0 := by
  let e := energy (changeOp Z H) v
  let b := (⟪v,(Z*H) v⟫_ℂ).im
  have he (t : ℝ) : 0 ≤ e - 4*t*b := by
    have hi := h t
    rw [translated_change hz,energy,add_apply,smul_apply,sub_apply,inner_add_right,
      inner_smul_right,inner_sub_right,flip_product hz hh] at hi
    simp only [Complex.add_re,Complex.sub_re,Complex.mul_re,Complex.mul_im,Complex.sub_im,
      Complex.ofReal_im,Complex.ofReal_re,Complex.I_re,Complex.I_im,Complex.conj_im,Complex.conj_re,
      Complex.re_ofNat,Complex.im_ofNat] at hi
    unfold e b energy
    linarith
  change b = 0
  by_contra hb
  have ht := he ((e+1)/(4*b))
  rw [mul_comm 4 ((e+1)/(4*b)),mul_assoc,div_mul_cancel₀ _ (mul_ne_zero (by norm_num) hb)] at ht
  linarith

lemma local_positive (hh : IsSelfAdjoint H) (X : Op F) (v : F)
    (hz : (⟪v,(star X*X*H) v⟫_ℂ).im = 0) (he : 0 ≤ energy (changeOp X H) v) :
    (⟪X v,bracket H X v⟫_ℂ).im = 0 ∧ 0 ≤ (⟪X v,bracket H X v⟫_ℂ).re := by
  have ha : IsSelfAdjoint (star X*X) := by change star _ = _; simp
  rw [energy,changeOp,sub_apply,sub_apply,add_apply,inner_sub_right,inner_sub_right,
    inner_add_right,flip_product ha hh,Complex.sub_re,Complex.sub_re,Complex.add_re,
    Complex.conj_re] at he
  have hd : ⟪X v,bracket H X v⟫_ℂ = ⟪v,(star X*H*X) v⟫_ℂ - ⟪v,(star X*X*H) v⟫_ℂ := by
    simp only [bracket,sub_apply,eval_mul,star_eq_adjoint,adjoint_inner_right,inner_sub_right]
  have hi : (⟪v,(star X*H*X) v⟫_ℂ).im = 0 := by
    have hs : star (star X*H*X) = star X*H*X := by rw [star_mul,star_mul,hh.star_eq,star_star,mul_assoc]
    have hu : ⟪v,(star X*H*X) v⟫_ℂ = conj ⟪v,(star X*H*X) v⟫_ℂ := by
      rw [inner_conj_symm]
      exact (show IsSelfAdjoint _ from hs).isSymmetric _ _ |>.symm
    have h' := congrArg Complex.im hu
    rw [Complex.conj_im] at h'
    linarith
  rw [hd,Complex.sub_re,Complex.sub_im,hi,hz]
  constructor <;> linarith

/-- A translation-invariant energy density minimizer is a local ground
state. The interaction in this inequality includes *every* crossing bond. -/
theorem Representation.minimum.ground (h : r.minimum A) (f : I ↪ Site) :
    Region.Ground (r.π f) r.v (r.localH A f) := by
  intro B
  refine local_positive (r.local_herm A f) _ _ ?_ (h.change f B)
  apply zero_variation (by change star _ = _; simp) (r.local_herm A f)
  intro t
  have he := h.change f (star B*B + ((t:ℂ)*Complex.I) • 1)
  rwa [map_add,map_mul,map_star,map_smul,map_one] at he

end Spin

end Holsm
