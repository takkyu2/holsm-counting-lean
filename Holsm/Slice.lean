module

public import Holsm.Sector

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate
open Classical
open ContinuousLinearMap

namespace Holsm

namespace Spin

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
variable {W : Submodule ℂ E} {H A B X Y Q : Op E} {N : ℤ}

lemma slice_apply (W : Submodule ℂ E) (X : Op E) (x : W) :
    slice W X x = W.subtypeL.adjoint (X x) := rfl

lemma slice_inner (W : Submodule ℂ E) (X : Op E) (x y : W) :
    ⟪x,slice W X y⟫_ℂ = ⟪(x:E),X y⟫_ℂ := adjoint_inner_right ..

lemma slice_star (W : Submodule ℂ E) (X : Op E) : slice W (star X) = star (slice W X) := by
  apply ContinuousLinearMap.ext
  intro x
  refine ext_inner_left ℂ fun y => ?_
  rw [slice_inner,star_eq_adjoint,star_eq_adjoint,adjoint_inner_right,adjoint_inner_right,
    slice_apply,adjoint_inner_left]
  rfl

lemma slice_norm (W : Submodule ℂ E) (X : Op E) : ‖slice W X‖ ≤ ‖X‖ := by
  have hh : ‖W.subtypeL.adjoint‖ ≤ 1 := by
    rw [adjoint.norm_map]
    exact W.subtypeL.opNorm_le_bound zero_le_one fun _ => by rw [one_mul]; exact le_rfl
  refine (slice W X).opNorm_le_bound (norm_nonneg _) fun x => ?_
  rw [slice_apply]
  exact ((W.subtypeL.adjoint).le_opNorm _).trans
    ((mul_le_of_le_one_left (norm_nonneg _) hh).trans (X.le_opNorm _))

lemma slice_one (W : Submodule ℂ E) : slice W 1 = 1 := by
  apply ContinuousLinearMap.ext
  intro x
  exact ext_inner_left ℂ fun y => slice_inner W 1 y x

lemma slice_herm (W : Submodule ℂ E) (h : IsSelfAdjoint H) : IsSelfAdjoint (slice W H) := by
  change star _ = _
  rw [← slice_star,h.star_eq]

lemma slice_action (h : ∀ x ∈ W, X x ∈ W) (v : W) : (slice W X v:E) = X (v:E) := by
  suffices slice W X v = ⟨X v,h v v.property⟩ from congrArg Subtype.val this
  exact ext_inner_left ℂ fun y => slice_inner W X y v

lemma action (h : Commute Q X) (v : sector Q N) :
    (slice (sector Q N) X v:E) = X (v:E) :=
  slice_action (fun _ hx => sector_map h hx) v

lemma slice_mul (X : Op E) (h : Commute Q Y) (N : ℤ) :
    slice (sector Q N) (X*Y) = slice (sector Q N) X * slice (sector Q N) Y := by
  apply ContinuousLinearMap.ext
  intro v
  rw [eval_mul,slice_apply,slice_apply,action h]
  rfl

lemma slice_mul_left (Y : Op E) (h : Commute Q (star X)) (N : ℤ) :
    slice (sector Q N) (X*Y) = slice (sector Q N) X * slice (sector Q N) Y := by
  apply star_injective
  rw [← slice_star,star_mul,star_mul,slice_mul _ h,slice_star,slice_star]

lemma slice_comm (h : Commute X Y) (hx : Commute Q X) (hy : Commute Q Y) (N : ℤ) :
    Commute (slice (sector Q N) X) (slice (sector Q N) Y) := by
  change _ * _ = _ * _
  rw [← slice_mul _ hy,← slice_mul _ hx,h.eq]

lemma slice_fixed (Q : Op E) (N : ℤ) : slice (sector Q N) Q = (N:ℝ) • 1 := by
  apply ContinuousLinearMap.ext
  intro v
  apply Subtype.ext
  rw [action (Commute.refl Q),sector_iff.mp v.property,← Complex.coe_smul,
    Complex.ofReal_intCast,smul_apply,one_apply_eq_self]
  rfl

lemma slice_rot (h : Commute Q X) (hx : IsSelfAdjoint X) (N : ℤ) (t : ℝ) :
    rot (slice (sector Q N) X) t = slice (sector Q N) (rot X t) := by
  let W := sector Q N
  have hs := slice_herm W hx
  have he (i) : X ((basisH hs i):E) = (ev hs i:ℂ) • (basisH hs i:E) := by
    rw [← action h,apply_basis]
    rfl
  apply ContinuousLinearMap.ext
  intro v
  rw [← basis_expand hs v,map_sum,map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul,map_smul,rot_eig (apply_basis hs i)]
  congr 1
  apply Subtype.ext
  rw [action (rot_comm h.symm t).symm,rot_eig (he i)]
  rfl

end Spin

end Holsm
