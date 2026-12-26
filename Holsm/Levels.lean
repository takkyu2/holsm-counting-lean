module

public import Holsm.Cut

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate
open Module

namespace Holsm

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
variable {H A B : Op E} {I J : Set ℝ} {x y : E} {e f a b : ℝ}

/-- The energy increment has to be in I, on every input level. -/
def transfer (H A : Op E) (I : Set ℝ) :=
  ∀ e f : ℝ, ∀ x y : E, H x = (e:ℂ) • x → H y = (f:ℂ) • y →
    f-e ∉ I → ⟪y,A x⟫_ℂ = 0

lemma apply_basis (h : IsSelfAdjoint H) (i : Idx E) :
    H (basisH h i) = (ev h i : ℂ) • basisH h i :=
  h.isSymmetric.apply_eigenvectorBasis rfl i

omit [FiniteDimensional ℂ E] in
lemma level_mem (he : e ∈ I) (hx : H x = (e:ℂ) • x) : x ∈ levels H I :=
  Submodule.subset_span ⟨e,he,hx⟩

omit [FiniteDimensional ℂ E] in
lemma levels_mono (H : Op E) (hi : I ⊆ J) : levels H I ≤ levels H J := by
  refine Submodule.span_le.mpr ?_
  rintro x ⟨e,he,hx⟩
  exact level_mem (hi he) hx

lemma level_orth (h : IsSelfAdjoint H) (hx : H x = (e:ℂ) • x)
    (hy : H y = (f:ℂ) • y) (hne : e ≠ f) : ⟪x,y⟫_ℂ = 0 := by
  have he : ⟪H x,y⟫_ℂ = ⟪x,H y⟫_ℂ := h.isSymmetric _ _
  rw [hx,hy,inner_smul_left,inner_smul_right,Complex.conj_ofReal] at he
  exact (mul_right_inj' (show (e:ℂ)-(f:ℂ) ≠ 0 from sub_ne_zero.mpr (by exact_mod_cast hne))).mp
    (by rw [sub_mul,he,sub_self,mul_zero])

lemma levels_orth (h : IsSelfAdjoint H) (hx : x ∈ levels H I)
    (hy : H y = (f:ℂ) • y) (hf : f ∉ I) : ⟪y,x⟫_ℂ = 0 := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨e,he,hx⟩ := hx
    exact level_orth h hy hx fun h' => hf (h'.symm ▸ he)
  | zero => simp
  | add x y _ _ h₁ h₂ => rw [inner_add_right,h₁,h₂,add_zero]
  | smul c x _ h₁ => rw [inner_smul_right,h₁,mul_zero]

lemma basis_expand (h : IsSelfAdjoint H) (x : E) :
    ∑ i, ⟪basisH h i, x⟫_ℂ • basisH h i = x := by
  simpa only [OrthonormalBasis.repr_apply_apply] using (basisH h).sum_repr x

lemma basis_ext (h : IsSelfAdjoint H) (hxy : ∀ i, ⟪basisH h i,x⟫_ℂ = ⟪basisH h i,y⟫_ℂ) :
    x = y := by
  calc
    _ = _ := (basis_expand h x).symm
    _ = _ := by simp_rw [hxy]; exact basis_expand h y

lemma levels_of_orth (h : IsSelfAdjoint H)
    (hi : ∀ i, ev h i ∉ I → ⟪basisH h i,x⟫_ℂ = 0) : x ∈ levels H I := by
  rw [← basis_expand h x]
  refine Submodule.sum_mem _ (fun i _ => ?_)
  by_cases hf : ev h i ∈ I
  · exact Submodule.smul_mem _ _ (level_mem hf (apply_basis h i))
  · rw [hi _ hf,zero_smul]; exact Submodule.zero_mem _

lemma transfer.maps (ha : transfer H A I) (h : IsSelfAdjoint H) {K : Set ℝ}
    (hi : ∀ e ∈ J, ∀ t ∈ I, e+t ∈ K) (hx : x ∈ levels H J) : A x ∈ levels H K := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨e,he,hx⟩ := hx
    apply levels_of_orth h
    intro i hi'
    refine ha _ _ _ _ hx (apply_basis h i) fun hmem => hi' ?_
    simpa using hi _ he _ hmem
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ h₁ h₂ => rw [map_add]; exact Submodule.add_mem _ h₁ h₂
  | smul c x _ h₁ => rw [map_smul]; exact Submodule.smul_mem _ _ h₁

lemma transfer.adj (ha : transfer H A I) (hi : ∀ t ∈ I, -t ∈ J) :
    transfer H (star A) J := by
  intro e f x y hx hy hn
  have hh := ha f e y x hy hx (fun h' => hn (by simpa using hi _ h'))
  rw [ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_right,
    ← inner_conj_symm,hh,map_zero]

lemma transfer.up (ha : transfer H A (Icc a b)) (h : IsSelfAdjoint H)
    (hx : x ∈ levels H (Icc e f)) : A x ∈ levels H (Icc (e+a) (f+b)) :=
  ha.maps (J:=Icc e f) h (fun _ hr _ hs => ⟨add_le_add hr.1 hs.1,add_le_add hr.2 hs.2⟩) hx

lemma transfer.down (ha : transfer H A (Icc a b)) (h : IsSelfAdjoint H)
    (hx : x ∈ levels H (Iic e)) : star A x ∈ levels H (Iic (e-a)) :=
  (ha.adj (J:=Iic (-a)) (fun _ hr => neg_le_neg hr.1)).maps h
    (fun _ hr _ hs => add_le_add hr hs) hx

omit [FiniteDimensional ℂ E] in
lemma eig_energy (hx : H x = (e:ℂ) • x) : energy H x = e * ‖x‖^2 := by
  rw [energy,hx,inner_smul_right,Complex.re_ofReal_mul]
  exact congrArg (e*·) (inner_self_eq_norm_sq (𝕜:=ℂ) x)

lemma PositiveH.nonneg (h : PositiveH H) (i : Idx E) : 0 ≤ ev h.1 i := by
  simpa only [eig_energy (apply_basis h.1 i),(basisH h.1).orthonormal.norm_eq_one,
    one_pow,mul_one] using h.2 (basisH h.1 i)

lemma PositiveH.below (h : PositiveH H) (he : e < 0) (hx : x ∈ levels H (Iic e)) : x = 0 := by
  apply basis_ext h.1
  intro i
  exact (levels_orth h.1 hx (apply_basis h.1 i)
    (not_le.mpr (he.trans_le (h.nonneg _)))).trans (inner_zero_right _).symm

end Holsm
