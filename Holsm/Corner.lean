module

public import Holsm.Micro

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate
open ContinuousLinearMap

namespace Holsm

namespace Region

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

variable (π : Op E →⋆ₐ[ℂ] Op F) (v : F)

def orbitMap : Op E →ₗ[ℂ] F where
  toFun X := π X v
  map_add' X Y := by simp
  map_smul' c X := by simp

/-- Local cyclic subspace inside a possibly infinite-dimensional
representation. No faithfulness of the restricted state is required. -/
abbrev space := LinearMap.range (orbitMap π v)

def point : Op E →ₗ[ℂ] space π v := (orbitMap π v).rangeRestrict

@[simp] lemma point_coe (X : Op E) : (point π v X : F) = π X v := rfl

lemma onto (x : space π v) : ∃ X, point π v X = x := by
  obtain ⟨X,hX⟩ := x.property
  exact ⟨X,Subtype.ext hX⟩

def embed := (space π v).subtypeL

@[simp] lemma embed_apply (x : space π v) : embed π v x = (x:F) := rfl

def project := (embed π v).adjoint

lemma project_right (x : space π v) (y : F) :
    ⟪x,project π v y⟫_ℂ = ⟪(x:F),y⟫_ℂ := adjoint_inner_right ..

lemma project_left (x : space π v) (y : F) :
    ⟪project π v y,x⟫_ℂ = ⟪y,(x:F)⟫_ℂ := adjoint_inner_left ..

@[simp] lemma project_coe (x : space π v) : project π v x = x :=
  ext_inner_left ℂ fun y => project_right π v y _

@[simp] lemma project_point (X : Op E) : project π v (π X v) = point π v X :=
  project_coe π v (point π v X)

def compress : Op F →ₗ[ℂ] Op (space π v) where
  toFun X := (project π v).comp (X.comp (embed π v))
  map_add' X Y := by ext x; simp
  map_smul' c X := by ext x; simp

lemma apply_compress (X : Op F) (x : space π v) :
    compress π v X x = project π v (X x) := rfl

lemma compress_norm (X : Op F) : ‖compress π v X‖ ≤ ‖X‖ := by
  have hh : ‖project π v‖ ≤ 1 := by
    rw [project,adjoint.norm_map]
    exact (embed π v).opNorm_le_bound zero_le_one fun x => by rw [one_mul]; exact le_rfl
  refine (compress π v X).opNorm_le_bound (norm_nonneg _) (fun x => ?_)
  rw [apply_compress]
  exact ((project π v).le_opNorm _).trans
    ((mul_le_of_le_one_left (norm_nonneg _) hh).trans (X.le_opNorm _))

lemma compress_star (X : Op F) : compress π v (star X) = star (compress π v X) := by
  apply ContinuousLinearMap.ext
  intro x
  refine ext_inner_left ℂ fun y => ?_
  rw [star_eq_adjoint (A:=compress _ _ _),adjoint_inner_right,apply_compress,apply_compress,
    project_right,project_left,star_eq_adjoint,adjoint_inner_right]

lemma acts (X Y : Op E) : compress π v (π X) (point π v Y) = point π v (X*Y) := by
  rw [apply_compress,point_coe,← eval_mul,← map_mul,project_point]

lemma acts_coe (X : Op E) (y : space π v) :
    (compress π v (π X) y:F) = π X y := by
  obtain ⟨Y,rfl⟩ := onto π v y
  rw [acts,point_coe,map_mul,eval_mul,point_coe]

/-- Representation of the physical local algebra on the cyclic subspace. -/
def rep : Op E →⋆ₐ[ℂ] Op (space π v) where
  toFun X := compress π v (π X)
  map_zero' := by simp
  map_one' := by
    apply ContinuousLinearMap.ext
    intro x
    obtain ⟨X,rfl⟩ := onto π v x
    rw [acts,one_mul]; rfl
  map_add' X Y := by simp
  map_mul' X Y := by
    apply ContinuousLinearMap.ext
    intro x
    obtain ⟨Z,rfl⟩ := onto π v x
    rw [eval_mul,acts,acts,acts,mul_assoc]
  commutes' c := by
    rw [AlgHomClass.commutes,Algebra.algebraMap_eq_smul_one,Algebra.algebraMap_eq_smul_one,map_smul]
    congr 1
    apply ContinuousLinearMap.ext
    intro x
    rw [apply_compress]
    exact project_coe π v x
  map_star' X := by
    exact (congrArg (compress π v) (map_star π X)).trans (compress_star π v _)

end Region

end Holsm
