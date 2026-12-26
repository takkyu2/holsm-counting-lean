module

public import Holsm.Corner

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

variable (D : Op F)

def tangent : Op E →ₗ[ℂ] space π v where
  toFun X := project π v (bracket D (π X) v)
  map_add' X Y := by
    simp only [map_add,bracket,add_mul,mul_add,sub_apply,add_apply,map_sub]
    abel
  map_smul' c X := by
    simp only [RingHom.id_apply,map_smul,bracket,mul_smul_comm,smul_mul_assoc,← smul_sub,smul_apply]

lemma pair_tangent (X Y : Op E) :
    ⟪point π v X,tangent π v D Y⟫_ℂ = ⟪π X v,bracket D (π Y) v⟫_ℂ :=
  project_right π v _ _

variable {π v D}

lemma Ground.cross (h : Ground π v D) (X Y : Op E) :
    ⟪point π v X,tangent π v D Y⟫_ℂ = ⟪tangent π v D X,point π v Y⟫_ℂ := by
  have hh (Z : Op E) : (⟪point π v Z,tangent π v D Z⟫_ℂ).im = 0 := by
    rw [pair_tangent]
    exact (h Z).1
  have hu := hh (X+Y)
  have hv := hh (X+Complex.I • Y)
  simp only [map_add,map_smul,inner_add_left,inner_add_right,inner_smul_left,inner_smul_right,
    Complex.conj_I,Complex.add_im,Complex.add_re,Complex.mul_im,Complex.mul_re,Complex.neg_re,Complex.neg_im,
    Complex.I_re,Complex.I_im,hh X,hh Y] at hu hv
  conv_rhs => rw [← inner_conj_symm]
  apply Complex.ext <;> simp only [Complex.conj_re,Complex.conj_im] <;> linarith

variable (π v D)

def liftVector (x : space π v) := (onto π v x).choose

@[simp] lemma lift_point (x : space π v) : point π v (liftVector π v x) = x :=
  (onto π v x).choose_spec

variable {π v D}

def Ground.generator (h : Ground π v D) : Op (space π v) :=
  LinearMap.toContinuousLinearMap {
    toFun := fun x => tangent π v D (liftVector π v x)
    map_add' := by
      intro x y
      refine ext_inner_left ℂ fun z => ?_
      obtain ⟨Z,rfl⟩ := onto π v z
      simp only [inner_add_right,h.cross,lift_point]
    map_smul' := by
      intro c x
      refine ext_inner_left ℂ fun z => ?_
      obtain ⟨Z,rfl⟩ := onto π v z
      simp only [RingHom.id_apply,inner_smul_right,h.cross,lift_point]
  }

lemma Ground.apply (h : Ground π v D) (X : Op E) :
    h.generator (point π v X) = tangent π v D X := by
  refine ext_inner_left ℂ fun z => ?_
  obtain ⟨Z,rfl⟩ := onto π v z
  change ⟪_,tangent π v D (liftVector π v (point π v X))⟫_ℂ = _
  rw [h.cross,lift_point,h.cross Z X]

lemma Ground.positive (h : Ground π v D) : PositiveH h.generator := by
  constructor
  · apply isSelfAdjoint_iff_isSymmetric.mpr
    intro x y
    obtain ⟨X,rfl⟩ := onto π v x
    obtain ⟨Y,rfl⟩ := onto π v y
    change ⟪h.generator (point π v X),_⟫_ℂ = ⟪_,h.generator (point π v Y)⟫_ℂ
    rw [h.apply,h.apply,h.cross]
  intro x
  obtain ⟨X,rfl⟩ := onto π v x
  rw [energy,h.apply,pair_tangent]
  exact (h X).2

lemma Ground.bottom (h : Ground π v D) : h.generator (point π v 1) = 0 := by
  rw [h.apply]
  change project π v (bracket D (π 1) v) = _
  simp [bracket]

end Region

end Holsm
