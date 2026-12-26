module

public import Holsm.Ground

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

lemma rep_act (X Y : Op E) : rep π v X (point π v Y) = point π v (X*Y) := acts π v X Y

lemma rep_coe (X : Op E) (y : space π v) : (rep π v X y:F) = π X y := acts_coe π v X y

@[simp] lemma rep_compress (X : Op E) : compress π v (π X) = rep π v X := rfl

lemma left (X : Op E) (y : F) : rep π v X (project π v y) = project π v (π X y) := by
  refine ext_inner_left ℂ fun z => ?_
  rw [← adjoint_inner_left,← star_eq_adjoint,← map_star,project_right,project_right,
    rep_coe,map_star,star_eq_adjoint,adjoint_inner_left]

lemma left_mul (X : Op E) (Y : Op F) :
    compress π v (π X * Y) = rep π v X * compress π v Y := by
  apply ContinuousLinearMap.ext
  intro y
  rw [eval_mul,apply_compress,apply_compress,left,eval_mul]

lemma right_mul (X : Op E) (Y : Op F) :
    compress π v (Y * π X) = compress π v Y * rep π v X := by
  apply ContinuousLinearMap.ext
  intro y
  rw [eval_mul,apply_compress,apply_compress,rep_coe,eval_mul]

lemma restrict_commute {X : Op E} {Y : Op F} (hc : Commute Y (π X)) :
    Commute (compress π v Y) (rep π v X) := by
  change _ * _ = _ * _
  rw [← right_mul,← left_mul,hc.eq]

variable {π v} {D : Op F}

lemma Ground.derivation (h : Ground π v D) (X : Op E) :
    bracket h.generator (rep π v X) = compress π v (bracket D (π X)) := by
  apply ContinuousLinearMap.ext
  intro y
  obtain ⟨Y,rfl⟩ := onto π v y
  rw [bracket,sub_apply,eval_mul,eval_mul,rep_act,h.apply,h.apply,apply_compress,point_coe]
  change project π v (bracket D (π (X*Y)) v) - rep π v X (project π v (bracket D (π Y) v)) = _
  rw [left,← map_sub,← eval_mul,← sub_apply,map_mul,
    show bracket D (π X * π Y) - π X * bracket D (π Y) = bracket D (π X) * π Y by
      unfold bracket; noncomm_ring,eval_mul]

def Ground.exterior (h : Ground π v D) := h.generator - compress π v D

lemma Ground.exterior_star (h : Ground π v D) (hd : star D = D) :
    star h.exterior = h.exterior := by
  rw [exterior,star_sub,← compress_star,hd,h.positive.1.star_eq]

lemma Ground.commute (h : Ground π v D) (X : Op E) : Commute h.exterior (rep π v X) := by
  have he := h.derivation X
  rw [bracket,bracket,map_sub,left_mul,right_mul] at he
  change (h.generator-compress π v D)*_ = _*(h.generator-compress π v D)
  linear_combination (norm:=noncomm_ring) he

end Region

end Holsm
