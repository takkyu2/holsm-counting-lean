module

public import Holsm.StateNet

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate
open scoped ComplexOrder ENNReal

namespace Holsm

namespace StateNet

open UniformSpace Completion

namespace GNS

variable {B : Type} [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
variable (f : B →ₚ[ℂ] ℂ)

/-- The image of the unit in the completion of the GNS semi-inner-product space. -/
def vector : f.GNS := (f.toPreGNS 1 : f.GNS)

lemma unit (h : f 1 = 1) : ‖vector f‖ = 1 := by
  rw [vector,Completion.norm_coe,PositiveLinearMap.preGNS_norm_def]
  simp [h]

lemma acting (X : B) (y : f.PreGNS) :
    f.gnsStarAlgHom X y = (f.toPreGNS (X * f.ofPreGNS y) : f.GNS) :=
  f.gnsNonUnitalStarAlgHom_apply_coe (a:=X) (b:=y)

lemma evaluate (X : B) :
    ⟪vector f,f.gnsStarAlgHom X (vector f)⟫_ℂ = f X := by
  rw [vector,acting,Completion.inner_coe,PositiveLinearMap.preGNS_inner_def]
  simp

lemma vanish (X : B) (h : ∀ Y, f (star (X * Y) * (X * Y)) = 0) :
    f.gnsStarAlgHom X = 0 := by
  ext y
  induction y using Completion.induction_on with
  | hp => exact isClosed_eq (f.gnsStarAlgHom X).continuous (0 : Op f.GNS).continuous
  | ih y =>
    rw [zero_apply,← norm_eq_zero,acting,Completion.norm_coe,PositiveLinearMap.preGNS_norm_def]
    rw [PositiveLinearMap.ofPreGNS_toPreGNS,h]
    simp

end GNS

variable {I : Type} {A : I → Type} [∀ i, CStarAlgebra (A i)] [∀ i, Nontrivial (A i)]
variable [∀ i, PartialOrder (A i)] [∀ i, StarOrderedRing (A i)]

namespace Net

variable (p : Net A)

lemma congr (X Y : Product A) (h : ∀ᶠ i in (p.U : Filter I), X i = Y i) :
    p.state.gnsStarAlgHom X = p.state.gnsStarAlgHom Y := by
  rw [← sub_eq_zero,← map_sub]
  apply GNS.vanish
  intro Z
  apply p.eval_const
  filter_upwards [h] with i hi
  change p.f i (star ((X i - Y i) * Z i) * ((X i - Y i) * Z i)) = 0
  rw [hi,sub_self,zero_mul,star_zero,zero_mul,map_zero]

/-- A Hilbert realization that identifies all representatives agreeing
along the filter on the full Hilbert space. -/
structure View (p : Net A) where
  F : Type
  [normed : NormedAddCommGroup F]
  [inner : InnerProductSpace ℂ F]
  [complete : CompleteSpace F]
  map : Product A →⋆ₐ[ℂ] Op F
  v : F
  unit : ‖v‖ = 1
  realizes : ∀ X, ⟪v,map X v⟫_ℂ = p.eval X
  stable : ∀ X Y, (∀ᶠ i in (p.U : Filter I), X i = Y i) → map X = map Y

attribute [instance] View.normed View.inner View.complete

def view : View p where
  F := p.state.GNS
  map := p.state.gnsStarAlgHom
  v := GNS.vector p.state
  unit := GNS.unit p.state p.normalized
  realizes := GNS.evaluate p.state
  stable := p.congr

end Net

end StateNet

end Holsm
