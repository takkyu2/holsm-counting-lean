module

public import Holsm.FiniteStates
public import Holsm.GNSLocal

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate
open Classical
open scoped ComplexOrder ENNReal

namespace Holsm

namespace Spin

variable {σ : Type} [Fintype σ] [DecidableEq σ]
variable {I K : Type} [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K]

open StateNet

namespace Invariant

variable (ω : Invariant σ)

variable [Nonempty σ]

abbrev Space := ω.net.view.F

def π (f : I ↪ Site) : Op (Spins σ I) →⋆ₐ[ℂ] Op ω.Space where
  toFun X := ω.net.view.map (extend f X)
  map_mul' X Y := by
    rw [← map_mul]
    apply ω.net.view.stable
    filter_upwards [ω.covers f] with s h
    change extend f _ s = extend f X s * extend f Y s
    rw [extended h,extended h,extended h,map_mul]
  map_one' := by
    rw [← map_one ω.net.view.map]
    apply ω.net.view.stable
    filter_upwards [ω.covers f] with s h
    rw [extended h,map_one]
    rfl
  map_zero' := by
    rw [← map_zero ω.net.view.map]
    apply ω.net.view.stable
    filter_upwards [ω.covers f] with s h
    rw [extended h,map_zero]
    rfl
  map_add' X Y := by
    refine Eq.trans ?_ (ω.net.view.map.map_add' (extend f X) (extend f Y))
    apply ω.net.view.stable
    filter_upwards [ω.covers f] with s h
    change extend f _ s = extend f X s + extend f Y s
    rw [extended h,extended h,extended h,map_add]
  commutes' c := by
    rw [← ω.net.view.map.commutes]
    apply ω.net.view.stable
    filter_upwards [ω.covers f] with s h
    simp only [Algebra.algebraMap_eq_smul_one,extended h,map_smul,map_one]
    rfl
  map_star' X := by
    rw [← map_star]
    apply ω.net.view.stable
    filter_upwards [ω.covers f] with s h
    change extend f _ s = star (extend f X s)
    rw [extended h,extended h,map_star]

lemma π_nest (e : I ↪ K) (f : K ↪ Site) (X : Op (Spins σ I)) :
    ω.π f (onSites σ e X) = ω.π (e.trans f) X := by
  apply ω.net.view.stable
  filter_upwards [ω.covers f,ω.covers (e.trans f)] with s hf he
  rw [extended hf,extended he,onSites_nested]
  rfl

def v : ω.Space := ω.net.view.v

lemma realizes (f : I ↪ Site) (X : Op (Spins σ I)) :
    ⟪ω.v,ω.π f X ω.v⟫_ℂ = ω.value f X :=
  (ω.net.view.realizes (extend f X)).trans (ω.recovers f X)

/-- No Hilbert space or cyclic-vector hypothesis is needed on a family
of finite local states. The directed set consists of all finite subsets
of the plane, ordered by inclusion. -/
def representation : Representation σ ω.Space where
  π := ω.π
  v := ω.v
  unit := ω.net.view.unit
  nest := ω.π_nest
  same f X t := by rw [ω.realizes,ω.realizes,ω.same]

lemma recovers_all (f : I ↪ Site) (X : Op (Spins σ I)) :
    ⟪ω.representation.v,ω.representation.π f X ω.representation.v⟫_ℂ = ω.value f X :=
  ω.realizes f X

end Invariant

end Spin

end Holsm
