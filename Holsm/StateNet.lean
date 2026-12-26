module

public import Holsm.Limits

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate
open scoped ComplexOrder ENNReal

namespace Holsm

namespace StateNet

/-- A normalized positive functional is contractive. -/
lemma contractive {B : Type} [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    (f : B →ₚ[ℂ] ℂ) (hf : f 1 = 1) (x : B) : ‖f x‖ ≤ ‖x‖ := by
  have hh := PositiveLinearMap.norm_map_star_mul_sq_le f 1 x
  have he := f.norm_apply_le_of_nonneg (star x*x) (star_mul_self_nonneg x)
  rw [hf,norm_one,one_mul,CStarRing.norm_star_mul_self,← sq] at he
  rw [star_one,one_mul,one_mul,hf,norm_one,one_mul] at hh
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (hh.trans he)

variable {I : Type} {A : I → Type} [∀ i, CStarAlgebra (A i)] [∀ i, Nontrivial (A i)]
variable [∀ i, PartialOrder (A i)] [∀ i, StarOrderedRing (A i)]

/-- Bounded families of local matrices, with the spectral order.
The three instances are scoped to this construction. -/
abbrev Product {I : Type} (A : I → Type) [∀ i, CStarAlgebra (A i)] := lp A ∞

scoped instance : CStarAlgebra (Product A) where

scoped instance : PartialOrder (Product A) := CStarAlgebra.spectralOrder _
scoped instance : StarOrderedRing (Product A) := CStarAlgebra.spectralOrderedRing _

structure Net (A : I → Type) [∀ i, CStarAlgebra (A i)] [∀ i, PartialOrder (A i)] where
  f : ∀ i, A i →ₚ[ℂ] ℂ
  one : ∀ i, f i 1 = 1
  U : Ultrafilter I

namespace Net
variable (p : Net A)

def eval (X : Product A) := ul p.U fun i => p.f i (X i)

omit [∀ i, Nontrivial (A i)] in
lemma converges (X : Product A) :
    Tendsto (fun i => p.f i (X i)) (p.U : Filter I) (𝓝 (p.eval X)) :=
  ul_tend (M:=‖X‖) (Eventually.of_forall fun i =>
    (contractive _ (p.one i) (X i)).trans (lp.norm_apply_le_norm ENNReal.top_ne_zero X i))

omit [∀ i, Nontrivial (A i)] in
lemma eval_const (X : Product A) {z : ℂ} (h : ∀ᶠ i in (p.U : Filter I), p.f i (X i) = z) :
    p.eval X = z :=
  tendsto_nhds_unique (p.converges X) (tendsto_const_nhds.congr' (h.mono fun _ hi => hi.symm))

def linear : Product A →ₗ[ℂ] ℂ where
  toFun := p.eval
  map_add' X Y := tendsto_nhds_unique (p.converges (X+Y))
    (((p.converges X).add (p.converges Y)).congr' (Eventually.of_forall fun i =>
      (map_add (p.f i) (X i) (Y i)).symm))
  map_smul' c X := tendsto_nhds_unique (p.converges (c • X))
    (((p.converges X).const_smul c).congr' (Eventually.of_forall fun i =>
      (map_smul (p.f i) c (X i)).symm))

lemma square {B : Type} [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B] {x : B}
    (hx : 0 ≤ x) : ∃ y, x = star y * y := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hx

def state : Product A →ₚ[ℂ] ℂ :=
  PositiveLinearMap.mk₀ p.linear fun X hx => by
    obtain ⟨Y,rfl⟩ := square hx
    exact ge_of_tendsto (p.converges (star Y * Y)) (Eventually.of_forall fun i =>
      (p.f i).map_nonneg (star_mul_self_nonneg (Y i)))

lemma normalized : p.state 1 = 1 := p.eval_const (1 : Product A) (z:=1) (Eventually.of_forall fun i => p.one i)

end Net

end StateNet

end Holsm
