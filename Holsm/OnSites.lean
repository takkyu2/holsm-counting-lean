module

public import Holsm.TensorCell

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate
open Classical

namespace Holsm

namespace Spin

variable {I J K σ : Type} {f : I ↪ J} {g : J ↪ K} {x y : K → σ}

variable [Fintype σ] [DecidableEq σ]
variable [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype K] [DecidableEq K]

lemma onSites_eq (A : Op (Spins σ I)) :
    onSites σ f A = Matrix.toEuclideanCLM (𝕜:=ℂ) (n:=J → σ)
      (amplify f ((Matrix.toEuclideanCLM (𝕜:=ℂ) (n:=I → σ)).symm A)) := rfl

lemma onSites_nested (f : I ↪ J) (g : J ↪ K) (A : Op (Spins σ I)) :
    onSites σ g (onSites σ f A) = onSites σ (f.trans g) A := by
  rw [onSites_eq,onSites_eq,onSites_eq,StarAlgEquiv.symm_apply_apply,nested]

lemma onSites_commute (f : I ↪ K) (g : J ↪ K) (h : ∀ i j, f i ≠ g j)
    (A : Op (Spins σ I)) (B : Op (Spins σ J)) :
    Commute (onSites σ f A) (onSites σ g B) := by
  rw [onSites_eq,onSites_eq]
  exact (separated f g h _ _).map (Matrix.toEuclideanCLM (𝕜:=ℂ) (n:=K → σ))

end Spin

end Holsm
