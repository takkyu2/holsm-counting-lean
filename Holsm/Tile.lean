module

public import Holsm.PlaneTests
public import Holsm.Box

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate

namespace Holsm

namespace RegionBlock

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
variable {ι : Type} [Fintype ι]
variable {p : RegionBlock F ι} {v : F} {J : ℝ}
variable {b : Box} {M : ℝ} {φ : Op b.E →⋆ₐ[ℂ] Op p.E}

open Region

lemma Tile.seam (a : p.Tile b M φ) (m : p.Admissible v J) :
    b.Seam m.src M ((p.action v).comp φ) := by
  obtain ⟨Z,n,u,hz,he,hn,hu,hw⟩ := a
  refine ⟨m.ground.exterior + compress p.π v Z,n,fun k => compress p.π v (u k),?_,?_,
    (Finset.sum_le_sum (fun k _ => compress_norm p.π v (u k))).trans hn,?_,?_⟩
  · have hd : compress p.π v p.H = rep p.π v (φ b.H) + compress p.π v Z +
        ∑ k, compress p.π v (u k) := by rw [hz,map_add,map_add,map_sum,rep_compress]
    rw [Ground.exterior,hd]
    change m.ground.generator = rep p.π v (φ b.H) +
      (m.ground.generator - _ + _) + _
    abel
  · intro X
    exact (m.ground.commute _).add_left (restrict_commute _ _ (he X))
  · intro k
    obtain ⟨S,hS,hk⟩ := hu k
    exact ⟨S,hS,fun j hj => restrict_commute _ _ (hk j hj)⟩
  · intro k j hj
    exact ⟨restrict_commute _ _ (hw k j hj).1,restrict_commute _ _ (hw k j hj).2⟩

end RegionBlock

end Holsm
