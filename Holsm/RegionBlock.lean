module

public import Holsm.Exterior
public import Holsm.Kubo
public import Holsm.Embed

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate

namespace Holsm

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
variable {ι : Type} [Fintype ι]

open Region

namespace RegionBlock

variable {p : RegionBlock F ι} {v : F} {J : ℝ}

abbrev aux (p : RegionBlock F ι) (v : F) := Region.space p.π v
def action (p : RegionBlock F ι) (v : F) := rep p.π v
def charges (p : RegionBlock F ι) (v : F) (a : ι) (x : p.G) := p.action v (p.B a x)

abbrev Admissible.src (m : Admissible p v J) : Source where
  G := p.G
  E := p.aux v
  d := p.d
  h := p.action v ∘ p.h
  n := fun x => ∑ a, p.charges v a x
  K := m.ground.generator
  Ω := point p.π v 1
  inside := p.inside

lemma Admissible.hermitian (m : Admissible p v J) : star p.H = p.H := by
  simp only [H,star_add,m.herm,← map_star,bulk,star_sum,m.atoms.herm]

lemma Admissible.state (m : Admissible p v J) : ‖m.src.Ω‖ = 1 := by
  change ‖(point p.π v 1:F)‖ = 1
  rw [point_coe,map_one]
  exact m.unit

lemma Admissible.observation (m : Admissible p v J) :
    Observation m.src (p.charges v) J := by
  let φ := p.action v
  have hm := m.atoms
  refine ⟨?_,m.ground.positive,m.state,compress p.π v p.W,m.ground.exterior,?_,
    m.ground.exterior_star m.hermitian,fun i =>
      ⟨m.ground.commute _,fun a => m.ground.commute _⟩,
    (compress_norm ..).trans m.bound,?_⟩
  · refine ⟨hm.grid,?_,?_,fun i => (phi_norm φ _).trans (hm.bound i),
      fun a i => (phi_norm φ _).trans (hm.amount a i),
      fun i j e => (hm.disjoint i j e).map φ,fun a i j e => (hm.off a i j e).map φ,
      fun a b i j => (hm.abelian a b i j).map φ,?_,?_⟩
    · intro i
      change star (φ (p.h i)) = φ (p.h i)
      rw [← map_star,hm.herm]
    · intro a i
      change star (φ (p.B a i)) = φ (p.B a i)
      rw [← map_star,hm.charge]
    · intro i
      simpa only [map_sum,totalQ,Function.comp_apply,charges,φ] using! (hm.conserve i).map φ
    · have he := congrArg φ hm.integer
      simpa only [map_sum,totalQ,Function.comp_apply,charges,phi_rot,map_one,φ] using he
  · have he : bulk m.src.h = rep p.π v (bulk p.h) := by
      rw [bulk,bulk,map_sum]; rfl
    have hd : compress p.π v p.H = rep p.π v (bulk p.h) + compress p.π v p.W := by
      rw [H,map_add,rep_compress]
    rw [he,Ground.exterior,hd]
    change m.ground.generator = _
    abel
  · intro i hi j h
    exact ⟨restrict_commute _ _ (m.wall i hi j h).1,
      fun a => restrict_commute _ _ ((m.wall i hi j h).2 a)⟩

end RegionBlock

end Holsm
