module

public import Holsm.Lattice
public import Holsm.System
public import Holsm.Levels

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate

namespace Holsm

variable {G : Type} [AddCommGroup G] [Fintype G]
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

variable {d : G → Plane} {h n : G → Op E} {J : ℝ} {A B : Op E} {x : G}

lemma Micro.bulk_star (m : Micro d h n J) : star (bulk h) = bulk h := by
  simp only [bulk,star_sum,m.herm]

lemma Micro.total_star (m : Micro d h n J) : star (totalQ n) = totalQ n := by
  simp only [totalQ,star_sum,m.charge]

lemma Micro.total_comm (m : Micro d h n J) : Commute (totalQ n) (bulk h) :=
  Commute.sum_right _ _ _ fun i _ => (m.conserve i).symm

/-- A finite-volume realization of a state. The auxiliary Hamiltonian
may couple the exterior to an arbitrary boundary. Only the charges in
`inside` are sampled. For a periodic ground state take W = Z = 0. -/
structure Source where
  G : Type
  [group : AddCommGroup G]
  [count : Fintype G]
  E : Type
  [space : NormedAddCommGroup E]
  [inner : InnerProductSpace ℂ E]
  [finit : FiniteDimensional ℂ E]
  d : G → Plane
  h : G → Op E
  n : G → Op E
  K : Op E
  Ω : E
  inside : Finset G

attribute [instance] Source.group Source.count Source.space Source.inner Source.finit

def Source.probe (s : Source) (i : s.G) : Op s.E := by
  classical
  exact if i ∈ s.inside then s.n i else 0

structure Realized (s : Source) (J : ℝ) : Prop where
  micro : Micro s.d s.h s.n J
  pos : PositiveH s.K
  unit : ‖s.Ω‖ = 1
  cut : ∃ W Z : Op s.E, s.K = bulk s.h + Z + W ∧ star Z = Z ∧
    (∀ i, Commute Z (s.h i) ∧ Commute Z (s.n i)) ∧ ‖W‖ ≤ J*side s.G ∧
    ∀ i ∈ s.inside, ∀ j, sep s.d i j ≤ max (side s.G) (‖s.d‖/J)/J → Commute W (s.h j) ∧ Commute W (s.n j)

lemma Source.probe_star (s : Source) (m : Realized s J) (i : s.G) :
    star (s.probe i) = s.probe i := by
  classical
  unfold probe
  split_ifs <;> simp [m.micro.charge]

lemma Source.probe_bound (s : Source) (m : Realized s J) (i : s.G) :
    ‖s.probe i‖ ≤ J := by
  classical
  unfold probe
  split_ifs
  · exact m.micro.amount i
  · rw [norm_zero]; exact m.micro.grid.jpos.le

end Holsm
