module

public import Holsm.Intracell
public import Holsm.Fraction

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate

namespace Holsm

variable {ι κ : Type} [Fintype ι] [Fintype κ]
variable {ρ : ι → Plane} {w : ι → κ → ℝ} {J : ℝ}
variable {G : Type} [AddCommGroup G] [Fintype G]
variable {d : G → Plane} {z : κ → G}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
variable {h : G → Op E} {B : ι → G → Op E}

def more (J : ℝ) := 2*J + J^4

lemma more_ge (h : 0 < J) : J ≤ more J := by unfold more; linarith [show 0 < J^4 by positivity]

omit [AddCommGroup G] in
lemma total_integer {n : G → Op E} {N : ℤ} (h : totalQ n = (N:ℝ) • 1) :
    rot (totalQ n) (2*Real.pi) = 1 := by
  have he : turn N = 1 := (turn_eq.mpr ⟨N,(show (N:ℝ) = 0+N by simp)⟩).trans turn_zero
  rw [h,rot_scalar,← turn,he,one_smul]

omit [AddCommGroup G] [Fintype G] in
lemma Stencil.increase {K : ℝ} (b : Stencil d ρ z w J) (h : J ≤ K) : Stencil d ρ z w K :=
  ⟨b.one.trans h,b.atoms.trans h,b.terms.trans h,fun i => (b.place i).trans h,
    fun i => (b.short i).trans h,fun i j => (b.bound i j).trans h,b.mass,b.first⟩

lemma Orbitals.weave_micro (a : Orbitals d h B J) (b : Stencil d ρ z w J) :
    Micro d h (weave z w B) (more J) := by
  have hj := a.grid.jpos
  have hh := more_ge hj
  refine ⟨a.grid.increase hh,a.herm,weave_herm a.charge _ _,fun i => (a.bound i).trans hh,
    fun i => (b.weave_bound a.amount i).trans (by unfold more; linarith),
    fun i j he => a.disjoint i j (hh.trans_lt he),
    fun i j he => b.locality a.grid a.off i j (lt_of_le_of_lt
      (by unfold more; linarith [show 0 < J^4 by positivity]) he),?_,?_,?_⟩
  · intro i j
    apply weave_comm
    intro a' k
    exact (weave_comm z w i fun b' l => a.abelian a' b' _ _).symm
  · intro i
    change Commute (h i) (totalQ (weave z w B))
    rw [b.total]
    exact a.conserve i
  · change rot (totalQ (weave z w B)) _ = 1
    rw [b.total]
    exact a.integer

abbrev Source.relabel (s : Source) (n : s.G → Op s.E) : Source := {s with n := n}

def Source.width (s : Source) (J : ℝ) := max (side s.G) (‖s.d‖/J)/J

variable {s : Source}

lemma Source.width_anti {K : ℝ} (s : Source) (hj : 0 < J) (hk : J ≤ K) :
    s.width K ≤ s.width J := by
  unfold width
  have hp := hj.trans_le hk
  gcongr

/-- Real-space data of the auxiliary state, before any interpolation.
The extra J is just a finite boundary margin. -/
structure Observation (s : Source) (B : ι → s.G → Op s.E) (J : ℝ) : Prop where
  atoms : Orbitals s.d s.h B J
  pos : PositiveH s.K
  unit : ‖s.Ω‖ = 1
  cut : ∃ W Z : Op s.E, s.K = bulk s.h + Z + W ∧ star Z = Z ∧
    (∀ i, Commute Z (s.h i) ∧ ∀ a, Commute Z (B a i)) ∧ ‖W‖ ≤ J*side s.G ∧
    ∀ i ∈ s.inside, ∀ j, sep s.d i j ≤ s.width J + J →
      Commute W (s.h j) ∧ ∀ a, Commute W (B a j)

end Holsm
