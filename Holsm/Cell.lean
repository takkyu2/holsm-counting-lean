module

public import Holsm.Observation

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate

namespace Holsm

variable {ι κ : Type} [Fintype ι] [Fintype κ]
variable {ρ : ι → Plane} {w : ι → κ → ℝ} {J : ℝ}
variable {s : Source} {z : κ → s.G} {B : ι → s.G → Op s.E}

def cell (s : Source) (q : Plane) (ρ : ι → Plane) (B : ι → s.G → Op s.E) (i : s.G) :=
  ∑ a, orbitPhase q (ρ a) • mask s B a i

lemma cell_four (s : Source) (q : Plane) (ρ : ι → Plane)
    (B : ι → s.G → Op s.E) (p : AddChar s.G ℂ) :
    four p (cell s q ρ B) = physicalMode q p ρ (mask s B) := by
  simp only [four,cell,physicalMode,Finset.smul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    by rw [smul_comm (orbitPhase _ _) ((side s.G:ℂ)⁻¹),smul_comm (orbitPhase _ _) (p _)]

def confined (s : Source) (i : s.G) (R : ℝ) (j : s.G) : Op s.E := by
  classical
  exact if j ∈ patch s.d i R then s.h j else (0 : Op s.E)

def fragmentH (s : Source) (i : s.G) (R : ℝ) := bulk (confined s i R)

/-- The local comparison uses only terms in a finite patch. There is no
assumption that its open-boundary vector minimizes the patch energy. -/
structure LocalDynamics (s : Source) (J : ℝ) (A : s.G → Op s.E) : Prop where
  grid : Grid s.d J
  pos : PositiveH s.K
  unit : ‖s.Ω‖ = 1
  norm : ∀ i, ‖A i‖ ≤ J^2
  commute : ∀ i j, J < sep s.d i j → Commute (star (A i)) (A j)
  herm : ∀ i, star (s.h i) = s.h i
  bound : ∀ i, ‖s.h i‖ ≤ J
  disjoint : ∀ i j, J < sep s.d i j → Commute (s.h i) (s.h j)
  off : ∀ i j, J < sep s.d i j → Commute (s.h i) (A j)
  wall : ∀ i, A i ≠ 0 → Commute (s.K - bulk s.h) (A i) ∧
    ∀ j, sep s.d i j ≤ s.width J → Commute (s.K - bulk s.h) (s.h j)

lemma Observation.dynamics (m : Observation s B J) (ha : (Fintype.card ι:ℝ) ≤ J)
    (q : Plane) (ρ : ι → Plane) : LocalDynamics s J (cell s q ρ B) := by
  have hj := m.atoms.grid.jpos
  refine ⟨m.atoms.grid,m.pos,m.unit,?_,?_,m.atoms.herm,m.atoms.bound,m.atoms.disjoint,?_,?_⟩
  · intro i
    refine (norm_sum_le ..).trans ((Finset.sum_le_card_nsmul _ _ J ?_).trans ?_)
    · intro a _
      rw [norm_smul,orbitPhase,phase_norm,one_mul]
      exact (m.single a).bound i
    · rw [nsmul_eq_mul,Finset.card_univ,sq]
      exact mul_le_mul_of_nonneg_right ha hj.le
  · intro i j _
    classical
    simp only [cell,star_sum,star_smul]
    apply Commute.sum_left
    intro a _
    apply Commute.smul_left
    apply commute_sum_scaled
    intro b _
    rw [(m.single a).herm]
    unfold mask
    split_ifs
    · exact m.atoms.abelian _ _ _ _
    · exact Commute.zero_right _
    · exact Commute.zero_left _
    · exact Commute.zero_left _
  · intro i j h
    exact commute_sum_scaled _ _ fun a _ => (m.single a).off i j h
  · intro i hi
    refine ⟨commute_sum_scaled _ _ (fun a _ => (m.single a).exterior _),?_⟩
    have hx : i ∈ s.inside := by
      classical
      by_contra hx
      exact hi (by simp [cell,mask,hx])
    intro j h
    obtain ⟨W,Z,he,_,hc,_,hb⟩ := m.cut
    rw [he,show bulk s.h + Z + W - bulk s.h = Z + W by abel]
    exact ((hc _).1).add_left ((hb i hx j (by linarith)).1)

end Holsm
