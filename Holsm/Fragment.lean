module

public import Holsm.Cell

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate
open Real

namespace Holsm

namespace LocalDynamics

variable {s : Source} {J R D r T C : ℝ} {A : s.G → Op s.E}

lemma pad (m : LocalDynamics s J A) : J ≤ J^2 := by nlinarith [m.grid.one]

lemma shrink (m : LocalDynamics s J A) (i : s.G) (R : ℝ) :
    Micro s.d (confined s i R) (fun _ => 0) (J^2) := by
  classical
  have hh (X : Op s.E) : Commute X 0 := Commute.zero_right _
  refine ⟨m.grid.increase m.pad,?_,fun _ => star_zero _,?_,fun _ => by simp [sq_nonneg],
    ?_,fun _ _ _ => hh _,fun _ _ => hh _,fun _ => by simp [hh],by simp [rot]⟩
  · intro j
    unfold confined
    split <;> simp [m.herm]
  · intro j
    unfold confined
    split
    · exact (m.bound j).trans m.pad
    · rw [norm_zero]; exact sq_nonneg _
  · intro j k h
    unfold confined
    split_ifs
    · exact m.disjoint j k (m.pad.trans_lt h)
    · exact Commute.zero_right _
    · exact Commute.zero_left _
    · exact Commute.zero_left _

def coneConst (J t : ℝ) :=
  2*(J^2)^2 * exp (rate (J^2) (32*J^2)*|t| + 32*J^2*(J^2))

lemma remote (m : LocalDynamics s J A) (i j : s.G)
    (t : ℝ) (hd : 0 ≤ D) (hR : D ≤ 2*J^2*R) (hf : R < sep s.d i j) :
    ‖bracket (s.h j) (evolve (Complex.I • fragmentH s i R) (A i) t)‖ ≤
      coneConst J t * exp (-8*D)*exp (-4*sep s.d i j) := by
  classical
  have hj := m.grid.jpos
  have hh : ∀ k, J^2 < sep s.d j k → Commute (s.h j) (confined s i R k) := by
    intro k h
    unfold confined
    split
    · exact m.disjoint j k (m.pad.trans_lt h)
    · exact Commute.zero_right _
  have hg : ∀ k, sep s.d j k < sep s.d j i-J^2 → Commute (confined s i R k) (A i) := by
    intro k h
    unfold confined
    split
    · exact m.off k i (by linarith [m.grid.tri j k i,m.pad])
    · exact Commute.zero_left _
  have hu := symm_cone (m.shrink i R) (m.herm j) ((m.bound j).trans m.pad)
    (m.norm i) hh (fun h => m.off j i (by linarith [m.pad])) hg (by positivity : 0 < 32*J^2) t
  refine hu.trans ?_
  rw [coneConst,mul_assoc (2*(J^2)^2),mul_assoc (2*(J^2)^2),← exp_add,← exp_add,m.grid.sep_symm j i]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [exp_le_exp]
  have hx : 1 ≤ J^2 := m.grid.one.trans m.pad
  linarith only [hR,hd,mul_le_mul_of_nonneg_left hf.le (sq_nonneg J),
    mul_le_mul_of_nonneg_right hx (sep_nn s.d i j)]

lemma generator (m : LocalDynamics s J A) (i : s.G) (t : ℝ)
    (hd : 0 ≤ D) (hR : D ≤ 2*J^2*R) (hw : R ≤ s.width J) :
    ‖bracket (fragmentH s i R-s.K) (evolve (Complex.I • fragmentH s i R) (A i) t)‖ ≤
      coneConst J t * exp (-8*D)*(98*J) := by
  classical
  have hj := m.grid.jpos
  by_cases ha : A i = 0
  · simp only [ha,evolve,mul_zero,zero_mul,bracket,sub_zero,norm_zero]
    unfold coneConst
    positivity
  let Z := s.K - bulk s.h
  let X := evolve (Complex.I • fragmentH s i R) (A i) t
  have hz : Commute Z (Complex.I • fragmentH s i R) := by
    apply Commute.smul_right
    apply Commute.sum_right
    intro j _
    unfold confined
    split
    · next h => exact (m.wall i ha).2 j ((patch_iff.mp h).trans hw)
    · exact Commute.zero_right _
  have he : bracket Z X = 0 := by
    rw [bracket,evo_comm hz,evo_comm' hz,(m.wall i ha).1.eq,sub_self]
  have hid : bracket (fragmentH s i R-s.K) X =
      ∑ j, bracket (confined s i R j-s.h j) X := by
    rw [← bracket_sum,Finset.sum_sub_distrib,← bulk,← bulk,← fragmentH]
    change bracket (fragmentH s i R-s.K) X = bracket (fragmentH s i R-bulk s.h) X
    unfold Z bracket at he
    unfold bracket
    linear_combination (norm:=noncomm_ring) -he
  rw [hid]
  refine (norm_sum_le ..).trans (le_trans ?_
    (mul_le_mul_of_nonneg_left (sum_exp m.grid i) (by unfold coneConst; positivity)))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  unfold confined
  split
  · simp only [sub_self,bracket,zero_mul,mul_zero,norm_zero]
    unfold coneConst
    positivity
  · next h =>
      rw [zero_sub,show bracket (-s.h j) X = -bracket (s.h j) X by unfold bracket; noncomm_ring,norm_neg]
      exact m.remote i j t hd hR (lt_of_not_ge fun he => h (patch_iff.mpr he))

end LocalDynamics

end Holsm
