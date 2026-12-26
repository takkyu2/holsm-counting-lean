module

public import Holsm.Uniform

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate

namespace Holsm

namespace Ward

variable {ι : Type} [Fintype ι] {ρ : ι → Plane}
variable {s : Source} {J M r t δ : ℝ} {B : ι → s.G → Op s.E}
variable {p : AddChar s.G ℂ} {v q : Plane} {i j : s.G} {c b : Coeff s.G ι}

def leg (p : AddChar s.G ℂ) (i : s.G) := (side s.G:ℂ)⁻¹ * p (-i)

lemma leg_sub (p : AddChar s.G ℂ) (i k : s.G) :
    leg (s:=s) p k = leg (s:=s) p i * p (-(k-i)) := by
  rw [leg,leg,mul_assoc,← p.map_add_eq_mul,show -i + -(k-i) = -k by abel]

lemma masked_comm (m : Observation s B J) (a b : ι) (i k : s.G) :
    Commute (mask s B a i) (mask s B b k) := by
  classical
  unfold mask
  split_ifs
  · exact m.atoms.abelian _ _ _ _
  · exact Commute.zero_right _
  · exact Commute.zero_left _
  · exact Commute.zero_left _

lemma potential_comm (m : Observation s B J) (a : ι) (i k : s.G) :
    Commute (mask s B a i) (potential s J B c k) :=
  Commute.sum_right _ _ _ fun _ _ => commute_sum_scaled _ _ fun _ _ => masked_comm m _ _ _ _

lemma leg_comm (m : Observation s B J) (ρ : ι → Plane) (q : Plane) (p : AddChar s.G ℂ)
    (i : s.G) :
    Commute (s.h i) (four p (cell s q ρ B) -
      leg (s:=s) p i • potential s J B (exactShift s J ρ q p) i) := by
  classical
  let e : ℂ := if i ∈ s.core J then 1 else 0
  let z := leg (s:=s) p i
  let V (k : s.G) := ∑ a, exactShift s J ρ q p i k a • mask s B a k
  let T (k : s.G) := if k ∈ patch s.d i J then V k else 0
  have hp : potential s J B (exactShift s J ρ q p) i = ∑ k, T k := by
    rw [potential,spread,← Finset.sum_filter]
    simp [V]
  have hQ : Commute (s.h i) ((z*e) • ∑ k, ∑ a, B a k) := by
    rw [Finset.sum_comm]
    exact (m.atoms.conserve i).smul_right _
  rw [← sub_add_cancel (four p (cell s q ρ B) - _) ((z*e) • ∑ k, ∑ a, B a k)]
  apply Commute.add_right _ hQ
  rw [four_sum,hp,Finset.smul_sum,Finset.smul_sum,← Finset.sum_sub_distrib,
    ← Finset.sum_sub_distrib]
  apply Commute.sum_right
  intro k _
  change Commute _ (leg (s:=s) p k • cell s q ρ B k - z • T k - (z*e) • ∑ a, B a k)
  by_cases h : k ∈ patch s.d i J
  · rw [show T k = V k by simp [T,h],leg_sub p i k]
    simp only [cell,V,Finset.smul_sum,← Finset.sum_sub_distrib]
    apply Commute.sum_right
    intro a _
    have he : exactShift s J ρ q p i k a = p (-(k-i))*orbitPhase q (ρ a)-e := by
      simp only [exactShift,Pi.add_apply,shift,fringe,e]
      split <;> ring
    rw [he,smul_smul,smul_smul,← sub_smul]
    change Commute _ (((z * p (-(k-i))) * _ - z * _) • _ - _)
    rw [show (z * p (-(k-i))) * orbitPhase q (ρ a) -
      z * (p (-(k-i))*orbitPhase q (ρ a)-e) = z*e by ring]
    by_cases hc : i ∈ s.core J
    · have hi := Source.core_iff.mp hc _ (patch_iff.mp h)
      simp only [mask,ite_eq_left hi,sub_self]
      exact Commute.zero_right _
    · simp [e,hc]
  · have hf : J < sep s.d i k := not_le.mp (mt patch_iff.mpr h)
    rw [show T k = 0 by simp [T,h],smul_zero,sub_zero]
    exact ((commute_sum_scaled _ _ (fun a _ => (m.single a).off i k hf)).smul_right _).sub_right
      ((Commute.sum_right _ _ _ fun a _ => m.atoms.off a _ _ hf).smul_right _)

end Ward

end Holsm
