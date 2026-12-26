module

public import Holsm.Leg

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate
open ContinuousLinearMap

namespace Holsm

namespace Ward

variable {ι : Type} [Fintype ι] {ρ : ι → Plane}
variable {s : Source} {J M r t δ : ℝ} {B : ι → s.G → Op s.E}
variable {p : AddChar s.G ℂ} {v q : Plane} {i j : s.G} {c b : Coeff s.G ι}

lemma reduce_global (m : Observation s B J) (ρ : ι → Plane) (q : Plane) (p : AddChar s.G ℂ) :
    bracket s.K (four p (cell s q ρ B)) = ∑ i, bracket (s.h i) (four p (cell s q ρ B)) := by
  have hc : Commute (s.K - bulk s.h) (four p (cell s q ρ B)) := by
    rw [four_sum]
    exact commute_sum_scaled _ _ fun _ _ => commute_sum_scaled _ _ fun a _ => (m.single a).exterior _
  rw [← bracket_sum,← bulk]
  unfold bracket
  have hh := hc.eq
  rw [sub_mul,mul_sub] at hh
  linear_combination (norm:=noncomm_ring) hh

lemma bracket_eq {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    {H A B : Op E} (hc : Commute H (A-B)) : bracket H A = bracket H B := by
  have hh := hc.eq
  rw [mul_sub,sub_mul] at hh
  unfold bracket
  linear_combination (norm:=noncomm_ring) hh

lemma div_current (m : Observation s B J) (ρ : ι → Plane) (q : Plane) (p : AddChar s.G ℂ) :
    bracket s.K (four p (cell s q ρ B)) = four p (current s J B (exactShift s J ρ q p)) := by
  rw [reduce_global m,four_sum p (current s J B (exactShift s J ρ q p))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [bracket_eq (leg_comm m ρ q p i)]
  simp only [leg,current,bracket,smul_sub,mul_smul_comm,smul_mul_assoc]

lemma reduce_stress {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    {H A Y : Op E} {z : ℂ} (hh : star H = H)
    (hc : Commute H (A-z • Y)) (ha : Commute (star A) Y) (hy : Commute (star Y) Y) :
    diamag H A = ((‖z‖^2:ℝ):ℂ) • diamag H Y := by
  have hs : Commute (star A - star (z • Y)) H := by
    have h := congrArg star hc.eq
    rw [star_mul,star_mul,hh,star_sub] at h
    exact h
  have hu : Commute (star A - star (z • Y)) Y := by
    rw [star_smul]; exact ha.sub_left (hy.smul_left _)
  have he : Commute (star A - star (z • Y)) (bracket H (z • Y)) :=
    (hs.mul_right (hu.smul_right _)).sub_right ((hu.smul_right _).mul_right hs)
  have he' := he.eq
  rw [sub_mul,mul_sub] at he'
  have ht : diamag H A = diamag H (z • Y) := by
    rw [diamag,diamag,bracket_eq hc]
    unfold bracket at he' ⊢
    linear_combination (norm:=noncomm_ring) he'
  have hz : bracket H (z • Y) = z • bracket H Y := by
    simp only [bracket,mul_smul_comm,smul_mul_assoc,smul_sub]
  rw [ht,diamag,diamag,star_smul,hz,bracket,smul_mul_assoc,mul_smul_comm,
    mul_smul_comm,smul_mul_assoc,smul_smul,smul_smul,
    ← smul_sub,Complex.star_def,mul_comm (conj z),Complex.mul_conj,Complex.normSq_eq_norm_sq]
  rfl

lemma stress_eq (m : Observation s B J) (ρ : ι → Plane) (q : Plane) (p : AddChar s.G ℂ) :
    energy (diamag s.K (four p (cell s q ρ B))) s.Ω =
      contact s J B (exactShift s J ρ q p) := by
  let A := four p (cell s q ρ B)
  let c := exactShift s J ρ q p
  have hh (i : s.G) : diamag (s.h i) A = ((vol s.G:ℂ)⁻¹) • stress s J B c i := by
    let Y := potential s J B c i
    have ha : Commute (star A) Y := by
      simp only [A,four_sum,cell,star_sum,star_smul]
      apply Commute.sum_left
      intro k _
      apply Commute.smul_left
      apply Commute.sum_left
      intro a _
      apply Commute.smul_left
      rw [(m.single a).herm]
      exact potential_comm m _ _ _
    have hy : Commute (star Y) Y := by
      rw [show star Y = star (potential s J B c i) from rfl]
      simp only [potential,spread,star_sum,star_smul]
      apply Commute.sum_left
      intro k _
      apply Commute.sum_left
      intro a _
      apply Commute.smul_left
      rw [(m.single a).herm]
      exact potential_comm m _ _ _
    rw [reduce_stress (m.atoms.herm _) (leg_comm m ρ q p i) ha hy]
    rw [leg,norm_mul,norm_inv,Complex.norm_real,Real.norm_of_nonneg (side_pos _).le,
      AddChar.norm_apply,mul_one,inv_pow,side_sq,Complex.ofReal_inv]
    rfl
  have hd : diamag s.K A = ∑ i, diamag (s.h i) A := by
    simp only [diamag,A,reduce_global m]
    rw [bracket,Finset.mul_sum,Finset.sum_mul,← Finset.sum_sub_distrib]
    rfl
  change energy (diamag s.K A) _ = _
  rw [hd]
  simp only [hh,energy,sum_apply,smul_apply,inner_sum,inner_smul_right,Complex.re_sum,
    ← Complex.ofReal_inv,Complex.re_ofReal_mul,← Finset.mul_sum,contact,div_eq_inv_mul,c]

end Ward

end Holsm
