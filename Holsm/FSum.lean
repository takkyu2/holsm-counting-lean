module

public import Holsm.Quadratic
public import Holsm.Interior

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate

namespace Holsm

/-- A local charge, possibly a single orbital rather than a conserved
density. The last line is the microscopic local equation of motion. -/
structure LocalProbe (s : Source) (J : ℝ) (A : s.G → Op s.E) : Prop where
  herm : ∀ i, star (A i) = A i
  bound : ∀ i, ‖A i‖ ≤ J
  abelian : ∀ i j, Commute (A i) (A j)
  off : ∀ i j, J < sep s.d i j → Commute (s.h i) (A j)
  exterior : ∀ i, Commute (s.K - bulk s.h) (A i)

variable {s : Source} {J r : ℝ} {A : s.G → Op s.E}

def fCost (J : ℝ) := 4*J*(J*(1+J)^2 * J)^2

namespace LocalProbe

def near (s : Source) (J : ℝ) (A : s.G → Op s.E) (p : AddChar s.G ℂ) (i : s.G) :=
  ∑ y ∈ patch s.d i J, ((side s.G:ℂ)⁻¹ * p (-y)) • A y

lemma near_bound (m : Realized s J) (a : LocalProbe s J A) (p : AddChar s.G ℂ) (i : s.G) :
    ‖near s J A p i‖ ≤ J*(1+J)^2*J / side s.G := by
  have hj := m.micro.grid.jpos
  have hs := side_pos s.G
  unfold near
  refine (norm_sum_le ..).trans ((Finset.sum_le_card_nsmul _ _ (J / side s.G) ?_).trans ?_)
  · intro y _
    rw [norm_smul,norm_mul,norm_inv,Complex.norm_real,Real.norm_of_nonneg hs.le,
      AddChar.norm_apply,mul_one,div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left (a.bound _) (by positivity)
  · rw [nsmul_eq_mul,← mul_div_assoc]
    gcongr
    exact m.micro.grid.upper i J hj.le

lemma outside (a : LocalProbe s J A) (p : AddChar s.G ℂ) (i : s.G) :
    Commute (four p A - near s J A p i) (s.h i) := by
  classical
  rw [four_sum,near,← Finset.sum_sdiff (Finset.subset_univ (patch s.d i J)),add_sub_cancel_right]
  symm
  apply commute_sum_scaled
  intro y hy
  exact a.off i y (lt_of_not_ge fun he => (Finset.mem_sdiff.mp hy).2 (patch_iff.mpr he))

lemma reduced (a : LocalProbe s J A) (p : AddChar s.G ℂ) (i : s.G) :
    bracket (star (four p A)) (bracket (s.h i) (four p A)) =
      bracket (near s J A (-p) i) (bracket (s.h i) (near s J A p i)) := by
  have e (p : AddChar s.G ℂ) (y) : Commute (A y) (near s J A p i) :=
    commute_sum_scaled _ _ fun _ _ => a.abelian _ _
  have h₁ : Commute (four (-p) A) (near s J A p i) := by
    rw [four_sum]
    exact (commute_sum_scaled _ _ fun _ _ => (e p _).symm).symm
  have h₂ : Commute (near s J A (-p) i) (near s J A p i) :=
    (commute_sum_scaled _ _ fun _ _ => (e p _).symm).symm
  have hc := h₁.sub_left h₂
  have hh := a.outside (-p) i
  have hz := ((hh.mul_right hc).sub_right (hc.mul_right hh)).eq
  have he : bracket (s.h i) (four p A) = bracket (s.h i) (near s J A p i) := by
    have h := (a.outside p i).eq
    unfold bracket
    rw [sub_mul,mul_sub] at h
    linear_combination (norm:=noncomm_ring) -h
  rw [he,four_star,show (fun i => star (A i)) = A from funext a.herm]
  unfold bracket
  rw [sub_mul,mul_sub] at hz
  linear_combination (norm:=noncomm_ring) hz

lemma double (m : Realized s J) (a : LocalProbe s J A) (p : AddChar s.G ℂ) :
    ‖bracket (star (four p A)) (bracket s.K (four p A))‖ ≤ fCost J := by
  have hj := m.micro.grid.jpos
  have hs := side_pos s.G
  have hc : Commute (s.K - bulk s.h) (four p A) := by
    rw [four_sum]
    exact commute_sum_scaled _ _ fun _ _ => a.exterior _
  have he : bracket s.K (four p A) = ∑ i, bracket (s.h i) (four p A) := by
    rw [← bracket_sum,← bulk]
    unfold bracket
    have hh := hc.eq
    rw [sub_mul,mul_sub] at hh
    linear_combination (norm:=noncomm_ring) hh
  rw [he,bracket,Finset.mul_sum,Finset.sum_mul,← Finset.sum_sub_distrib]
  refine (norm_sum_le ..).trans ((Finset.sum_le_card_nsmul _ _ (fCost J/vol s.G) ?_).trans ?_)
  · intro i _
    change ‖bracket (star (four p A)) (bracket (s.h i) (four p A))‖ ≤ _
    rw [a.reduced p i]
    refine (bracket_norm ..).trans ((mul_le_mul
      (mul_le_mul_of_nonneg_left (a.near_bound m _ _) zero_le_two)
      ((bracket_norm ..).trans (mul_le_mul
        (mul_le_mul_of_nonneg_left (m.micro.bound _) zero_le_two) (a.near_bound m _ _)
          (norm_nonneg _) (by positivity))) (norm_nonneg _) (by positivity)).trans_eq ?_)
    rw [← side_sq]
    unfold fCost
    ring
  · rw [Finset.card_univ,nsmul_eq_mul,← vol,mul_div_cancel₀ _ (vol_pos s.G).ne']

end LocalProbe

lemma LocalProbe.mass_average (m : Realized s J) (a : LocalProbe s J A) (r : ℝ)
    (S : Finset (AddChar s.G ℂ)) :
    ∑ p ∈ S, response m.pos.1 r (four p A) s.Ω ≤
      S.card*fCost J + 2*vol s.G*(J*(J*‖s.K s.Ω‖)) := by
  have hj := m.micro.grid.jpos
  let v := s.K s.Ω
  let f (p : AddChar s.G ℂ) := ‖four p A s.Ω‖ * ‖four p A v‖
  have ha : ∑ p, f p ≤ vol s.G*(J*(J*‖v‖)) := by
    simp only [f,four_act]
    apply cross_four _ _ hj.le (by positivity)
    · exact fun i => ((A i).le_opNorm _).trans
        (by rw [m.unit,mul_one]; exact a.bound i)
    · exact fun i => ((A i).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right (a.bound i) (norm_nonneg _))
  have hb : ∑ p ∈ S, f p ≤ vol s.G*(J*(J*‖v‖)) :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (by intros; unfold f; positivity)).trans ha
  have hc : ∑ p ∈ S, f (-p) ≤ vol s.G*(J*(J*‖v‖)) := by
    refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (by intros; unfold f; positivity)).trans ?_
    exact (Equiv.sum_comp (Equiv.neg _) f).le.trans ha
  have hd (p : AddChar s.G ℂ) : response m.pos.1 r (four p A) s.Ω ≤ fCost J + f p + f (-p) := by
    refine (response_fsum m.pos r _ m.unit).trans ?_
    rw [four_star,show (fun i => star (A i)) = A from funext a.herm]
    exact add_le_add (add_le_add (by simpa only [four_star,a.herm] using a.double m p) le_rfl) le_rfl
  refine (Finset.sum_le_sum (s:=S) (fun p _ => hd p)).trans ?_
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul]
  unfold v at hb hc
  linarith only [hb,hc]

end Holsm
