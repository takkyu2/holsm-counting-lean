module

public import Holsm.Leg

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate

namespace Holsm

namespace Ward

variable {ι : Type} [Fintype ι] {ρ : ι → Plane}
variable {s : Source} {J M r t δ : ℝ} {B : ι → s.G → Op s.E}
variable {p : AddChar s.G ℂ} {v q : Plane} {i j : s.G} {c b : Coeff s.G ι}

lemma potential_off (m : Observation s B J) (h : 2*J < sep s.d i j) (c : Coeff s.G ι) :
    Commute (s.h i) (potential s J B c j) := by
  apply Commute.sum_right
  intro k hk
  have ht := patch_iff.mp hk
  have hf : J < sep s.d i k := by
    linarith [m.atoms.grid.tri i k j,m.atoms.grid.sep_symm j k]
  exact commute_sum_scaled _ _ fun a _ => (m.single a).off i k hf

lemma current_off (m : Observation s B J) (h : 2*J < sep s.d i j) (c : Coeff s.G ι) :
    Commute (s.h i) (current s J B c j) := by
  have hx := m.atoms.disjoint i j (by linarith [m.atoms.grid.jpos])
  have hy := potential_off m h c
  exact (hx.mul_right hy).sub_right (hy.mul_right hx)

lemma current_far (m : Observation s B J) (h : 2*J < sep s.d i j) (c : Coeff s.G ι) :
    Commute (star (current s J B c i)) (current s J B c j) := by
  have hv := current_off m h c
  have h₁ : Commute (star (potential s J B c i)) (s.h j) := by
    have he := congrArg star (potential_off m ((m.atoms.grid.sep_symm i j) ▸ h :
      2*J < sep s.d j i) c).eq
    rw [star_mul,star_mul,m.atoms.herm] at he
    exact he
  have h₂ : Commute (star (potential s J B c i)) (potential s J B c j) := by
    simp only [potential,spread,star_sum,star_smul]
    apply Commute.sum_left
    intro k _
    apply Commute.sum_left
    intro a _
    apply Commute.smul_left
    rw [(m.single a).herm]
    exact potential_comm m _ _ _
  have hw : Commute (star (potential s J B c i)) (current s J B c j) :=
    (h₁.mul_right h₂).sub_right (h₂.mul_right h₁)
  rw [current,bracket,star_sub,star_mul,star_mul,m.atoms.herm]
  exact (hw.mul_left hv).sub_left (hv.mul_left hw)

lemma touches (h : current s J B c i ≠ 0) :
    ∃ k ∈ s.inside, sep s.d i k ≤ J := by
  classical
  by_contra! hh
  have he : potential s J B c i = 0 := by
    apply Finset.sum_eq_zero
    intro k hk
    have hi : k ∉ s.inside := fun hu => (not_lt.mpr (patch_iff.mp hk)) (hh k hu)
    simp [mask,hi]
  exact h (by simp [current,bracket,he])

lemma current_wall (m : Observation s B J) (h : current s J B c i ≠ 0) (hh : J ≤ M) :
    Commute (s.K - bulk s.h) (current s J B c i) ∧
    ∀ j, sep s.d i j ≤ s.width M → Commute (s.K - bulk s.h) (s.h j) := by
  obtain ⟨k,hk,hs⟩ := touches h
  have h₁ (j) (hj : sep s.d i j ≤ s.width J) : Commute (s.K - bulk s.h) (s.h j) := by
    obtain ⟨W,Z,he,_,hc,_,hb⟩ := m.cut
    have ht : sep s.d k j ≤ s.width J + J := by
      linarith [m.atoms.grid.tri k i j,m.atoms.grid.sep_symm i k]
    rw [he,show bulk s.h + Z + W - bulk s.h = Z + W by abel]
    exact ((hc j).1).add_left (hb k hk j ht).1
  have hj := m.atoms.grid.jpos
  have hu := h₁ i (by rw [m.atoms.grid.sep_self,Source.width];have := side_pos s.G;positivity)
  have hv : Commute (s.K - bulk s.h) (potential s J B c i) :=
    Commute.sum_right _ _ _ fun _ _ => commute_sum_scaled _ _ fun a _ => (m.single a).exterior _
  exact ⟨(hu.mul_right hv).sub_right (hv.mul_right hu),fun j hj' =>
    h₁ j (hj'.trans (s.width_anti hj hh))⟩

end Ward

end Holsm
