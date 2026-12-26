module

public import Holsm.Reset

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate

namespace Holsm

namespace Box

variable {b : Box} {s : Source} {N : BulkNet} {J T C ε r α c r₀ : ℝ}
variable {φ : Op b.E →⋆ₐ[ℂ] Op s.E} {f : b.G → s.G} {x : s.G} {z : b.G}

lemma Seam.term (p : b.Physical J) {W : Op s.E}
    (hw : ∃ S : Finset b.G, (S.card:ℝ) ≤ J ∧ ∀ j ∉ S, Commute W (φ (b.h j))) :
    ‖bracket (φ b.H) W‖ ≤ 2*J^2*‖W‖ := by
  classical
  obtain ⟨S,hS,hh⟩ := hw
  have hj := p.jpos
  have he (j : b.G) (_ : j ∈ (Finset.univ : Finset b.G)) (hj : j ∉ S) :
      bracket (φ (b.h j)) W = 0 := sub_eq_zero.mpr (hh j hj).symm.eq
  rw [H,bulk,map_sum,bracket_sum,← Finset.sum_subset (Finset.subset_univ _) he]
  have hu (j : b.G) (_ : j ∈ S) : ‖bracket (φ (b.h j)) W‖ ≤ 2*J*‖W‖ :=
    (bracket_norm ..).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left ((phi_norm φ _).trans (p.micro.bound j)) zero_le_two)
      (norm_nonneg _))
  refine (norm_sum_le ..).trans ((Finset.sum_le_card_nsmul S _ _ hu).trans ?_)
  rw [nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right hS (by positivity)).trans_eq (by ring)

lemma Seam.comm (a : b.Seam s J φ) (p : b.Physical J) :
    ‖bracket (φ b.H) s.K‖ ≤ 2*J^3*side b.G := by
  obtain ⟨Z,m,w,he,hz,hw,hh,_⟩ := a
  have hb : bracket s.K (φ b.H) = ∑ i, bracket (w i) (φ b.H) := by
    rw [he,← bracket_sum,bracket,bracket,add_mul,mul_add,add_mul,mul_add,(hz _).eq]
    abel
  have hi (i : Fin m) : ‖bracket (w i) (φ b.H)‖ ≤ 2*J^2*‖w i‖ := by
    rw [bracket_flip]
    exact Seam.term p (hh i)
  rw [bracket_flip,hb]
  refine (norm_sum_le ..).trans ((Finset.sum_le_sum (fun i _ => hi i)).trans ?_)
  rw [← Finset.mul_sum]
  exact (mul_le_mul_of_nonneg_left hw (by positivity)).trans_eq (by ring)

lemma Seam.form (a : b.Seam s J φ) (p : b.Physical J) (hk : PositiveH s.K) (v : s.E) :
    energy (φ b.H) v ≤ energy s.K v + 2*(J*side b.G)*‖v‖^2 := by
  obtain ⟨Z,m,w,he,hz,hw,_⟩ := a
  obtain ⟨u,hu,hg⟩ := p.bottom
  exact lifted_energy p.pos.1 hu hg hk he hz ((norm_sum_le ..).trans hw) v

end Box

end Holsm
