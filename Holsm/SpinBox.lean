module

public import Holsm.Cells

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate
open Classical

namespace Holsm

namespace Spin

variable {σ ι : Type} [Fintype σ] [DecidableEq σ] [Fintype ι]
variable {A : Model σ ι} {p p' : Period} {J M : ℝ}
variable [Nonempty σ]

namespace Room

/-- The periodic Hamiltonian with its ground energy subtracted, and
the interpolated local charge with the exact same total as the physical one. -/
abbrev box (a : Room A p J) : Box where
  G := p.G
  E := Spins σ p.G
  d := p.d
  h x := a.term x - ((a.bottom/vol p.G:ℝ):ℂ) • 1
  n := density A p

variable (a : Room A p J)

lemma H : a.box.H = bulk a.term - (a.bottom:ℂ) • (1:Op (Spins σ p.G)) := by
  change (∑ i, (a.term i - ((a.bottom/vol p.G:ℝ):ℂ) • 1)) = _
  rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,← Nat.cast_smul_eq_nsmul ℂ,
    smul_smul,← Complex.ofReal_natCast,← Complex.ofReal_mul]
  change bulk a.term - ((vol p.G*(a.bottom/vol p.G):ℝ):ℂ) • 1 = _
  rw [mul_div_cancel₀ _ (vol_pos p.G).ne']

lemma raw : a.box.H + (a.bottom:ℂ) • 1 = bulk a.term := by
  rw [a.H,sub_add_cancel]

lemma Q : a.box.Q = ∑ i, totalQ (atom A p i) := a.total

lemma micro_box (hm : more (3*J) ≤ M) : Micro a.box.d a.box.h a.box.n M := by
  have h := a.micro.increase hm
  have hv := vol_pos p.G
  have hb : |a.bottom / vol p.G| ≤ J := by
    rw [abs_div,abs_of_pos hv,div_le_iff₀ hv,mul_comm J]
    exact a.bottom_bound
  refine ⟨h.grid,?_,h.charge,?_,h.amount,?_,?_,h.abelian,?_,h.integer⟩
  · intro i
    simp only [box,star_sub,a.herm,star_smul,Complex.star_def,Complex.conj_ofReal,star_one]
  · intro i
    change ‖a.term i - ((a.bottom/vol p.G:ℝ):ℂ) • 1‖ ≤ M
    refine (norm_sub_le ..).trans ?_
    rw [norm_smul,Complex.norm_real,Real.norm_eq_abs]
    have hc : ‖(1:Op (Spins σ p.G))‖ ≤ 1 :=
      (1:Op (Spins σ p.G)).opNorm_le_bound zero_le_one fun v => by simp
    have he := more_ge (show 0 < 3*J by linarith [a.size.one])
    linarith [a.bound i,a.size.one,mul_le_of_le_one_right (abs_nonneg (a.bottom/vol p.G)) hc]
  · intro i j hij
    exact ((h.disjoint i j hij).sub_left ((Commute.one_left _).smul_left _)).sub_right
      ((Commute.one_right _).smul_right _)
  · intro i j hij
    exact (h.off i j hij).sub_left ((Commute.one_left _).smul_left _)
  · intro i
    exact (h.conserve i).sub_left ((Commute.one_left _).smul_left _)

end Room

lemma Regular.physical (a : Regular A p J) (hm : more (3*J) ≤ M) (hM : 40*J ≤ M) :
    a.room.box.Physical M := by
  have hj := a.size.pos
  refine ⟨a.room.micro_box hm,?_,?_,?_⟩
  · change side p.G/M ≤ breadth (disp p.line)
    refine le_trans ?_ (p.shortest.width a.space a.shape.size).1
    rw [div_div,mul_comm J]
    exact div_le_div_of_nonneg_left (side_pos p.G).le (by positivity) hM
  · rw [a.room.H]
    exact a.room.nonneg
  · rw [a.room.H]
    exact a.room.attain

end Spin

end Holsm
