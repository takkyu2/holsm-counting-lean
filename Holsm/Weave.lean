module

public import Holsm.Stencil
public import Holsm.FSum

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
variable {B : ι → G → Op E}

def physicalMode (q : Plane) (p : AddChar G ℂ) (ρ : ι → Plane) (B : ι → G → Op E) :=
  ∑ a, orbitPhase q (ρ a) • four p (B a)

lemma four_weave (p : AddChar G ℂ) (z : κ → G) (w : ι → κ → ℝ) (B : ι → G → Op E) :
    four p (weave z w B) = ∑ a, symbolAt p z w a • four p (B a) := by
  simp only [symbolAt,Finset.sum_smul]
  simp only [four,weave,Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Equiv.sum_comp (Equiv.addRight (z k)) (fun x =>
    (side G:ℂ)⁻¹ • p (-x) • (w a k:ℂ) • B a (x-z k))]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [Equiv.coe_addRight,add_sub_cancel_right,neg_add,AddChar.map_add_eq_mul,← mul_smul]
  congr 1
  ring

omit [FiniteDimensional ℂ E] in
lemma Stencil.total (b : Stencil d ρ z w J) (B : ι → G → Op E) :
    totalQ (weave z w B) = ∑ a, totalQ (B a) := by
  unfold totalQ weave
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  have he (k : κ) : ∑ x, B a (x-z k) = ∑ x, B a x :=
    Equiv.sum_comp (Equiv.subRight (z k)) (B a)
  simp only [← Finset.smul_sum,he,← Finset.sum_smul,← Complex.ofReal_sum,b.mass,
    Complex.ofReal_one,one_smul]

omit [Fintype G] [FiniteDimensional ℂ E] in
lemma Stencil.weave_bound (b : Stencil d ρ z w J) (hb : ∀ a x, ‖B a x‖ ≤ J) (x : G) :
    ‖weave z w B x‖ ≤ J^4 := by
  have hj := zero_lt_one.trans_le b.one
  unfold weave
  refine (norm_sum_le ..).trans ((Finset.sum_le_card_nsmul _ _ (J*(J*J)) ?_).trans ?_)
  · intro a _
    refine (norm_sum_le ..).trans ((Finset.sum_le_card_nsmul _ _ (J*J) ?_).trans ?_)
    · intro k _
      rw [norm_smul,Complex.norm_real,Real.norm_eq_abs]
      exact mul_le_mul (b.bound a k) (hb _ _) (norm_nonneg _) hj.le
    · rw [nsmul_eq_mul,Finset.card_univ]
      exact mul_le_mul_of_nonneg_right b.terms (by positivity)
  · rw [nsmul_eq_mul,Finset.card_univ]
    exact (mul_le_mul_of_nonneg_right b.atoms (by positivity)).trans_eq (by ring)

omit [Fintype G] in
lemma weave_herm (hb : ∀ a x, star (B a x) = B a x) (z : κ → G) (w : ι → κ → ℝ) (x : G) :
    star (weave z w B x) = weave z w B x := by
  simp only [weave,star_sum,star_smul,hb,Complex.star_def,Complex.conj_ofReal]

omit [Fintype G] [FiniteDimensional ℂ E] in
lemma weave_comm {A : Op E} (z : κ → G) (w : ι → κ → ℝ) (x : G)
    (hb : ∀ a k, Commute A (B a (x-z k))) : Commute A (weave z w B x) :=
  Commute.sum_right _ _ _ fun _ _ => commute_sum_scaled _ _ fun _ _ => hb _ _

omit [FiniteDimensional ℂ E] in
lemma Stencil.locality (b : Stencil d ρ z w J) (hg : Grid d J) {h : G → Op E}
    (hb : ∀ a i j, J < sep d i j → Commute (h i) (B a j))
    (i j : G) (hf : 2*J < sep d i j) : Commute (h i) (weave z w B j) := by
  apply weave_comm
  intro a k
  apply hb
  have hu : sep d (j-z k) j ≤ J := by
    rw [hg.sep_symm,sep,sub_sub_cancel]
    exact b.short k
  linarith only [hu,hg.tri i (j-z k) j,hf]

omit [Fintype G] [FiniteDimensional ℂ E] in
lemma weave_cov {T : G → Op E} (z : κ → G) (w : ι → κ → ℝ)
    (hb : ∀ a i j, T i * B a j = B a (i+j) * T i) (i j : G) :
    T i * weave z w B j = weave z w B (i+j) * T i := by
  simp only [weave,Finset.mul_sum,Finset.sum_mul,mul_smul_comm,smul_mul_assoc,hb,add_sub_assoc]

end Holsm
