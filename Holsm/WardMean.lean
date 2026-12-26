module

public import Holsm.Ward

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate

namespace Holsm

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
variable {H A B : Op E} {r : ℝ} {x : E}
variable {G : Type} [AddCommGroup G] [Fintype G]

namespace Ward

def wardError (D ε : ℝ) := 2*(3*(D*(D*ε))+(D*ε)^2)

lemma mean (h : PositiveH H) (hr : r ∈ Ioc (0:ℝ) 1)
    {A : G → Op E} {D : ℝ} (hh : ∀ i, ‖A i‖ ≤ D) (hd : 0 ≤ D) (hx : ‖x‖ = 1)
    (S : Finset (AddChar G ℂ)) :
    |r^2*((∑ p ∈ S, response h.1 r (four p A) x) - ∑ p ∈ S, energy (diamag H (four p A)) x) +
      ∑ p ∈ S, response h.1 r (bracket H (four p A)) x| ≤ vol G * wardError D ‖H x‖ := by
  rw [← Finset.sum_sub_distrib,Finset.mul_sum,← Finset.sum_add_distrib]
  have he : ∑ p : AddChar G ℂ, error H (star (four p A)) x =
      ∑ p : AddChar G ℂ, error H (four p (fun i => star (A i))) x := by
    simp only [four_star]
    exact Equiv.sum_comp (Equiv.neg _) (fun p => error H (four p (fun i => star (A i))) x)
  refine (Finset.abs_sum_le_sum_abs ..).trans ((Finset.sum_le_sum fun p _ =>
    identity h hr (four p A) x).trans ?_)
  refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    (by intros; unfold error; positivity)).trans ?_
  rw [Finset.sum_add_distrib,he]
  exact (add_le_add (sum_error H hh hd hx)
    (sum_error H (fun i => (norm_star _).le.trans (hh i)) hd hx)).trans_eq
      (by unfold wardError; ring)

end Ward

end Holsm
