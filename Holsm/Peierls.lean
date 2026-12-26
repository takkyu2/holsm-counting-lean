module

public import Holsm.Thermal
public import Holsm.Copies

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate

namespace Holsm

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
variable {H : Op E} {T : ℝ}

lemma rayleigh_exp (h : IsSelfAdjoint H) {x : E} (hx : ‖x‖ = 1) (T : ℝ) :
    Real.exp (-energy H x/T) ≤
      ∑ i, ‖⟪basisH h i,x⟫_ℂ‖^2 * Real.exp (-ev h i/T) := by
  let w i := ‖⟪basisH h i,x⟫_ℂ‖^2
  have hw : ∑ i, w i = 1 := by
    unfold w
    rw [OrthonormalBasis.sum_sq_norm_inner_right,hx,one_pow]
  have he : -energy H x / T = ∑ i, w i • (-ev h i/T) := by
    rw [h_energy h x,spect,← Finset.sum_neg_distrib,Finset.sum_div]
    exact Finset.sum_congr rfl fun _ _ => by simp only [id_eq,w,smul_eq_mul]; ring
  rw [he]
  exact convexOn_exp.map_sum_le (fun _ _ => sq_nonneg _) hw (fun _ _ => Set.mem_univ _)

lemma peierls {ι : Type} [Fintype ι] {x : ι → E} (h : IsSelfAdjoint H)
    (hx : Orthonormal ℂ x) (T : ℝ) :
    (∑ a, Real.exp (-energy H (x a)/T)) ≤ thermal h T := by
  refine (Finset.sum_le_sum fun a _ => rayleigh_exp h (hx.norm_eq_one a) T).trans ?_
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← Finset.sum_mul]
  apply mul_le_of_le_one_left (Real.exp_pos _).le
  have hh := hx.sum_inner_products_le (s:=Finset.univ) (basisH h i)
  rw [(basisH h).orthonormal.norm_eq_one,one_pow] at hh
  refine le_trans (le_of_eq ?_) hh
  refine Finset.sum_congr rfl fun _ _ => ?_
  rw [← inner_conj_symm,Complex.norm_conj]

def logTrace (h : IsSelfAdjoint H) (e T : ℝ) := T*Real.log (thermal h T)-e

lemma shifted_pos (h : IsSelfAdjoint H) (h0 : 0 < thermal h T) (e : ℝ) :
    0 < ∑ i, Real.exp (-(ev h i + e)/T) := by
  have he : ∑ i, Real.exp (-(ev h i + e)/T) = thermal h T * Real.exp (-e/T) := by
    rw [thermal,Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => by rw [← Real.exp_add]; congr 1; ring
  rw [he]
  positivity

lemma weighted_peierls {ι : Type} [Fintype ι] {x : ι → E} (h : IsSelfAdjoint H)
    (hx : Orthonormal ℂ x) (ht : 0 < T) (e d : ℝ) {a : ι → ℝ}
    (he : ∀ i, energy H (x i) + e ≤ a i + d) :
    (∑ i, Real.exp (-a i/T)) * Real.exp ((e-d)/T) ≤ thermal h T := by
  rw [Finset.sum_mul]
  refine (Finset.sum_le_sum (fun i _ => ?_)).trans (peierls h hx T)
  rw [← Real.exp_add,Real.exp_le_exp,← add_div]
  exact div_le_div_of_nonneg_right (by linarith [he i]) ht.le

lemma product_sum {ι : Type} [Fintype ι] [DecidableEq ι] (h : IsSelfAdjoint H) (T : ℝ) :
    ∑ u : ι → Idx E, Real.exp (-(∑ k, ev h (u k))/T) = thermal h T ^ Fintype.card ι := by
  have he := Fintype.prod_sum (fun (_ : ι) (i : Idx E) => Real.exp (-ev h i/T))
  rw [Finset.prod_const,Finset.card_univ] at he
  rw [thermal,he]
  exact Finset.sum_congr rfl fun u _ => by
    rw [← Finset.sum_neg_distrib,Finset.sum_div,Real.exp_sum]

end Holsm
