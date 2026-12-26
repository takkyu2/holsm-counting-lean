module

public import Holsm.SpinTorus

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate
open Classical
open Module

namespace Holsm

namespace Spin

variable {σ ι : Type} [Fintype σ] [DecidableEq σ] [Fintype ι]
variable {A : Model σ ι} {p p' : Period} {J M : ℝ}

lemma log_cost {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    x * (Real.log y-Real.log x) ≤ y-x := by
  rw [← Real.log_div hy.ne' hx.ne']
  apply (mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hy hx)) hx.le).trans
  rw [mul_sub,mul_div_cancel₀ _ hx.ne',mul_one]

namespace Torus

variable (X : Torus A) {S T : ℝ}

lemma bottom_le (i : Idx (Spins σ X.p.G)) : X.E₀ ≤ ev X.herm i :=
  csInf_le (Set.finite_range _).bddBelow (Set.mem_range_self i)

variable [Nonempty σ]

lemma zpos (T : ℝ) : 0 < thermal X.herm T := by
  have hd : 0 < finrank ℂ (Spins σ X.p.G) := by
    rw [dimension]
    exact pow_pos Fintype.card_pos _
  have : Nonempty (Idx (Spins σ X.p.G)) := ⟨⟨0,hd⟩⟩
  exact Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty

lemma positive_prob (T : ℝ) (i : Idx (Spins σ X.p.G)) : 0 < X.probability T i :=
  div_pos (Real.exp_pos _) (X.zpos T)

lemma total (T : ℝ) : ∑ i, X.probability T i = 1 := by
  unfold probability
  rw [← Finset.sum_div]
  exact div_self (X.zpos T).ne'

lemma formula (h : 0 < T) (i : Idx (Spins σ X.p.G)) :
    X.pressure T * vol X.p.G = -ev X.herm i - T * Real.log (X.probability T i) := by
  rw [pressure,ite_eq_right h.ne',div_mul_cancel₀ _ (vol_pos _).ne',probability,
    Real.log_div (Real.exp_ne_zero _) (X.zpos T).ne',Real.log_exp,mul_sub,mul_div_cancel₀ _ h.ne']
  ring

lemma cross (h : 0 ≤ S) (i : Idx (Spins σ X.p.G)) :
    -ev X.herm i ≤ X.pressure S * vol X.p.G + S * Real.log (X.probability S i) := by
  rcases h.eq_or_lt with he | hp
  · subst S
    rw [pressure,ite_eq_left rfl,div_mul_cancel₀ _ (vol_pos _).ne',zero_mul,add_zero]
    exact neg_le_neg (X.bottom_le i)
  rw [X.formula hp i,sub_add_cancel]

lemma support_term (h : 0 < T) (g : 0 ≤ S) (i : Idx (Spins σ X.p.G)) :
    X.probability T i * (X.pressure T * vol X.p.G) +
      (S-T) * (-X.probability T i * Real.log (X.probability T i)) ≤
      X.probability T i * (X.pressure S * vol X.p.G) + S * (X.probability S i-X.probability T i) := by
  rw [X.formula h i]
  have hp := X.positive_prob T i
  linarith only [mul_le_mul_of_nonneg_left (X.cross g i) hp.le,
    mul_le_mul_of_nonneg_left (log_cost hp (X.positive_prob S i)) g]

/-- The finite Gibbs entropy gives a supporting affine function even
when the comparison temperature S is zero. -/
theorem support (h : 0 < T) (g : 0 ≤ S) :
    X.pressure T + (S-T)*X.gibbs T ≤ X.pressure S := by
  have hh := Finset.sum_le_sum (s:=Finset.univ) fun i _ => X.support_term h g i
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.sum_mul,← Finset.sum_mul,
    ← Finset.mul_sum,← Finset.mul_sum,X.total,Finset.sum_sub_distrib,X.total,X.total,
    sub_self,mul_zero,add_zero,one_mul,one_mul] at hh
  apply le_of_mul_le_mul_right _ (vol_pos X.p.G)
  rw [add_mul,gibbs,mul_assoc (S-T),div_mul_cancel₀ _ (vol_pos _).ne']
  exact hh

end Torus

end Spin

end Holsm
