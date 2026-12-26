module

public import Holsm.Packing
public import Holsm.Lattice

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate
open Module

namespace Holsm

variable {a b J R S L V r κ : ℝ}

/-- Rounding the number of insertions only after fixing the boundary
budget. The auxiliary descent length n is an integer multiple of m. -/
def admissible (a b J R S κ L V r : ℝ) : Prop :=
  ∃ m n : ℕ, 0 < n ∧ m ≤ n ∧
    4*J*L+m*(b*r) < n*(a*r) ∧ 4*n*(R/r^2) ≤ S*V*r ∧
    κ/2*V*r^3 ≤ m ∧ κ*a/2*V*r^4 ≤ 0+m*(a*r) ∧
    4*J*L+m*(b*r) ≤ 2*κ*b*V*r^4

lemma steps (ha : 0 < a) (hb : 0 < b) (_hj : 0 < J) (hR : 0 < R) (hS : 0 < S) :
    ∃ κ D : ℝ, 0 < κ ∧ 0 < D ∧ ∀ L V r : ℝ, 1 ≤ L → L^2 = V →
    r ∈ Ioc (0:ℝ) 1 → D ≤ L*r^4 → admissible a b J R S κ L V r := by
  obtain ⟨k,hk⟩ := exists_nat_gt (2*b/a)
  have hk' : (0:ℝ) < k := lt_trans (by positivity) hk
  have hk0 : 0 < k := by exact_mod_cast hk'
  let κ := S/(4*k*R)
  have hp : 0 < κ := by unfold κ; positivity
  refine ⟨κ,max (2/κ) (8*J/(κ*b)),hp,by positivity,?_⟩
  intro L V r hL he hr hd
  have h₀ := hr.1
  have hl : 0 < L := by linarith
  have hv : 0 < V := he ▸ by positivity
  let m := ⌊κ*V*r^3⌋₊
  have h₁ : 2 ≤ κ*V*r^3 := by
    have hi := (div_le_iff₀' hp).mp ((le_max_left ..).trans hd)
    refine hi.trans (le_trans ?_ (le_of_eq (mul_assoc ..).symm))
    exact mul_le_mul_of_nonneg_left (mul_le_mul ((le_self_pow₀ hL
      (by decide : 2 ≠ 0)).trans_eq he) (pow_le_pow_of_le_one h₀.le hr.2 (by decide))
      (by positivity) hv.le) hp.le
  have hm : 0 < m := Nat.floor_pos.mpr (by linarith)
  have hml : κ/2*V*r^3 ≤ m := by
    change κ/2*V*r^3 ≤ (↑⌊κ*V*r^3⌋₊:ℝ)
    linarith [Nat.lt_floor_add_one (κ*V*r^3)]
  have hmu : (m:ℝ) ≤ κ*V*r^3 := Nat.floor_le (by positivity)
  have hw : 4*J*L ≤ m*(b*r) := by
    have hi := (div_le_iff₀ (by positivity : 0 < κ*b)).mp ((le_max_right ..).trans hd)
    have hh := mul_le_mul_of_nonneg_right hi hl.le
    have hx : 4*J*L ≤ κ/2*V*r^3*(b*r) := by rw [← he]; linarith
    exact hx.trans (mul_le_mul_of_nonneg_right hml (by positivity))
  refine ⟨m,k*m,Nat.mul_pos hk0 hm,Nat.le_mul_of_pos_left _ hk0,?_,?_,hml,?_,?_⟩
  · push_cast
    have hh := mul_lt_mul_of_pos_right ((div_lt_iff₀ ha).mp hk)
      (show 0 < (m:ℝ)*r by positivity)
    linarith
  · push_cast
    have hc : 4*(k:ℝ)*R*κ = S := by unfold κ; field_simp
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hmu hk'.le) (by norm_num : (0:ℝ) ≤ 4))
      (by positivity : 0 ≤ R/r^2)).trans_eq ?_
    calc
      _ = (4*k*R*κ)*V*r := by field_simp
      _ = _ := by rw [hc]
  · linarith [mul_le_mul_of_nonneg_right hml (show 0 ≤ a*r by positivity)]
  · linarith [mul_le_mul_of_nonneg_right hmu (show 0 ≤ b*r by positivity)]

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
variable {ι : Type} [Fintype ι] {A : ι → Op E} {H : Op E} {W : Submodule ℂ E} {x : E}

lemma extensive_pack (h : PositiveH H) (ha : 0 < a) (hr : 0 < r) (hR : 0 < R)
    (ht : ∀ i, transfer H (A i) (Icc (a*r) (b*r))) (hrow : rowBound A (R/r^2))
    (hw : ∀ i, ∀ y ∈ W, A i y ∈ W) (hx : x ∈ band H W 0 (4*J*L)) (hz : x ≠ 0)
    (hs : S*V*r*‖x‖^2 ≤ weight A x) (hstep : admissible a b J R S κ L V r) :
    Real.exp (κ/2*Real.log 2*V*r^3) ≤
      finrank ℂ (band H W (κ*a/2*V*r^4) (2*κ*b*V*r^4)) := by
  obtain ⟨m,n,hn,hm,he,hd,hl,hl',hu⟩ := hstep
  have hcount := packing h ht hrow (by positivity) (by positivity) hw hx hz hn hm he
    ((mul_le_mul_of_nonneg_right hd (sq_nonneg _)).trans hs)
  have hsub : band H W (0+m*(a*r)) (4*J*L+m*(b*r)) ≤
      band H W (κ*a/2*V*r^4) (2*κ*b*V*r^4) :=
    inf_le_inf (levels_mono H (Icc_subset_Icc hl' hu)) le_rfl
  refine le_trans ?_ (hcount.trans (Nat.cast_le.mpr (Submodule.finrank_mono hsub)))
  have hh := mul_le_mul_of_nonneg_right hl (Real.log_nonneg (by norm_num : 1 ≤ (2:ℝ)))
  rw [← Real.exp_log (by positivity : 0 < (2:ℝ)^m),Real.log_pow,Real.exp_le_exp]
  linarith

end Holsm
