module

public import Holsm.Relax

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate

namespace Holsm

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
variable {H Q P B A : Op E} {r C T ε t : ℝ}

lemma compression_entry (h : IsSelfAdjoint H) (f : ℝ → ℂ) (Q : Op E) (i j : Idx E) :
    ⟪basisH h i,(diag h f * bracket H Q * diag h f) (basisH h j)⟫_ℂ =
      f (ev h i) * f (ev h j) * ((ev h i:ℂ)-ev h j) * ⟪basisH h i,Q (basisH h j)⟫_ℂ := by
  have he : ⟪basisH h i,H (Q (basisH h j))⟫_ℂ = ⟪H (basisH h i),Q (basisH h j)⟫_ℂ :=
    (h.isSymmetric (basisH h i) (Q (basisH h j))).symm
  rw [apply_basis,inner_smul_left,Complex.conj_ofReal] at he
  rw [eval_mul,eval_mul,diag_inner,diag_eig h _ (apply_basis h j),map_smul,inner_smul_right,
    bracket,sub_apply,eval_mul,eval_mul,inner_sub_right,he,apply_basis,map_smul,inner_smul_right]
  ring

lemma jet_identity (h : PositiveH H) (Q : Op E) (hr : 0 < r) :
    let P := relax h.1 r
    let X := P * bracket H Q * P
    (r:ℂ) • (P * (P * mult h.1 jet r Q)) =
      mult h.1 soft r X - P * mult h.1 jet r X := by
  dsimp only
  apply mult_ext h.1
  intro i j
  rw [relax,smul_apply,eval_mul,eval_mul,inner_smul_right,diag_inner,diag_inner,sub_apply,
    inner_sub_right,eval_mul,diag_inner,
    mult_elem h.1 _ _ _ (apply_basis h.1 j) (apply_basis h.1 i),
    mult_elem h.1 _ _ _ (apply_basis h.1 j) (apply_basis h.1 i),
    mult_elem h.1 _ _ _ (apply_basis h.1 j) (apply_basis h.1 i),compression_entry]
  linear_combination ⟪basisH h.1 i,Q (basisH h.1 j)⟫_ℂ *
    factor (h.nonneg i) (h.nonneg j) hr

lemma read_norm (h : IsSelfAdjoint H) (r : ℝ) (w : Band ε) :
    ‖readMap h r w.g‖ ≤ 1 := diag_bound h zero_le_one fun _ => w.win.2.2.2.1 _

def compensation (h : IsSelfAdjoint H) (r : ℝ) (w : Band ε) :=
  diag h (fun z => w.g (z/r) * ((1 + z/r:ℝ):ℂ)^2)

lemma compensation_mul (h : PositiveH H) (hr : 0 < r) (w : Band ε) :
    compensation h.1 r w * (relax h.1 r * relax h.1 r) = readMap h.1 r w.g := by
  apply mult_ext h.1
  intro i j
  have hn := h.nonneg j
  have hp : ((1+ev h.1 j/r:ℝ):ℂ) ≠ 0 := by exact_mod_cast (by positivity : 0 < 1+ev h.1 j/r).ne'
  rw [compensation,relax,diag_mul,diag_mul,readMap,diag_eig _ _ (apply_basis h.1 j),
    diag_eig _ _ (apply_basis h.1 j),Complex.ofReal_inv]
  rw [mul_assoc (w.g _),← sq,← mul_pow,mul_inv_cancel₀ hp,one_pow,mul_one]

lemma compensation_bound (h : PositiveH H) (hr : 0 < r) (w : Band ε) :
    ‖compensation h.1 r w‖ ≤ (1+w.b)^2 := by
  apply diag_bound h.1 (sq_nonneg _)
  intro i
  have hi := h.nonneg i
  by_cases he : ev h.1 i/r ∈ Icc w.a w.b
  · rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_of_nonneg (by positivity)]
    exact (mul_le_of_le_one_left (sq_nonneg _) (w.win.2.2.2.1 _)).trans
      (pow_le_pow_left₀ (by positivity) (add_le_add le_rfl he.2) _)
  rw [w.win.2.2.1 _ he,zero_mul,norm_zero]
  exact sq_nonneg _

lemma jet_band (C : ℝ) (hc : 0 ≤ C) (w : Band ε) :
    ∃ D > 0, ∀ {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
      {H Q : Op V} {r : ℝ} (h : PositiveH H) (_ : IsSelfAdjoint Q), 0 < r →
      ‖bracket Q (bracket H Q)‖ ≤ C →
      Real.sqrt r * ‖readMap h.1 r w.g * mult h.1 jet r Q‖ ≤ D := by
  obtain ⟨A,ha⟩ := soft_time.fast
  obtain ⟨B,hb⟩ := jet_time.fast
  have hp := ha.1
  have hq := hb.1
  have hw := w.win.1.trans_le w.win.2.1
  let M := (2*A+2*B)*(1+C)
  have hm : 0 < M := by unfold M; positivity
  refine ⟨(1+w.b)^2*M,by positivity,?_⟩
  intro V _ _ _ H Q r h hQ hr hC
  let P := relax h.1 r
  let X := P * bracket H Q * P
  have hx : ‖X‖ ≤ (1+C)*Real.sqrt r := relax_force h hQ hr hC
  have hs : r*‖P*(P*mult h.1 jet r Q)‖ ≤ M*Real.sqrt r := by
    nth_rw 1 [← Real.norm_of_nonneg hr.le]
    rw [← Complex.norm_real,← norm_smul]
    change ‖(r:ℂ) • (relax h.1 r * (relax h.1 r * mult h.1 jet r Q))‖ ≤ _
    rw [jet_identity h Q hr]
    refine (norm_sub_le ..).trans ?_
    have hh := (norm_mul_le P (mult h.1 jet r X)).trans
      ((mul_le_of_le_one_left (norm_nonneg _) (relax_bound h hr)).trans (hb.bound h.1 X r))
    refine (add_le_add (ha.bound h.1 X r) hh).trans ?_
    rw [← add_mul]
    exact (mul_le_mul_of_nonneg_left hx (by positivity)).trans_eq (by unfold M; ring)
  apply le_of_mul_le_mul_right _ (Real.sqrt_pos.mpr hr)
  rw [mul_comm (Real.sqrt r),mul_assoc,← sq,Real.sq_sqrt hr.le,← compensation_mul h hr w,
    mul_assoc,mul_assoc,mul_comm _ r]
  refine (mul_le_mul_of_nonneg_left (norm_mul_le ..) hr.le).trans ?_
  rw [mul_left_comm r,mul_assoc _ M]
  exact mul_le_mul (compensation_bound h hr w) hs (by positivity) (sq_nonneg _)

end Holsm
