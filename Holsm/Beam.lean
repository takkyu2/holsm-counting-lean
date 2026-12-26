module

public import Holsm.Zone

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate
open Module ContinuousLinearMap

namespace Holsm

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
variable {H Y : Op E} {e f a b R rate err B M : ℝ}
  {ι κ : Type} [Fintype ι] [Fintype κ] {v : ι → E} {A : κ → Op E}

def powerSum (v : ι → E) := ∑ i, ‖v i‖^2
def score (Y : Op E) (v : ι → E) := ∑ i, ‖Y (v i)‖^2

def Bessel (H : Op E) (M : ℝ) (v : ι → E) (B : ℝ) : Prop :=
  ∀ y ∈ levels H (Iic M), ∑ i, ‖⟪y,v i⟫_ℂ‖^2 ≤ B*‖y‖^2

def extend (A : κ → Op E) (v : ι → E) : κ × ι → E := fun i => A i.1 (v i.2)

omit [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] in
lemma powerSum_nonneg (v : ι → E) : 0 ≤ powerSum v := Finset.sum_nonneg fun _ _ => sq_nonneg _

omit [FiniteDimensional ℂ E] in
lemma bessel_single {x : E} (hx : ‖x‖ ≤ 1) (H : Op E) (M : ℝ) :
    Bessel H M (fun _ : Unit => x) 1 := by
  intro y _
  simp only [Fintype.sum_unique,one_mul]
  exact pow_le_pow_left₀ (norm_nonneg _) ((norm_inner_le_norm ..).trans
    (mul_le_of_le_one_right (norm_nonneg _) hx)) _

lemma Bessel.grow (h : Bessel H M v B) (hb : 0 ≤ B)
    (he : ∀ i, ∀ y ∈ levels H (Iic M), star (A i) y ∈ levels H (Iic M))
    (ha : ∀ y ∈ levels H (Iic M), ∑ i, ‖star (A i) y‖^2 ≤ R*‖y‖^2) :
    Bessel H M (extend A v) (R*B) := by
  intro y hy
  rw [Fintype.sum_prod_type]
  have he' (i : κ) (j : ι) : ⟪y,extend A v (i,j)⟫_ℂ = ⟪star (A i) y,v j⟫_ℂ := by
    rw [star_eq_adjoint,adjoint_inner_left]; rfl
  simp_rw [he']
  calc
    _ ≤ ∑ i, B*‖star (A i) y‖^2 := Finset.sum_le_sum (fun i _ => h _ (he i _ hy))
    _ ≤ B*(R*‖y‖^2) := by rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left (ha _ hy) hb
    _ = _ := by ring

lemma Bessel.project (h : Bessel H M v B) (hb : 0 ≤ B)
    (hh : IsSelfAdjoint H) (I : Set ℝ) :
    Bessel H M (fun i => proj hh I (v i)) B := by
  intro y hy
  have he (i : ι) : ⟪y,proj hh I (v i)⟫_ℂ = ⟪proj hh I y,v i⟫_ℂ := by
    nth_rw 2 [← proj_star hh I]
    rw [star_eq_adjoint,adjoint_inner_left]
  simp_rw [he]
  exact (h _ (proj_compat hh I hy)).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) (act_contract (proj_norm ..) _) _) hb)

omit [FiniteDimensional ℂ E] in
lemma powerSum_extend (ha : ∀ i j, ‖A i (v j)‖^2 ≤ R * ‖v j‖^2) :
    powerSum (extend A v) ≤ Fintype.card κ * (R * powerSum v) := by
  unfold powerSum
  rw [Fintype.sum_prod_type]
  refine le_trans (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ha i j) ?_
  simp [Finset.mul_sum]

omit [FiniteDimensional ℂ E] in
lemma score_extend (ha : ∀ i j, rate*‖Y (v j)‖^2 ≤ ‖Y (A i (v j))‖^2 + err*‖v j‖^2) :
    Fintype.card κ * (rate * score Y v) ≤
      score Y (extend A v) + Fintype.card κ * (err * powerSum v) := by
  have hi := Finset.sum_le_sum (s:=Finset.univ) fun i _ =>
    Finset.sum_le_sum (s:=Finset.univ) fun j _ => ha i j
  unfold score powerSum
  rw [Fintype.sum_prod_type]
  simpa only [extend,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
    ← Finset.mul_sum] using hi

lemma Bessel.rank (h : Bessel H M v B) (W : Submodule ℂ E) (hw : W ≤ levels H (Iic M))
    (hv : ∀ i, v i ∈ W) : powerSum v ≤ (finrank ℂ W : ℝ)*B := by
  let b := stdOrthonormalBasis ℂ W
  have he (i) : ‖v i‖^2 = ∑ j, ‖⟪(b j : E),v i⟫_ℂ‖^2 :=
    (b.sum_sq_norm_inner_right (⟨v i,hv i⟩ : W)).symm
  unfold powerSum
  simp_rw [he]
  rw [Finset.sum_comm]
  refine (Finset.sum_le_sum (fun j _ => h _ (hw (b j).property))).trans_eq ?_
  simp only [Submodule.norm_coe,b.orthonormal.norm_eq_one,one_pow,mul_one]
  change ∑ _j : Fin (finrank ℂ W), B = _
  simp

lemma score_project (h : IsSelfAdjoint H) (I : Set ℝ) (hy : ‖Y‖ ≤ 1) (v : ι → E) :
    score Y v ≤ 2*score Y (fun i => proj h I (v i)) +
      2*powerSum (fun i => proj h Iᶜ (v i)) := by
  simp only [score,powerSum,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => control_square _ _ ?_
  rw [← map_sub,show v i - proj h I (v i) = proj h Iᶜ (v i) from
    sub_eq_iff_eq_add'.mpr (proj_split h I _).symm]
  exact act_contract hy _

lemma powerSum_project (h : IsSelfAdjoint H) (I : Set ℝ) (v : ι → E) :
    powerSum (fun i => proj h I (v i)) ≤ powerSum v :=
  Finset.sum_le_sum fun _ _ => pow_le_pow_left₀ (norm_nonneg _) (act_contract (proj_norm ..) _) _

end Holsm
