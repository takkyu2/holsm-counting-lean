module

public import Holsm.Dynamics

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate

namespace Holsm

variable {A : Type*} [CStarAlgebra A] {G F X Y Z : A} {t T C : ℝ} {f g : ℝ → A}

def mean (T : ℝ) (f : ℝ → A) := T⁻¹ • ∫ s in (0:ℝ)..T, f s

lemma mean_map (L : A →L[ℝ] A) (hf : Continuous f) (T : ℝ) :
    L (mean T f) = mean T (fun s => L (f s)) := by
  rw [mean,mean,map_smul,L.intervalIntegral_comp_comm (hf.intervalIntegrable _ _)]

lemma mean_left (X : A) (hf : Continuous f) (T : ℝ) :
    X * mean T f = mean T (fun s => X * f s) :=
  mean_map (ContinuousLinearMap.mul ℝ A X) hf T

lemma mean_right (X : A) (hf : Continuous f) (T : ℝ) :
    mean T f * X = mean T (fun s => f s * X) :=
  mean_map ((ContinuousLinearMap.mul ℝ A).flip X) hf T

lemma mean_add (hf : Continuous f) (hg : Continuous g) (T : ℝ) :
    mean T (fun s => f s + g s) = mean T f + mean T g := by
  rw [mean,intervalIntegral.integral_add (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _),
    smul_add,mean,mean]

lemma mean_sub (hf : Continuous f) (hg : Continuous g) (T : ℝ) :
    mean T (fun s => f s - g s) = mean T f - mean T g := by
  rw [mean,intervalIntegral.integral_sub (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _),
    smul_sub,mean,mean]

lemma mean_const (hT : 0 < T) (X : A) : mean T (fun _ => X) = X := by
  rw [mean,intervalIntegral.integral_const,sub_zero,inv_smul_smul₀ hT.ne']

lemma mean_bound (hT : 0 < T) (h : ∀ s ∈ Icc 0 T, ‖f s‖ ≤ C) :
    ‖mean T f‖ ≤ C := by
  have hb := intervalIntegral.norm_integral_le_of_norm_le_const
    (a:=0) (b:=T) (f:=f) (C:=C) (by
      rw [uIoc_of_le hT.le]
      exact fun s hs => h s ⟨hs.1.le,hs.2⟩)
  rw [mean,norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_le_iff₀ hT]
  simpa only [sub_zero,abs_of_pos hT,mul_comm C] using hb

def smear (T : ℝ) (G X : A) : ℕ → A
  | 0 => X
  | n+1 => mean T (evolve G (smear T G X n))

lemma mean_evo (G : A) (hf : Continuous f) (T u : ℝ) :
    evolve G (mean T f) u = mean T (fun s => evolve G (f s) u) := by
  simp only [evolve]
  rw [mean_left _ hf,mean_right (f:=fun s => NormedSpace.exp (u • G) * f s) _ (continuous_const.mul hf)]

lemma smear_diff (hT : 0 < T) (n : ℕ)
    (h : ∀ t ∈ Icc 0 (n*T), ‖evolve G X t - evolve F Y t‖ ≤ C) :
    ‖smear T G X n - smear T F Y n‖ ≤ C := by
  suffices ∀ u ∈ Icc (0:ℝ) 0,
      ‖evolve G (smear T G X n) u - evolve F (smear T F Y n) u‖ ≤ C by
    simpa only [evolve_zero] using this 0 ⟨le_rfl,le_rfl⟩
  suffices ∀ (k : ℕ) (u : ℝ), 0 ≤ u → u + k*T ≤ n*T →
      ‖evolve G (smear T G X k) u - evolve F (smear T F Y k) u‖ ≤ C by
    exact fun u hu => this n u hu.1 (by linarith [hu.2])
  intro k
  induction k with
  | zero =>
    intro u hu hub
    simpa only [smear] using h u ⟨hu,by simpa using hub⟩
  | succ k ih =>
    intro u hu hub
    let c (P B : A) := ((continuous_const (y:=NormedSpace.exp (u • P))).mul (evo_cont P (smear T P B k))).mul
      (continuous_const (y:=NormedSpace.exp (u • (-P))))
    rw [smear,smear,mean_evo _ (evo_cont ..),mean_evo _ (evo_cont ..),
      ← mean_sub (f:=fun s => evolve G (evolve G (smear T G X k) s) u)
        (g:=fun s => evolve F (evolve F (smear T F Y k) s) u)
        (by unfold evolve; exact c G X) (by unfold evolve; exact c F Y)]
    apply mean_bound hT
    intro s hs
    rw [evo_add,evo_add]
    push_cast at hub
    exact ih (u+s) (by linarith [hs.1]) (by linarith [hs.2])

lemma smear_star (hg : star G = -G) (hx : star X = X) (T : ℝ) (n : ℕ) :
    star (smear T G X n) = smear T G X n := by
  induction n with
  | zero => exact hx
  | succ n ih =>
    rw [smear]
    have hh := mean_map (starL ℝ : A ≃L[ℝ] A).toContinuousLinearMap
      (evo_cont G (smear T G X n)) T
    change star _ = mean T (fun s => star (evolve G (smear T G X n) s)) at hh
    rw [hh]
    congr 1
    funext s
    simp only [evolve,star_mul,NormedSpace.star_exp,star_smul,star_trivial,
      star_neg,hg,neg_neg,ih,mul_assoc]

lemma smear_add (T : ℝ) (G X Y : A) (n : ℕ) :
    smear T G (X+Y) n = smear T G X n + smear T G Y n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [smear,smear,smear,ih,← mean_add (evo_cont ..) (evo_cont ..)]
    congr 1
    funext s
    simp only [evolve,mul_add,add_mul]

lemma smear_left (h : Commute Z G) (T : ℝ) (X : A) (n : ℕ) :
    Z * smear T G X n = smear T G (Z*X) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [smear,smear,mean_left _ (evo_cont ..),← ih]
    simp_rw [evo_comm h]

lemma smear_right (h : Commute Z G) (T : ℝ) (X : A) (n : ℕ) :
    smear T G X n * Z = smear T G (X*Z) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [smear,smear,mean_right _ (evo_cont ..),← ih]
    simp_rw [evo_comm' h]

lemma smear_comm (hg : Commute Z G) (hx : Commute Z X) (T : ℝ) (n : ℕ) :
    Commute Z (smear T G X n) := by
  rw [Commute,SemiconjBy,smear_left hg,smear_right hg,hx.eq]

lemma smear_cov {U : A} (hg : U*G=F*U) (hx : U*X=Y*U) (T : ℝ) (n : ℕ) :
    U * smear T G X n = smear T F Y n * U := by
  let _ : NormedAlgebra ℚ A := .restrictScalars ℚ ℂ A
  have hh (B D : A) (h : U*B=D*U) (s : ℝ) :
      U * evolve G B s = evolve F D s * U := by
    have hi (C K : A) (he : U*C=K*U) :
        U * NormedSpace.exp (s • C) = NormedSpace.exp (s • K) * U :=
      SemiconjBy.exp_right (by
        change U * (s • C) = (s • K) * U
        rw [mul_smul_comm,he,smul_mul_assoc])
    rw [evolve,evolve,← mul_assoc,← mul_assoc,hi G F hg,mul_assoc _ U,h]
    simp only [mul_assoc,hi (-G) (-F) (by simp [hg])]
  induction n with
  | zero => exact hx
  | succ n ih =>
    rw [smear,smear,mean_left _ (evo_cont ..),mean_right _ (evo_cont ..)]
    exact congrArg (mean T) (funext (hh _ _ ih))

lemma smear_idle (hg : star G = -G) (h : Commute G X) (hT : 0 < T) (n : ℕ) :
    smear T G X n = X := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [smear,ih]
    have he : evolve G X = fun _ => X := by
      funext s
      have hs : NormedSpace.exp (s • -G) = star (NormedSpace.exp (s • G)) := by
        rw [NormedSpace.star_exp,star_smul,star_trivial,hg]
      rw [evolve,((h.smul_left s).exp_left).eq,mul_assoc,hs,
        Unitary.mul_star_self_of_mem (unitary_t hg s),mul_one]
    rw [he,mean_const hT]

lemma avg_bracket (hg : star G = -G) (hT : 0 < T) (X : A) :
    ‖bracket G (mean T (evolve G X))‖ ≤ 2*‖X‖/T := by
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a:=0) (b:=T) (fun s _ => evolve_ode G X s)
    (by apply Continuous.intervalIntegrable
        exact (continuous_const.mul (evo_cont G X)).sub ((evo_cont G X).mul continuous_const))
  rw [bracket,mean_left _ (evo_cont ..),mean_right _ (evo_cont ..),
    ← mean_sub (f:=fun s => G * evolve G X s) (g:=fun s => evolve G X s * G)
      (continuous_const.mul (evo_cont ..)) ((evo_cont ..).mul continuous_const)]
  change ‖mean T (fun t => bracket G (evolve G X t))‖ ≤ _
  rw [mean,he,evolve_zero,norm_smul,Real.norm_of_nonneg (by positivity),
    inv_mul_eq_div]
  exact div_le_div_of_nonneg_right ((norm_sub_le ..).trans_eq (by rw [evolve_isometry hg];ring)) hT.le

end Holsm
