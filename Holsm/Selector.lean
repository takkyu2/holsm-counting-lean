module

public import Holsm.Functional
public import Holsm.Detector

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate

namespace Holsm

/-- A smooth, exactly normalized two-outcome partition on [-M,M]. -/
structure SplitFn (a M : ℝ) (f g : ℝ → ℝ) : Prop where
  left : smoothReal f
  right : smoothReal g
  unit : ∀ x, |x| ≤ M → f x ^2 + g x ^2 = 1
  lower : ∀ x, |x| ≤ M → x < a → f x = 0
  upper : ∀ x, |x| ≤ M → 2*a ≤ x → g x = 0

variable {a M : ℝ} {f g : ℝ → ℝ}

lemma SplitFn.exists (ha : 0 < a) (hm : 0 < M) : ∃ f g, SplitFn a M f g := by
  let b : ContDiffBump (M+2*a) := ⟨M,M+a,hm,by linarith⟩
  let c : ContDiffBump (0:ℝ) := ⟨M,M+1,hm,by linarith⟩
  let u (x : ℝ) := Real.pi/2*b x
  let f (x : ℝ) := c x * Real.sin (u x)
  let g (x : ℝ) := c x * Real.cos (u x)
  have hu : ContDiff ℝ (↑(⊤ : ℕ∞)) u := contDiff_const.mul b.contDiff
  have hs (v : ℝ → ℝ) (hv : ContDiff ℝ (↑(⊤ : ℕ∞)) v) :
      smoothReal (fun x => c x * v x) :=
    ⟨(c.hasCompactSupport.mul_right (f':=v)).comp_left (g:=Complex.ofReal) (by simp),
      Complex.ofRealCLM.contDiff.comp (c.contDiff.mul hv)⟩
  refine ⟨f,g,hs _ hu.sin,hs _ hu.cos,?_,?_,?_⟩
  · intro x hx
    have hc : c x = 1 := c.one_of_mem_closedBall (by rw [Metric.mem_closedBall,Real.dist_eq,sub_zero]; exact hx)
    simp only [f,g,hc,one_mul,Real.sin_sq_add_cos_sq]
  · intro x _ hx
    have hh : b x = 0 := b.zero_of_le_dist (by
      rw [Real.dist_eq]
      change M+a ≤ _
      linarith [neg_le_abs (x-(M+2*a))])
    simp [f,u,hh]
  · intro x hx hy
    have hh : b x = 1 := b.one_of_mem_closedBall (by
      rw [Metric.mem_closedBall,Real.dist_eq,abs_le]
      change -M ≤ _ ∧ _ ≤ M
      constructor <;> linarith [(abs_le.mp hx).2])
    simp [g,u,hh]

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

variable {H X Y : Op E}

def calcR (h : IsSelfAdjoint Y) (f : ℝ → ℝ) := diag h (fun x => (f x:ℂ))

lemma calcR_star (h : IsSelfAdjoint Y) (f : ℝ → ℝ) : star (calcR h f) = calcR h f :=
  diag_real _ _

lemma ev_abs (h : IsSelfAdjoint Y) (i : Idx E) : |ev h i| ≤ ‖Y‖ := by
  have hi := Y.le_opNorm (basisH h i)
  rw [apply_basis,norm_smul,Complex.norm_real,Real.norm_eq_abs,
    (basisH h).orthonormal.norm_eq_one,mul_one,mul_one] at hi
  exact hi

lemma split_unit (h : IsSelfAdjoint Y) (hm : ‖Y‖ ≤ M) (a : SplitFn a M f g) :
    calcR h f * calcR h f + calcR h g * calcR h g = 1 := by
  rw [calcR,calcR,diag_mul,diag_mul,← diag_add]
  apply mult_ext h
  intro i j
  rw [diag_eig h _ (apply_basis h j)]
  have hh := a.unit (ev h j) ((ev_abs h j).trans hm)
  have he : (f (ev h j):ℂ) * f (ev h j) + (g (ev h j):ℂ)*g (ev h j) = 1 :=
    by exact_mod_cast (show f (ev h j)*f (ev h j) + g (ev h j)*g (ev h j) = 1 by
      simpa only [sq] using hh)
  rw [he,one_smul]; rfl

lemma split_bound (h : IsSelfAdjoint Y) (hm : ‖Y‖ ≤ M) (hs : SplitFn a M f g) :
    ‖calcR h f‖ ≤ 1 ∧ ‖calcR h g‖ ≤ 1 := by
  constructor <;> apply diag_bound h zero_le_one <;> intro i <;>
    rw [Complex.norm_real,Real.norm_eq_abs,abs_le] <;>
    have := hs.unit (ev h i) ((ev_abs h i).trans hm) <;> constructor <;>
    nlinarith [sq_nonneg (f (ev h i)),sq_nonneg (g (ev h i))]

lemma calcR_gap (h : IsSelfAdjoint Y) (x : E) (f : ℝ → ℝ) (a : ℝ) :
    energy Y (calcR h f x) - a*‖calcR h f x‖^2 =
    ∑ i, (ev h i - a)*(f (ev h i))^2*‖⟪basisH h i,x⟫_ℂ‖^2 := by
  rw [h_energy h,calcR,diag_norm,spect,spect,Finset.mul_sum,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [diag_inner,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,id_eq]
  ring

lemma split_lo (h : IsSelfAdjoint Y) (hm : ‖Y‖ ≤ M) (hs : SplitFn a M f g) (x : E) :
    a * ‖calcR h f x‖^2 ≤ energy Y (calcR h f x) := by
  rw [← sub_nonneg,calcR_gap h x f]
  refine Finset.sum_nonneg fun i _ => ?_
  rcases lt_or_ge (ev h i) a with ht|ht
  · simp [hs.lower _ ((ev_abs h i).trans hm) ht]
  exact mul_nonneg (mul_nonneg (sub_nonneg.mpr ht) (sq_nonneg _)) (sq_nonneg _)

lemma split_hi (h : IsSelfAdjoint Y) (hm : ‖Y‖ ≤ M) (hs : SplitFn a M f g) (x : E) :
    energy Y (calcR h g x) ≤ 2*a*‖calcR h g x‖^2 := by
  rw [← sub_nonpos,calcR_gap h x g]
  refine Finset.sum_nonpos fun i _ => ?_
  rcases le_total (ev h i) (2*a) with ht|ht
  · exact mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht) (sq_nonneg _)) (sq_nonneg _)
  simp [hs.upper _ ((ev_abs h i).trans hm) ht]

lemma split_error (h : IsSelfAdjoint Y) (hm : ‖Y‖ ≤ M) (hs : SplitFn a M f g)
    (X : Op E) (x : E) (hx : ‖x‖ ≤ 1) :
    |energy X (calcR h f x) + energy X (calcR h g x) - energy X x| ≤
      (‖bracket (calcR h f) (bracket X (calcR h f))‖ +
       ‖bracket (calcR h g) (bracket X (calcR h g))‖)/2 := by
  let F := calcR h f
  let G := calcR h g
  have hi : F*F + G*G = 1 := split_unit h hm hs
  have he : bracket F (bracket X F) + bracket G (bracket X G) =
      F*X*F+G*X*G-X+(F*X*F+G*X*G-X) := by
    calc
      _ = 2*(F*X*F+G*X*G)-(F*F+G*G)*X-X*(F*F+G*G) := by unfold bracket; noncomm_ring
      _ = _ := by rw [hi]; noncomm_ring
  have hu (Z : Op E) : |energy Z x| ≤ ‖Z‖ := by
    exact (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm ..).trans
      ((mul_le_of_le_one_left (norm_nonneg _) hx).trans ((Z.le_opNorm _).trans
        (mul_le_of_le_one_right (norm_nonneg _) hx))))
  have hb := (hu (bracket F (bracket X F) + bracket G (bracket X G))).trans (norm_add_le ..)
  rw [he] at hb
  have hh (A : Op E) (ha : star A = A) :
      ⟪x,A (X (A x))⟫_ℂ = ⟪A x,X (A x)⟫_ℂ := by
    rw [← ContinuousLinearMap.adjoint_inner_left,← ContinuousLinearMap.star_eq_adjoint,ha]
  simp only [energy,add_apply,sub_apply,eval_mul,inner_add_right,inner_sub_right,
    hh F (calcR_star h f),hh G (calcR_star h g),Complex.add_re,Complex.sub_re] at hb
  rw [abs_le] at hb ⊢
  change -( (‖bracket F (bracket X F)‖ + ‖bracket G (bracket X G)‖)/2) ≤
      energy X (F x)+energy X (G x)-energy X x ∧
      energy X (F x)+energy X (G x)-energy X x ≤ _
  unfold energy
  constructor <;> linarith only [hb.1,hb.2]

lemma spectralLip.comm {L : ℝ} (hf : spectralLip f L) (h : IsSelfAdjoint Y) (X : Op E) :
    ‖bracket (calcR h f) X‖ ≤ L*‖bracket Y X‖ := hf.2 h X

lemma bracket_sign (X Y : Op E) : bracket X Y = -bracket Y X := by simp [bracket]

lemma spectralLip.twice {L : ℝ} (hf : spectralLip f L) (h : IsSelfAdjoint Y) (X : Op E) :
    ‖bracket (calcR h f) (bracket X (calcR h f))‖ ≤ L^2*‖bracket Y (bracket X Y)‖ := by
  let F := calcR h f
  have he : Commute F Y := (diag_commute h (Commute.refl Y) _).symm
  have hh : bracket Y (bracket X F) = bracket (bracket Y X) F := by
    calc
      _ = bracket (bracket Y X) F + bracket X (bracket Y F) := by unfold bracket; noncomm_ring
      _ = _ := by
        rw [show bracket Y F = 0 from sub_eq_zero.mpr he.symm.eq]
        simp [bracket]
  refine (hf.comm h _).trans ?_
  rw [hh,bracket_flip (bracket Y X)]
  rw [sq,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hf.1.le
  refine (hf.comm h _).trans_eq ?_
  rw [bracket_sign Y X]
  simp only [bracket,mul_neg,neg_mul,← neg_sub',norm_neg]

end Holsm
