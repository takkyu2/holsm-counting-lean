module

public import Holsm.StateModel

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate
open Classical

namespace Holsm

namespace Spin

variable {σ ι : Type} [Fintype σ] [DecidableEq σ] [Fintype ι]
variable {A : Model σ ι} {p p' : Period} {J M : ℝ}
variable {I K : Type} [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K]

namespace Averaged

def flat (p : Period) (f : I ↪ Site) := Function.Injective (p.q ∘ f)

def put (p : Period) (f : I ↪ Site) (h : flat p f) (x : p.G) : I ↪ p.G where
  toFun i := x+p.q (f i)
  inj' := fun _ _ he => h (add_left_cancel he)

/-- Average over the translations of a vector, without making any
choice of a momentum or of a pure phase. -/
def sample (p : Period) (y : Spins σ p.G) (f : I ↪ Site) (Y : Op (Spins σ I)) :=
  if h : flat p f then (((vol p.G)⁻¹:ℝ):ℂ) * ∑ x, ⟪y,onSites σ (put p f h x) Y y⟫_ℂ else 0

variable {y : Spins σ p.G} {f : I ↪ Site}

lemma bound (hy : ‖y‖ = 1) (f : I ↪ Site) (Y : Op (Spins σ I)) :
    ‖sample p y f Y‖ ≤ ‖Y‖ := by
  by_cases h : flat p f
  · rw [sample,dite_eq_left h,norm_mul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr (vol_pos _))]
    refine (mul_le_mul_of_nonneg_left ((norm_sum_le ..).trans
      (Finset.sum_le_card_nsmul _ _ ‖Y‖ ?_)) (inv_nonneg.mpr (vol_pos _).le)).trans_eq ?_
    · intro x _
      refine (norm_inner_le_norm ..).trans ?_
      rw [hy,one_mul]
      exact ((onSites σ (put p f h x) Y).le_opNorm y).trans (by
        rw [hy,mul_one]; exact phi_norm _ _)
    · rw [nsmul_eq_mul,Finset.card_univ,← mul_assoc]
      change (vol p.G)⁻¹*vol p.G*‖Y‖ = _
      rw [inv_mul_cancel₀ (vol_pos p.G).ne',one_mul]
  · simp [sample,h]

lemma unit (hy : ‖y‖ = 1) (h : flat p f) : sample p y f 1 = 1 := by
  have he : ⟪y,y⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K,hy]; simp
  simp only [sample,dite_eq_left h,map_one,one_apply_eq_self,he,Finset.sum_const,
    Finset.card_univ,nsmul_eq_mul,mul_one]
  rw [← Complex.ofReal_natCast,← Complex.ofReal_mul]
  change (((vol p.G)⁻¹ * vol p.G : ℝ) : ℂ) = 1
  rw [inv_mul_cancel₀ (vol_pos p.G).ne',Complex.ofReal_one]

lemma linear (y : Spins σ p.G) (h : flat p f) (X Y : Op (Spins σ I)) (c : ℂ) :
    sample p y f (X+c • Y) = sample p y f X + c*sample p y f Y := by
  simp only [sample,dite_eq_left h,map_add,map_smul,add_apply,smul_apply,inner_add_right,
    inner_smul_right,Finset.sum_add_distrib,← Finset.mul_sum]
  ring

lemma pos (y : Spins σ p.G) (h : flat p f) (X : Op (Spins σ I)) :
    (sample p y f (star X*X)).im = 0 ∧ 0 ≤ (sample p y f (star X*X)).re := by
  have hh (x) := positive_square (onSites σ (put p f h x) X) y
  simp only [sample,dite_eq_left h,map_mul,map_star,Complex.mul_im,Complex.mul_re,
    Complex.ofReal_im,Complex.ofReal_re,zero_mul,sub_zero,add_zero,Complex.im_sum,Complex.re_sum]
  constructor
  · rw [Finset.sum_eq_zero (fun i _ => (hh i).1),mul_zero]
  · exact mul_nonneg (inv_nonneg.mpr (vol_pos _).le) (Finset.sum_nonneg fun i _ => (hh i).2)

lemma nest (y : Spins σ p.G) (e : I ↪ K) (g : K ↪ Site) (h : flat p g)
    (X : Op (Spins σ I)) :
    sample p y g (onSites σ e X) = sample p y (e.trans g) X := by
  have ht : flat p (e.trans g) := fun i j he => e.injective (@h (e i) (e j) he)
  simp only [sample,dite_eq_left h,dite_eq_left ht,onSites_nested]
  rfl

lemma same (y : Spins σ p.G) (h : flat p f) (X : Op (Spins σ I)) (t : Site) :
    sample p y (move t f) X = sample p y f X := by
  have ht : flat p (move t f) := by
    intro i j he
    simp only [Function.comp_apply,move_apply,map_add,add_right_inj] at he
    exact h he
  rw [sample,dite_eq_left ht,sample,dite_eq_left h]
  apply congrArg (_ * ·)
  rw [← Equiv.sum_comp (Equiv.addRight (p.q t)) (fun x => ⟪y,onSites σ (put p f h x) X y⟫_ℂ)]
  refine Finset.sum_congr rfl fun x _ => ?_
  have he : put p (move t f) ht x = put p f h (x+p.q t) :=
    Function.Embedding.ext fun i => by simp [put,add_assoc]
  rw [he]
  rfl

/-- Increasing periodic samples. The local limits need only exist along
an ultrafilter. No state from this construction is assumed metallic. -/
structure Family (σ : Type) [Fintype σ] [DecidableEq σ] where
  P : ℕ → Period
  y : ∀ i, Spins σ (P i).G
  norm : ∀ i, ‖y i‖ = 1
  large : growing (fun i => (P i).q)

namespace Family

variable (s : Family σ)

abbrev tailU : Ultrafilter ℕ := Ultrafilter.of atTop

omit [DecidableEq I] in
lemma fits (f : I ↪ Site) : ∀ᶠ i in (tailU : Filter ℕ), flat (s.P i) f := by
  let u := fun i => xy (f i)
  filter_upwards [(s.large (2*‖u‖+1)).filter_mono (Ultrafilter.of_le atTop)] with i hi
  intro j k he
  exact f.injective (hi.injective he (by
    change ‖u j‖+‖u k‖ < _
    linarith [norm_le_pi_norm u j,norm_le_pi_norm u k]))

def mean (f : I ↪ Site) (Y : Op (Spins σ I)) :=
  ul tailU fun i => sample (s.P i) (s.y i) f Y

lemma converges (f : I ↪ Site) (Y : Op (Spins σ I)) :
    Tendsto (fun i => sample (s.P i) (s.y i) f Y) (tailU : Filter ℕ) (𝓝 (s.mean f Y)) :=
  ul_tend (M:=‖Y‖) (Eventually.of_forall fun i => bound (p:=s.P i) (s.norm i) f Y)

def state : Invariant σ where
  value := s.mean
  unit f := tendsto_nhds_unique (s.converges f 1) (tendsto_const_nhds.congr'
    ((s.fits f).mono fun i hi => (unit (s.norm i) hi).symm))
  linear f X Y c := tendsto_nhds_unique (s.converges f _) (((s.converges f X).add
    ((s.converges f Y).const_mul c)).congr' ((s.fits f).mono fun i hi =>
      (linear (s.y i) hi X Y c).symm))
  pos f X := by
    have ht := s.converges f (star X*X)
    have hh := (s.fits f).mono fun i hi => pos (s.y i) hi X
    exact ⟨tendsto_nhds_unique ((Complex.continuous_im.tendsto _).comp ht)
      (tendsto_const_nhds.congr' (hh.mono fun _ h => h.1.symm)),
      ge_of_tendsto ((Complex.continuous_re.tendsto _).comp ht) (hh.mono fun _ h => h.2)⟩
  nest e f X := tendsto_nhds_unique (s.converges f _) ((s.converges (e.trans f) X).congr'
    ((s.fits f).mono fun i hi => (nest (s.y i) e f hi X).symm))
  same f X t := tendsto_nhds_unique (s.converges (move t f) X) ((s.converges f X).congr'
    ((s.fits f).mono fun i hi => (same (s.y i) hi X t).symm))

end Family

end Averaged

end Spin

end Holsm
