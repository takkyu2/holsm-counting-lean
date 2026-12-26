module

public import Holsm.Repeat

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate
open Classical
open ContinuousLinearMap

namespace Holsm

namespace Spin

variable {σ ι : Type} [Fintype σ] [DecidableEq σ] [Fintype ι]
variable {A : Model σ ι} {p p' : Period} {J M : ℝ}
variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
variable {I K : Type} [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K]
variable {r : Representation σ F} {X X' Y Y' : Op F} {t : Site}

variable {f : I ↪ Site} (u : Operation (Spins σ I))
variable (r : Representation σ F) (d : Spaced p f)

namespace Operation

def readout (g : K ↪ Site) (B : Op (Spins σ K)) (c : p.G) (d : Spaced p f) :=
  ⟪r.v,u.batch r d c (touch g f) (r.π g B) r.v⟫_ℂ

lemma readout_shift (g : K ↪ Site) (B : Op (Spins σ K)) (c : p.G) (t : Site) :
    u.readout r (move t g) B (p.q t + c) d = u.readout r g B c d := by
  have he : touch (move t g) f = (touch g f).image (t+·) := by
    ext z
    rw [touches_move,Finset.mem_image]
    constructor
    · intro h
      exact ⟨_,h,by abel⟩
    · rintro ⟨w,hw,rfl⟩
      rwa [add_sub_cancel_left]
  rw [readout,he]
  exact (u.batch_move r d c _ (Representation.Along.localOp r g B t)).expect

/-- An infinite repetition of a local two-outcome operation on a sublattice,
averaged over its translates. Each individual evaluation is finite. -/
def trial (u : Operation (Spins σ I)) (r : Representation σ F) (d : Spaced p f) :
    Invariant σ where
  value g B := (((vol p.G)⁻¹:ℝ):ℂ) * ∑ c, u.readout r g B c d
  unit g := by
    have he : ⟪r.v,r.v⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K,r.unit]; simp
    simp only [readout,map_one,u.batch_unit,one_apply_eq_self,he,Finset.sum_const,
      Finset.card_univ,nsmul_eq_mul,mul_one]
    rw [← Complex.ofReal_natCast,← Complex.ofReal_mul]
    change (( (vol p.G)⁻¹ * vol p.G : ℝ) : ℂ) = 1
    rw [inv_mul_cancel₀ (vol_pos p.G).ne',Complex.ofReal_one]
  linear g X Y c := by
    simp only [readout,map_add,map_smul,add_apply,smul_apply,inner_add_right,inner_smul_right,
      Finset.sum_add_distrib,← Finset.mul_sum]
    ring
  pos g X := by
    have hh (c : p.G) :
        (u.readout r g (star X*X) c d).im = 0 ∧ 0 ≤ (u.readout r g (star X*X) c d).re := by
      rw [readout,map_mul,map_star]
      exact u.batch_pos r d c _ (positive_square _) r.v
    simp only [Complex.mul_im,Complex.mul_re,Complex.ofReal_im,Complex.ofReal_re,
      zero_mul,sub_zero,add_zero,Complex.im_sum,Complex.re_sum]
    constructor
    · rw [Finset.sum_eq_zero (fun i _ => (hh i).1),mul_zero]
    · exact mul_nonneg (inv_nonneg.mpr (vol_pos _).le)
        (Finset.sum_nonneg fun i _ => (hh i).2)
  nest e g X := by
    apply congrArg (_ * ·)
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [readout,readout,r.nest,u.batch_restrict r d c _ _ _ (touch_trans e g f)]
  same g X t := by
    apply congrArg (_ * ·)
    rw [← Equiv.sum_comp (Equiv.addLeft (p.q t)) (fun c => u.readout r (move t g) X c d)]
    exact Finset.sum_congr rfl fun c _ => u.readout_shift r d g X c t

end Operation

end Spin

end Holsm
