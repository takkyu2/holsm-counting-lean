module

public import Holsm.Cap

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate

namespace Holsm

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
variable {H Q P B A : Op E} {r C T ε t : ℝ}
variable {α D : ℝ}

open Classical in
def clipOp (X : Op E) := if h : star X = -X then (cap_exists h).choose else 0

lemma cap_safe {X : Op E} (h : star X = -X) : Capped X (clipOp X) := by
  rw [clipOp,dite_eq_left h]
  exact (cap_exists h).choose_spec

lemma Capped.star_cap {X : Op E} (h : Capped X A) : Capped (star X) (star A) := by
  constructor
  · simpa only [star_add,star_one] using (norm_star (1+A)).le.trans h.bound
  · simpa only [star_mul,star_add,star_sub,star_one] using congrArg star h.right
  · simpa only [star_mul,star_add,star_sub,star_one] using congrArg star h.left

lemma Capped.pair {X Z : Op E} (h : Capped X A) (g : Capped Z B) :
    ‖bracket A B‖ ≤ ‖bracket X Z‖ := by
  refine (h.comm B).trans ?_
  rw [bracket_sym X B,bracket_sym X Z]
  exact g.comm _

def drive (h : IsSelfAdjoint H) (r α : ℝ) (Q : Op E) :=
  ((α*Real.sqrt r:ℝ):ℂ) • mult h jet r Q

def clipped (h : IsSelfAdjoint H) (r α : ℝ) (Q : Op E) := clipOp (drive h r α Q)

lemma drive_skew (h : IsSelfAdjoint H) (r α : ℝ) (hq : IsSelfAdjoint Q) :
    star (drive h r α Q) = -drive h r α Q := by
  rw [drive,star_smul,Complex.star_def,Complex.conj_ofReal,jet_skew h hq,smul_neg]

lemma clip_cap (h : IsSelfAdjoint H) (r α : ℝ) (hq : IsSelfAdjoint Q) :
    Capped (drive h r α Q) (clipped h r α Q) := cap_safe (drive_skew h r α hq)

def selectedBand (h : IsSelfAdjoint H) (r α : ℝ) (w : Band ε) (Q : Op E) :=
  mult h w.g r (clipped h r α Q)

lemma selected_norm (h : IsSelfAdjoint H) (r α : ℝ) (w : Band ε) (hq : IsSelfAdjoint Q) :
    ‖selectedBand h r α w Q‖ ≤ 4*w.C := by
  have hc := w.fast.1
  exact (w.fast.bound h _ r).trans ((mul_le_mul_of_nonneg_left (clip_cap h r α hq).norm
    (by positivity)).trans_eq (by ring))

lemma selected_raises (h : IsSelfAdjoint H) (hr : 0 < r) (α : ℝ) (w : Band ε) (Q : Op E) :
    transfer H (selectedBand h r α w Q) (Icc (w.a*r) (w.b*r)) :=
  mult_transfer h w.win hr _

lemma selected_comm (h : IsSelfAdjoint H) (hq : IsSelfAdjoint Q) (r α : ℝ) (w : Band ε)
    (hc : Commute A H) (ha : Commute A Q) : Commute A (selectedBand h r α w Q) := by
  apply mult_comm h hc
  have he : Commute A (drive h r α Q) := by
    change _ * _ = _ * _
    rw [drive,mul_smul_comm,smul_mul_assoc,(mult_comm h hc ha _ _).eq]
  have hb := (clip_cap h r α hq).comm A
  rw [show bracket (drive h r α Q) A = 0 from sub_eq_zero.mpr he.symm.eq,norm_zero] at hb
  exact (show Commute (clipped h r α Q) A from sub_eq_zero.mp (norm_le_zero_iff.mp hb)).symm

/-- The perturbative error from saturation only costs the *unfiltered*
intensity of the first jet. The extra factor α is chosen after the
two packet estimates. -/
lemma selected_loss (h : PositiveH H) (hq : IsSelfAdjoint Q)
    (hr : 0 < r) (ha : 0 < α) (w : Band ε) {x : E} (hx : H x = 0)
    (hd : Real.sqrt r * ‖readMap h.1 r w.g * mult h.1 jet r Q‖ ≤ D) :
    α^2*r*‖readMap h.1 r w.g (jetMap h.1 r (Q x))‖^2 ≤
      2*‖selectedBand h.1 r α w Q x‖^2 + 2*(α*D)^2*(α^2*r)*‖jetMap h.1 r (Q x)‖^2 := by
  let P := readMap h.1 r w.g
  let X := drive h.1 r α Q
  let R := clipped h.1 r α Q
  have hs : Capped X R := clip_cap h.1 r α hq
  have hn : ‖P * X‖ ≤ α*D := by
    unfold X drive
    rw [mul_smul_comm,norm_smul,Complex.norm_real,Real.norm_of_nonneg (by positivity),mul_assoc]
    exact mul_le_mul_of_nonneg_left hd ha.le
  have hu : ‖P (X x) - P (R x)‖ ≤ α*D*‖X x‖ := by
    have he : R x = X x + X (R x) := by
      have he' := congrArg (fun A : Op E => A x) hs.front
      simpa only [eval_mul,add_apply,one_apply_eq_self,map_add] using he'
    rw [he,map_add,sub_add_cancel_left,norm_neg,← eval_mul]
    have hh := (norm_nonneg _).trans hn
    exact ((P*X).le_opNorm _).trans (mul_le_mul hn (hs.small x) (norm_nonneg _) hh)
  have ht := control_square _ _ hu
  have he : X x = ((α*Real.sqrt r:ℝ):ℂ) • jetMap h.1 r (Q x) := by
    rw [show X = drive h.1 r α Q from rfl,drive,smul_apply,diag_mult_zero h.1 _ _ _ hx]
    rfl
  rw [he,map_smul,norm_smul,norm_smul,Complex.norm_real,Real.norm_of_nonneg (by positivity),
    mul_pow,mul_pow α (Real.sqrt r),Real.sq_sqrt hr.le] at ht
  rw [selectedBand,diag_mult_zero h.1 _ _ _ hx]
  change _ ≤ 2*‖P (R x)‖^2 + _
  refine ht.trans_eq ?_
  simp only [mul_pow,Real.sq_sqrt hr.le]
  ring

end Holsm
