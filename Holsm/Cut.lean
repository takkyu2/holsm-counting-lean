module

public import Holsm.Average

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate
open ContinuousLinearMap

namespace Holsm

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

/-- Spectral cut in a sector. An additive energy shift can put the lower
spectrum in [0,b]. The upper spectrum starts at or above b+g. -/
structure Cut (H P : Op E) (b g : ℝ) : Prop where
  proj : IsStarProjection P
  herm : star H = H
  inv : Commute P H
  base : 0 ≤ b
  gap : 0 < g
  low : ‖H*P‖ ≤ b
  high : ∀ x, P x = 0 → (b+g)*‖x‖^2 ≤ energy H x

variable {H P U V X Y : Op E} {b g T : ℝ}

omit [FiniteDimensional ℂ E] in
lemma eval_mul (X Y : Op E) (x : E) : (X * Y) x = X (Y x) := rfl

lemma uiso (h : U ∈ unitary (Op E)) (x : E) : ‖U x‖ = ‖x‖ := by
  have he : star U (U x) = x := by
    rw [← eval_mul,Unitary.star_mul_self_of_mem h]; rfl
  have ha : ⟪U x,U x⟫_ℂ = ⟪x,x⟫_ℂ := by
    rw [← adjoint_inner_right, ← star_eq_adjoint,he]
  have hh := congrArg (RCLike.re : ℂ → ℝ) ha
  rw [inner_self_eq_norm_sq,inner_self_eq_norm_sq] at hh
  nlinarith [norm_nonneg x,norm_nonneg (U x)]

lemma pcontract (hp : IsStarProjection P) (X : Op E) : ‖P * X‖ ≤ ‖X‖ :=
  (norm_mul_le ..).trans (mul_le_of_le_one_left (norm_nonneg _) hp.norm_le)

lemma pcontract' (hp : IsStarProjection P) (X : Op E) : ‖X * P‖ ≤ ‖X‖ :=
  (norm_mul_le ..).trans (mul_le_of_le_one_right (norm_nonneg _) hp.norm_le)

lemma pnorm (hp : IsStarProjection P) (x : E) : ‖P x‖ ≤ ‖x‖ :=
  (P.le_opNorm x).trans (mul_le_of_le_one_left (norm_nonneg _) hp.norm_le)

lemma pfix (hp : IsStarProjection P) (x : E) : P (P x) = P x := by
  rw [← eval_mul,hp.isIdempotentElem.eq]

omit [FiniteDimensional ℂ E] in
lemma e_le (H : Op E) (x : E) : energy H x ≤ ‖x‖ * ‖H x‖ :=
  (Complex.re_le_norm _).trans (norm_inner_le_norm ..)

namespace Cut

lemma high_norm (h : Cut H P b g) {x : E} (hx : P x = 0) :
    (b+g)*‖x‖ ≤ ‖H x‖ := by
  by_cases he : x = 0
  · simp [he]
  apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr he)
  exact le_trans (by ring_nf; exact le_rfl : ‖x‖*((b+g)*‖x‖) ≤ (b+g)*‖x‖^2)
    ((h.high x hx).trans (e_le ..))

lemma low_energy (h : Cut H P b g) {x : E} (hx : P x = x) :
    energy H x ≤ b*‖x‖^2 := by
  refine (e_le ..).trans ?_
  have hi := (H*P).le_opNorm x
  rw [eval_mul,hx] at hi
  exact (mul_le_mul_of_nonneg_left
    (hi.trans (mul_le_mul_of_nonneg_right h.low (norm_nonneg _))) (norm_nonneg _)).trans_eq (by ring)

/-- Sylvester estimate without a dimension factor or a resolvent integral. -/
lemma sylvester (h : Cut H P b g) (hy : P * Y = 0) (hy' : Y * P = Y) :
    g * ‖Y‖ ≤ ‖bracket H Y‖ := by
  have hb := add_pos_of_nonneg_of_pos h.base h.gap
  have hu : (b+g)*‖Y‖ ≤ ‖H*Y‖ := by
    rw [mul_comm,← le_div_iff₀ hb]
    refine Y.opNorm_le_bound (by positivity) fun x => ?_
    rw [div_mul_eq_mul_div,le_div_iff₀ hb,mul_comm _ (b+g)]
    exact (h.high_norm (x:=Y x) (by rw [← eval_mul,hy]; rfl)).trans ((H*Y).le_opNorm x)
  have hl : ‖Y*H‖ ≤ ‖Y‖*b := by
    rw [show Y*H = Y*(H*P) by rw [← h.inv.eq,← mul_assoc,hy']]
    exact (norm_mul_le ..).trans (mul_le_mul_of_nonneg_left h.low (norm_nonneg _))
  have hd := norm_sub_norm_le (H*Y) (Y*H)
  unfold bracket
  nlinarith

lemma block (h : Cut H P b g) (X : Op E) :
    g * ‖(1-P)*X*P‖ ≤ ‖bracket H X‖ := by
  have hep := h.proj.isIdempotentElem.eq
  have ht : P*(1-P) = 0 := by rw [mul_sub,mul_one,hep,sub_self]
  have hi := h.sylvester (Y:=(1-P)*X*P)
    (by rw [← mul_assoc,← mul_assoc,ht,zero_mul,zero_mul]) (by rw [mul_assoc,hep])
  have he : bracket H ((1-P)*X*P) = (1-P)*bracket H X*P := by
    simp only [bracket,mul_sub,sub_mul,← mul_assoc,one_mul,h.inv.eq]
    rw [mul_assoc _ P H,h.inv.eq,mul_assoc _ P H,h.inv.eq]
    simp only [mul_assoc]
  rw [he] at hi
  exact hi.trans ((pcontract' h.proj _).trans (pcontract h.proj.one_sub _))

lemma invariant (h : Cut H P b g) (hx : Commute X H) :
    (1-P)*X*P = 0 := by
  have hh := h.block X
  rw [bracket,hx.eq,sub_self,norm_zero] at hh
  exact norm_le_zero_iff.mp (nonpos_of_mul_nonpos_right hh h.gap)

lemma preserves (h : Cut H P b g) (hu : U ∈ unitary (Op E)) (hx : Commute U H) :
    Commute U P := by
  have ha := h.invariant hx
  have hb := congrArg star (h.invariant (ustar_comm hu hx))
  simp only [star_mul,star_sub,star_one,h.proj.isSelfAdjoint.star_eq,star_star,star_zero] at hb
  change U * P = P * U
  rw [sub_mul,one_mul,sub_mul,sub_eq_zero] at ha
  rw [mul_sub,mul_one,mul_sub,sub_eq_zero] at hb
  exact ha.trans ((mul_assoc P U P).trans hb.symm)

/-- k successive uniform time averages, total time at most k T. -/
lemma cross (h : Cut H P b g) (hT : 0 < T) (hg : 4 ≤ T*g) (X : Op E) (k : ℕ) :
    ‖(1-P)*smear T (Complex.I • H) X k*P‖ ≤ ‖X‖ / 2^k := by
  let G := Complex.I • H
  have hp : Commute P G := h.inv.smul_right _
  have hg' : star G = -G := iskew h.herm
  induction k with
  | zero =>
    simp only [smear,pow_zero,div_one]
    exact (pcontract' h.proj _).trans (pcontract h.proj.one_sub _)
  | succ k ih =>
    let Y := (1-P)*smear T G X k*P
    have he : (1-P)*smear T G X (k+1)*P = mean T (evolve G Y) := by
      rw [smear,mean_left _ (evo_cont ..),mean_right (f:=fun s =>
        (1-P) * evolve G (smear T G X k) s) _ (continuous_const.mul (evo_cont ..))]
      congr 1
      funext s
      rw [evo_comm ((Commute.one_left G).sub_left hp),evo_comm' hp]
    have ep := h.proj.isIdempotentElem.eq
    have hy := h.sylvester (Y:=(1-P)*smear T G X (k+1)*P)
      (by rw [← mul_assoc,← mul_assoc,mul_sub,mul_one,ep,sub_self,zero_mul,zero_mul])
      (by rw [mul_assoc,ep])
    rw [he] at hy
    have hz := avg_bracket hg' hT Y
    have he' : ‖bracket G (mean T (evolve G Y))‖ =
        ‖bracket H (mean T (evolve G Y))‖ := by
      unfold bracket G
      rw [smul_mul_assoc,mul_smul_comm,← smul_sub,norm_smul,Complex.norm_I,one_mul]
    rw [he'] at hz
    rw [show Complex.I • H = G by rfl,he,pow_succ,← div_div]
    have hv := (le_div_iff₀ hT).mp (hy.trans hz)
    have hw : 4 * ‖mean T (evolve G Y)‖ ≤ 2 * ‖Y‖ :=
      (mul_le_mul_of_nonneg_right hg (norm_nonneg _)).trans (by linarith)
    exact le_trans (by linarith : ‖mean T (evolve G Y)‖ ≤ ‖Y‖ / 2)
      (div_le_div_of_nonneg_right ih (by norm_num))

lemma small (h : Cut H P b g) (hT : 0 < T) (hg : 4 ≤ T*g)
    (hx : star X = X) (k : ℕ) :
    ‖bracket P (smear T (Complex.I • H) X k)‖ ≤ 2 * (‖X‖ / 2^k) := by
  let Y := smear T (Complex.I • H) X k
  let B := (1-P)*Y*P
  have hs : star Y = Y := smear_star (iskew h.herm) hx T k
  have he : bracket P Y = star B - B := by
    simp only [B,star_mul,star_sub,star_one,h.proj.isSelfAdjoint.star_eq,hs,bracket]
    noncomm_ring
  change ‖bracket P Y‖ ≤ _
  rw [he]
  refine (norm_sub_le ..).trans ?_
  have hn : ‖star B‖ = ‖B‖ := norm_star B
  rw [hn,two_mul]
  exact add_le_add (h.cross hT hg X k) (h.cross hT hg X k)

end Cut

end Holsm
