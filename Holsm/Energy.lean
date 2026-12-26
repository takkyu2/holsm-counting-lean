module

public import Holsm.Cut

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate
open ContinuousLinearMap

namespace Holsm

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
variable {H P U Z : Op E} {x y : E} {D b g r ε : ℝ}

omit [FiniteDimensional ℂ E] in
lemma energy_abs (hH : ‖H‖ ≤ D) (hx : ‖x‖ = 1) : |energy H x| ≤ D := by
  refine (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm x (H x)).trans ?_)
  rw [hx,one_mul]
  exact (H.le_opNorm x).trans (by rw [hx,mul_one]; exact hH)

omit [FiniteDimensional ℂ E] in
lemma energy_close (hH : ‖H‖ ≤ D) (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    |energy H x - energy H y| ≤ 2*D*‖x-y‖ := by
  have hD := (norm_nonneg _).trans hH
  have he : ⟪x,H x⟫_ℂ - ⟪y,H y⟫_ℂ =
      ⟪x-y,H x⟫_ℂ + ⟪y,H (x-y)⟫_ℂ := by
    rw [map_sub,inner_sub_left,inner_sub_right]; abel
  rw [energy,energy,← Complex.sub_re,he]
  refine (Complex.abs_re_le_norm _).trans ((norm_add_le ..).trans ?_)
  refine (add_le_add (norm_inner_le_norm ..) (norm_inner_le_norm ..)).trans ?_
  have h1 := (H.le_opNorm x).trans (mul_le_mul hH hx (norm_nonneg _) hD)
  have h2 := (H.le_opNorm (x-y)).trans (mul_le_mul_of_nonneg_right hH (norm_nonneg _))
  exact (add_le_add (mul_le_mul_of_nonneg_left h1 (norm_nonneg _))
    (mul_le_mul hy h2 (norm_nonneg _) one_pos.le)).trans_eq (by ring)

lemma near_low (h : Cut H P b g) (hH : ‖H‖ ≤ D) (hx : ‖x‖ = 1)
    (hr : ‖(1-P) x‖ ≤ r) : energy H x ≤ b + 2*D*r := by
  have hp := (pnorm h.proj x).trans hx.le
  have hD := (norm_nonneg _).trans hH
  have hi := (abs_le.mp (energy_close hH hx.le hp)).2
  have hh := (h.low_energy (pfix h.proj x)).trans
    (mul_le_of_le_one_right h.base (pow_le_one₀ (norm_nonneg _) hp))
  change ‖x - P x‖ ≤ r at hr
  linarith [mul_le_mul_of_nonneg_left hr hD]

lemma near_high (h : Cut H P b g) (hH : ‖H‖ ≤ D) (hb : b+g ≤ D) (hx : ‖x‖ = 1)
    (hr : ‖P x‖ ≤ r) : b + g - 4*D*r ≤ energy H x := by
  let y := (1-P) x
  have hp : P y = 0 := by
    change P (x-P x) = 0
    rw [map_sub,pfix h.proj,sub_self]
  have he : x-y = P x := by change x-(x-P x) = _; abel
  have hy : ‖y‖ ≤ 1 := (pnorm h.proj.one_sub x).trans hx.le
  have hD := (norm_nonneg _).trans hH
  have hi := (abs_le.mp (energy_close hH hx.le hy)).1
  rw [he] at hi
  have hlow : 1-2*r ≤ ‖y‖^2 := by
    have hh := norm_sub_norm_le x y
    rw [hx,he] at hh
    nlinarith [sq_nonneg (‖y‖-1)]
  have hu := (mul_le_mul_of_nonneg_left hlow (add_nonneg h.base h.gap.le)).trans (h.high y hp)
  nlinarith [mul_le_mul_of_nonneg_right hb ((norm_nonneg _).trans hr),
    mul_le_mul_of_nonneg_left hr hD]

lemma u_power (hu : U ∈ unitary (Op E)) (n : ℕ) : U^n ∈ unitary (Op E) :=
  pow_mem hu _

lemma comm_power (hu : U ∈ unitary (Op E)) (h : ‖bracket P U‖ ≤ ε) (n : ℕ) :
    ‖bracket P (U^n)‖ ≤ n * ε := by
  induction n with
  | zero => simp [bracket]
  | succ n ih =>
    rw [pow_succ,show bracket P (U^n*U) = bracket P (U^n)*U + U^n*bracket P U by
      unfold bracket; noncomm_ring]
    refine (norm_add_le ..).trans ?_
    rw [uright hu,uleft (u_power hu n)]
    push_cast
    linarith

lemma move_power (hu : U ∈ unitary (Op E)) (h : ‖bracket P U‖ ≤ ε)
    (n : ℕ) (hx : ‖x‖ = 1) :
    ‖P ((U^n) x)‖ ≤ ‖P x‖ + n*ε := by
  have he : P ((U^n) x) = (U^n) (P x) + (bracket P (U^n)) x := by
    change _ = (U^n) (P x) + (P ((U^n) x) - (U^n) (P x))
    abel
  rw [he]
  refine (norm_add_le ..).trans ?_
  rw [uiso (u_power hu _)]
  exact add_le_add le_rfl (((bracket P (U^n)).le_opNorm x).trans
    (by rw [hx,mul_one]; exact comm_power hu h _))

lemma comp_bracket (P U : Op E) : ‖bracket (1-P) U‖ = ‖bracket P U‖ := by
  rw [show bracket (1-P) U = -bracket P U by unfold bracket; noncomm_ring, norm_neg]

lemma energy_step (U H : Op E) (x : E) :
    energy H (U x) - energy H x = energy (star U * H * U - H) x := by
  rw [energy,energy,energy,sub_apply,eval_mul,eval_mul,star_eq_adjoint,inner_sub_right,
    adjoint_inner_right,Complex.sub_re]

lemma energy_inv (hu : U ∈ unitary (Op E)) (hc : Commute U H) (x : E) :
    energy H (U x) = energy H x := by
  rw [← sub_eq_zero,energy_step,mul_assoc,← hc.eq,← mul_assoc,Unitary.star_mul_self_of_mem hu,
    one_mul,sub_self]
  simp [energy]

/-- The increment after simultaneous rotations equals the one-end increment.
No sum over a basis of the low sector is needed. -/
lemma endpoint_identity (hz : Z ∈ unitary (Op E)) (hc : Commute U Z)
    (hd : Commute Z (star U * H * U - H)) (x : E) (n : ℕ) :
    energy H ((U^(n+1)) x) - energy H ((U^n) x) =
      energy H (((U*Z)^n) (U x)) - energy H (((U*Z)^n) x) := by
  rw [pow_succ',eval_mul,← eval_mul ((U*Z)^n),← ((Commute.refl U).mul_right hc |>.pow_right n).eq,
    eval_mul,energy_step,energy_step,hc.eq,hc.symm.mul_pow,eval_mul]
  exact (energy_inv (u_power hz n) (hd.pow_left n) _).symm

/-- It suffices to rule out vectors sent almost entirely above the cut.
This avoids both the polar replacement and the last Sylvester integral. -/
theorem no_escape (h : Cut H P b g) (hH : ‖H‖ ≤ D) (hb : b+g ≤ D)
    (hu : U ∈ unitary (Op E)) (hz : Z ∈ unitary (Op E)) (hc : Commute U Z)
    (hd : Commute Z (star U * H * U - H)) (hw : ‖bracket P (U*Z)‖ ≤ ε)
    (M : ℕ) (hr : 0 ≤ r) (hcost : 6*D*(r+M*ε) ≤ g/2) (hlarge : 4*D < M*g)
    (hx : ‖x‖ = 1) (hp : P x = x) : r < ‖P (U x)‖ := by
  by_contra! hn
  have he := (norm_nonneg _).trans hw
  have hw' : U*Z ∈ unitary (Op E) := mul_mem hu hz
  have hi (j : ℕ) (hj : j < M) : g/2 ≤
      energy H ((U^(j+1)) x) - energy H ((U^j) x) := by
    have hj' := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj.le) he
    have h₁ := move_power (P:=1-P) (ε:=ε) hw' (by rw [comp_bracket]; exact hw) j hx
    have hp' : (1-P) x = 0 := by change x - P x = 0; rw [hp,sub_self]
    rw [hp',norm_zero] at h₁
    have h₂ := move_power hw' hw j (uiso hu x |>.trans hx)
    have hl := near_low h hH ((uiso (u_power hw' j) x).trans hx)
      (show ‖(1-P) (((U*Z)^j) x)‖ ≤ r+M*ε by linarith)
    have hh := near_high h hH hb ((uiso (u_power hw' j) (U x)).trans ((uiso hu x).trans hx))
      (show ‖P (((U*Z)^j) (U x))‖ ≤ r+M*ε by linarith)
    rw [endpoint_identity hz hc hd]
    linarith
  have hs := Finset.sum_le_sum (s:=Finset.range M) fun j hj => hi j (Finset.mem_range.mp hj)
  rw [Finset.sum_range_sub (f:=fun j => energy H ((U^j) x)),pow_zero,show (1 : Op E) x = x from rfl,
    Finset.sum_const,Finset.card_range,nsmul_eq_mul] at hs
  linarith [(abs_le.mp (energy_abs hH hx)).1,
    (abs_le.mp (energy_abs hH ((uiso (u_power hu M) x).trans hx))).2]

end Holsm
