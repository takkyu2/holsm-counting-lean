module

public import Holsm.Stop
public import Holsm.Place

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate

namespace Holsm

namespace Box

variable {b : Box} {s : Source} {N : BulkNet} {J T C ε r α c r₀ : ℝ}
variable {φ : Op b.E →⋆ₐ[ℂ] Op s.E} {f : b.G → s.G} {x : s.G} {z : b.G}

lemma residual_bound {y J L M : ℝ} (hj : 0 < J) (hl : 0 < L) (hm : 0 < M)
    (hy : 0 ≤ y) (he : 3*J*L*y^2 ≤ y*(M*(2*J^3*L/L)) + 2*(J*L)*y^2) :
    y ≤ 2*M*J^2/L := by
  rcases hy.eq_or_lt with he'|hy'
  · rw [← he']; positivity
  rw [le_div_iff₀ hl]
  apply le_of_mul_le_mul_right _ (show 0 < J*y by positivity)
  rw [mul_div_cancel_right₀ _ hl.ne'] at he
  linarith

/-- Projection onto O(L) energy up to a smooth shoulder. The vector error is
O(1/L), uniformly in both Hilbert-space dimensions. -/
lemma Seam.close (a : b.Seam s J φ) (p : b.Physical J) {J' : ℝ} (v : Realized s J')
    (hs : s.K s.Ω = 0) (u : Stop J) :
    ‖s.Ω-φ (u.op p.pos.1 (side b.G)) s.Ω‖ ≤ 2*u.C*J^2/side b.G := by
  let P := φ (u.op p.pos.1 (side b.G))
  let y := s.Ω - P s.Ω
  have hl := side_pos b.G
  have hu : ‖bracket P s.K‖ ≤ u.C*(2*J^3*side b.G/side b.G) :=
    (u.est p.pos.1 φ s.K hl).trans (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (a.comm p) hl.le) u.pos.le)
  have he : s.K y = bracket P s.K s.Ω := by
    unfold y bracket
    rw [map_sub,sub_apply,eval_mul,eval_mul,hs,map_zero]
  have hh : ‖s.K y‖ ≤ u.C*(2*J^3*side b.G/side b.G) := by
    rw [he]
    exact ((bracket P s.K).le_opNorm s.Ω).trans ((mul_le_of_le_one_right (norm_nonneg _)
      v.unit.le).trans hu)
  apply residual_bound p.jpos hl u.pos (norm_nonneg y)
  refine (u.high φ p.pos hl s.Ω).trans ((a.form p v.pos y).trans (add_le_add ?_ le_rfl))
  exact (re_inner_le y _).trans (mul_le_mul_of_nonneg_left hh (norm_nonneg _))

lemma reach_large {r L J T : ℝ} (hj : 0 < J) (hr : r ∈ Ioc (0:ℝ) 1)
    (hd : jetReach J T * J ≤ L*r^4) (hl : 0 < L) : jetReach J T ≤ r*(L/J) := by
  have he : r^4 ≤ r := pow_le_of_le_one hr.1.le hr.2 (by decide)
  rw [← mul_div_assoc,le_div_iff₀ hj,mul_comm r]
  exact hd.trans (mul_le_mul_of_nonneg_left he hl.le)

lemma reach_error {L J r A : ℝ} (hj : 0 < J) (hl : 0 < L) (hr : r ∈ Ioc (0:ℝ) 1)
    (ha : 0 < A) (hd : A ≤ L*r^4) : tail r (L/J) ≤ J*r/A ∧ 1/L ≤ r/A := by
  have hp := hr.1
  have hc : r^4 ≤ r^2 := pow_le_pow_of_le_one hp.le hr.2 (by decide)
  have hv : r^2 ≤ r := pow_le_of_le_one hp.le hr.2 (by decide)
  constructor
  · have h₁ : (1:ℝ) ≤ 1+r*(L/J) := le_add_of_nonneg_right (by positivity)
    refine (one_div_le_one_div_of_le (by positivity : 0 < r*(L/J))
      ((le_add_of_nonneg_left zero_le_one).trans (le_self_pow₀ h₁ (by decide : 4 ≠ 0)))).trans ?_
    have he := hd.trans (mul_le_mul_of_nonneg_left hc hl.le)
    field_simp
    nlinarith
  · rw [div_le_div_iff₀ hl ha,one_mul,mul_comm r]
    exact hd.trans (mul_le_mul_of_nonneg_left (hc.trans hv) hl.le)

end Box

end Holsm
