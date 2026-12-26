module

public import Holsm.PeriodArea
public import Holsm.Fourier

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate

namespace Holsm

variable {G : Type} [AddCommGroup G] [Fintype G]
variable {q : Site →+ G} {l : G → Site} {u v : Site} {x y : G} {R : ℝ}
variable {a : Plane} {r : ℝ}

/-- A modulated cone with zero boundary values. -/
def modulated (l : G → Site) (a : Plane) (R : ℝ) (x : G) : ℂ :=
  (max (R-‖disp l x‖) 0 : ℝ) * phase (pairing a (disp l x)) 1

omit [AddCommGroup G] [Fintype G] in
lemma mod_norm : ‖modulated l a R x‖ = max (R-‖disp l x‖) 0 := by
  rw [modulated,norm_mul,phase_norm,mul_one,Complex.norm_real,
    Real.norm_of_nonneg (le_max_right ..)]

omit [AddCommGroup G] [Fintype G] in
lemma mod_zero (hx : R ≤ ‖disp l x‖) : modulated l a R x = 0 :=
  norm_eq_zero.mp (by rw [mod_norm,max_eq_right (sub_nonpos.mpr hx)])

namespace Shortest

lemma ball (s : Shortest q l) : x ∈ patch (disp l) 0 R ↔ ‖disp l x‖ ≤ R := by
  rw [patch_iff,sep,zero_sub,s.minus]

lemma mass (s : Shortest q l) (a : Plane) (hr : 1 ≤ R) (he : R ≤ breadth (disp l)) :
    R^4/160000 ≤ ∑ p : AddChar G ℂ, ‖four p (modulated l a R)‖^2 := by
  rw [four_parseval]
  calc
    _ = (R/2)^2/10000 * (R/2)^2 := by ring
    _ ≤ ((patch (disp l) 0 (R/2)).card:ℝ) * (R/2)^2 :=
      mul_le_mul_of_nonneg_right (s.lower _ (by linarith) (by linarith)) (sq_nonneg _)
    _ = ∑ _x ∈ patch (disp l) 0 (R/2), (R/2)^2 := by rw [Finset.sum_const,nsmul_eq_mul]
    _ ≤ ∑ x ∈ patch (disp l) 0 (R/2), ‖modulated l a R x‖^2 := by
      refine Finset.sum_le_sum fun x hx => pow_le_pow_left₀ (by linarith) ?_ _
      rw [mod_norm]
      exact le_max_of_le_left (by linarith [s.ball.mp hx])
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (by intros; positivity)

lemma peak (s : Shortest q l) (a : Plane) (hr : 1 ≤ R) (p : AddChar G ℂ) :
    vol G * ‖four p (modulated l a R)‖^2 ≤ 81 * R^6 := by
  have h₀ : 0 ≤ R := by linarith
  have h := s.upper 0 h₀
  have hp : side G * ‖four p (modulated l a R)‖ ≤ 9*R^3 := by
    rw [four,norm_smul,norm_inv,Complex.norm_real,Real.norm_of_nonneg (side_pos G).le,
      mul_inv_cancel_left₀ (side_pos G).ne']
    refine (norm_sum_le ..).trans ?_
    simp only [norm_smul,AddChar.norm_apply,one_mul]
    rw [← Finset.sum_subset (Finset.subset_univ (patch (disp l) 0 R)) (by
      intro x _ hx
      rw [mod_zero (not_le.mp (mt s.ball.mpr hx)).le,norm_zero])]
    have hb := Finset.sum_le_card_nsmul (patch (disp l) 0 R) (fun x => ‖modulated l a R x‖)
      R (fun x _ => by rw [mod_norm]; exact max_le (sub_le_self _ (norm_nonneg _)) h₀)
    rw [nsmul_eq_mul] at hb
    refine hb.trans ((mul_le_mul_of_nonneg_right (h.trans (show (2*R+1)^2 ≤ (3*R)^2 by
      gcongr;linarith)) h₀).trans_eq ?_)
    ring
  rw [← side_sq,← mul_pow]
  exact (pow_le_pow_left₀ (by have := side_pos G; positivity) hp 2).trans_eq (by ring)

end Shortest

end Holsm
