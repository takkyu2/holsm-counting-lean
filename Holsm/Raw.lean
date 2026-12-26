module

public import Holsm.Difference

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate

namespace Holsm

variable {G : Type} [AddCommGroup G] [Fintype G]

variable {d : G → Plane} {J r t : ℝ} {i j x y : G}
variable {p : AddChar G ℂ} {u : Plane}

def raw (f : G → ℝ) (p : AddChar G ℂ) := ∑ i, p i * (f i:ℂ)

lemma raw_diff (p : AddChar G ℂ) (i : G) (f : G → ℝ) :
    raw (diffAt i f) p = (p (-i) - 1)*raw f p := by
  simp only [raw,diffAt,Complex.ofReal_sub,mul_sub,Finset.sum_sub_distrib,sub_mul,
    one_mul,Finset.mul_sum]
  congr 1
  apply Fintype.sum_equiv (Equiv.addRight i)
  intro j
  simp [← mul_assoc,← p.map_add_eq_mul,add_comm j i]

lemma raw_norm (p : AddChar G ℂ) (f : G → ℝ) :
    ‖raw f p‖ = side G * ‖four p (fun i => (f i:ℂ))‖ := by
  have hs := side_pos G
  rw [four,norm_smul,norm_inv,Complex.norm_real,Real.norm_of_nonneg hs.le,
    mul_inv_cancel_left₀ hs.ne',← Complex.norm_conj (raw f p)]
  simp only [raw,map_sum,map_mul,Complex.conj_ofReal,AddChar.map_neg_eq_conj,
    smul_eq_mul]

lemma raw_parseval (f : G → ℝ) :
    ∑ p : AddChar G ℂ, ‖raw f p‖^2 = vol G * ∑ i, |f i|^2 := by
  simp only [raw_norm,mul_pow,side_sq,← Finset.mul_sum,four_parseval,Complex.norm_real,
    Real.norm_eq_abs]

lemma raw_low (h : Grid d J) (hr : 0 < r) (hu : r ≤ 1/32) (hv : 1/r ≤ breadth d)
    (hp : matchesAt d p u) (hx : ‖u‖ ≤ 2*r) :
    ((2048*J)⁻¹^2/2)/r^2 ≤ ‖raw (envelope d r) p‖ := by
  have hq (i : G) : envelope d r i * (1/2) ≤ (p i * (envelope d r i:ℂ)).re := by
    rcases le_total (1/(8*r)) ‖d i‖ with hi|hi
    · simp [envelope_zero h hr hi]
    rw [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,mul_comm (p i).re]
    refine mul_le_mul_of_nonneg_left ?_ (envelope_pos ..)
    have hl : ‖p i - 1‖ ≤ |pairing u (d i)| := by
      rw [hp i]
      simpa [phase] using phase_lip (pairing u (d i)) 0
    have ht := (pair_le u (d i)).trans
      (mul_le_mul (mul_le_mul_of_nonneg_left hx zero_le_two) hi (norm_nonneg _) (by positivity))
    rw [show 2*(2*r)*(1/(8*r)) = 1/2 by field_simp; ring] at ht
    have hb := (neg_le_abs _).trans ((Complex.abs_re_le_norm _).trans (hl.trans ht))
    rw [Complex.sub_re,Complex.one_re] at hb
    linarith
  apply le_trans _ (Complex.re_le_norm _)
  rw [raw,Complex.re_sum]
  refine le_trans ?_ (Finset.sum_le_sum fun i _ => hq i)
  rw [← Finset.sum_mul]
  exact (le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_right
    (envelope_sum h hr hu hv) (show (0:ℝ) ≤ 1/2 by norm_num))

lemma raw_mass (h : Grid d J) (hr : r ∈ Ioc (0:ℝ) 1) :
    ∑ p : AddChar G ℂ, ‖raw (envelope d r) p‖^2 ≤ vol G * (64*J^3/r^2) :=
  (raw_parseval _).le.trans (mul_le_mul_of_nonneg_left (envelope_squares h hr) (vol_pos G).le)

lemma raw_second (h : Grid d J) (hr : r ∈ Ioc (0:ℝ) 1) (hi : ‖d i‖ ≤ 1) :
    ∑ p : AddChar G ℂ, ‖p (-i)-1‖^4*‖raw (envelope d r) p‖^2 ≤ vol G * (diffConst J * r^2) := by
  have he := (raw_parseval _).le.trans
    (mul_le_mul_of_nonneg_left (second_squares h hr hi) (vol_pos G).le)
  simp only [raw_diff,norm_mul,mul_pow] at he
  refine le_trans (Finset.sum_le_sum (fun _ _ => le_of_eq ?_)) he
  ring

end Holsm
