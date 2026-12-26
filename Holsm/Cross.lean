module

public import Holsm.Axes

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate

namespace Holsm

def planePhase (p w : Plane) := phase (pairing p w) 1

lemma planePhase_add (p q w : Plane) :
    planePhase (p+q) w = planePhase p w * planePhase q w := by
  simp only [planePhase,phase,pairing,Prod.fst_add,Prod.snd_add,← Complex.exp_add]
  push_cast
  ring_nf

lemma planePhase_zero (w : Plane) : planePhase 0 w = 1 := by simp [planePhase,phase,pairing]

def secondPhase (p w : Plane) := planePhase p w + planePhase (-p) w - 2

lemma phase_second (p w : Plane) :
    ‖secondPhase p w‖ ≤ (2*‖p‖*‖w‖)^2 := by
  have ht : secondPhase p w = (planePhase p w-1)*(1-planePhase (-p) w) := by
    have h := planePhase_add p (-p) w
    rw [add_neg_cancel,planePhase_zero] at h
    unfold secondPhase
    linear_combination -h
  have hh (q : Plane) : ‖planePhase q w - 1‖ ≤ 2*‖q‖*‖w‖ := by
    refine le_trans ?_ (pair_le q w)
    simpa [planePhase,phase] using phase_lip (pairing q w) 0
  rw [ht,norm_mul,norm_sub_rev 1,sq]
  exact mul_le_mul (hh p) (by simpa using hh (-p)) (norm_nonneg _) (by positivity)

def fourth (f : Plane → ℝ) (p q : Plane) :=
  f (p+q) + f (-(p+q)) + f (p-q) + f (-(p-q)) -
    2*(f p + f (-p) + f q + f (-q)) + 4*f 0

def phaseProd (p q w : Plane) := secondPhase p w * secondPhase q w

lemma phaseProd_exp (p q w : Plane) :
    phaseProd p q w = planePhase (p+q) w + planePhase (-(p+q)) w +
      planePhase (p-q) w + planePhase (-(p-q)) w -
      2*(planePhase p w + planePhase (-p) w + planePhase q w + planePhase (-q) w) +
      4*planePhase 0 w := by
  simp only [phaseProd,secondPhase,sub_eq_add_neg,neg_add,neg_neg,planePhase_add,planePhase_zero]
  ring

variable {G : Type} [AddCommGroup G] [Fintype G]

lemma fourth_id (d : G → Plane) (a : G → G → ℂ) (p q : Plane) :
    fourth (actual d a) p q =
      ((vol G:ℂ)⁻¹ * ∑ i, ∑ j, phaseProd p q (d (i-j))*a i j).re := by
  have he (x : Plane) : actual d a x =
      ((vol G:ℂ)⁻¹ * ∑ i, ∑ j, planePhase x (d (i-j))*a i j).re := by
    simp [actual,waves,wave,planePhase,phase]
  simp only [fourth,he,phaseProd_exp,add_mul,sub_mul,mul_assoc (2:ℂ),mul_assoc (4:ℂ),
    Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,mul_add,mul_sub]
  simp only [Complex.add_re,Complex.sub_re,Complex.mul_re,
    Complex.mul_im,Complex.re_ofNat,Complex.im_ofNat]
  ring

lemma fourth_bound {d : G → Plane} {a : G → G → ℂ} {J B : ℝ} (h : Grid d J) (hb : 0 ≤ B)
    (ha : ∀ i j, ‖a i j‖ ≤ B * Real.exp (-8 * sep d i j))
    (p q : Plane) :
    fourth (actual d a) p q ≤ (16 * ‖p‖^2 * ‖q‖^2 * B) * (98*J) := by
  rw [fourth_id]
  refine (Complex.re_le_norm _).trans (grid_mean h (by positivity) ?_)
  intro i j
  let x := sep d i j
  have hx : 0 ≤ x := norm_nonneg _
  have ht : x^4 ≤ Real.exp (4*x) := by
    rw [show (4:ℝ)*x = (4:ℕ) * x by norm_num,Real.exp_nat_mul]
    exact pow_le_pow_left₀ hx (by linarith [Real.add_one_le_exp x]) _
  rw [phaseProd,norm_mul,norm_mul]
  refine (mul_le_mul (mul_le_mul (phase_second ..) (phase_second ..) (norm_nonneg _)
    (sq_nonneg _)) (ha i j) (norm_nonneg _) (by positivity)).trans ?_
  calc
    _ = 16*‖p‖^2*‖q‖^2*B * (x^4 * Real.exp (-8*x)) := by unfold x sep; ring
    _ ≤ 16*‖p‖^2*‖q‖^2*B * (Real.exp (4*x) * Real.exp (-8*x)) := by gcongr
    _ = _ := by rw [← Real.exp_add,show 4*x + -8*x = -4*x by ring]

end Holsm
