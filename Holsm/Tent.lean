module

public import Holsm.Shell

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate

namespace Holsm

variable {G : Type} [AddCommGroup G] [Fintype G]

variable {d : G → Plane} {J r t : ℝ} {i j x y : G}

lemma Grid.dist (h : Grid d J) (x y : G) :
    |‖d x‖ - ‖d y‖| ≤ ‖d (x-y)‖ := by
  rw [abs_le]
  have ha := h.add (x-y) y
  have hb := h.add (y-x) x
  rw [sub_add_cancel] at ha
  rw [sub_add_cancel,← h.neg (y-x),neg_sub] at hb
  constructor <;> linarith

lemma Grid.size (h : Grid d J) (hr : r ∈ Ioc (0:ℝ) 1)
    (ht : 0 ≤ t) (x : G) :
    ((patch d x (t/r)).card:ℝ) ≤ J*(1+t)^2/r^2 := by
  have hp := hr.1
  have hj := h.jpos
  refine (h.upper x _ (div_nonneg ht hp.le)).trans ?_
  rw [mul_div_assoc,← div_pow,add_div]
  have := one_le_one_div hp hr.2
  gcongr

lemma Grid.small_sum (h : Grid d J) (hr : r ∈ Ioc (0:ℝ) 1)
    (ht : 0 ≤ t) {f : G → ℝ} {B : ℝ} (hb : 0 ≤ B)
    (hs : ∀ x, t/r < ‖d x‖ → f x = 0)
    (hf : ∀ x, f x ≤ B) : ∑ i, f i ≤ J*(1+t)^2/r^2 * B := by
  let S := patch d 0 (t/r)
  have he (x : G) (_ : x ∈ (Finset.univ : Finset G)) (hx : x ∉ S) : f x = 0 := by
    apply hs
    rw [show ‖d x‖ = sep d 0 x by rw [sep,zero_sub,h.neg]]
    exact lt_of_not_ge fun ht' => hx (patch_iff.mpr ht')
  rw [← Finset.sum_subset (Finset.subset_univ S) he]
  exact (Finset.sum_le_card_nsmul S f B (fun i _ => hf i)).trans
    ((nsmul_eq_mul _ _).le.trans (mul_le_mul_of_nonneg_right (h.size hr ht 0) hb))

/-- A Lipschitz tent and its scaled discrete autocorrelation. -/
def tent (d : G → Plane) (r : ℝ) (i : G) := max (1-16*r*‖d i‖) 0

def envelope (d : G → Plane) (r : ℝ) (i : G) :=
  r^2 * ∑ j, tent d r j * tent d r (i-j)

omit [Fintype G] [AddCommGroup G] in
lemma tent_pos (d : G → Plane) (r : ℝ) (i : G) : 0 ≤ tent d r i := le_max_right _ _

omit [Fintype G] [AddCommGroup G] in
lemma tent_le (d : G → Plane) (hr : 0 < r) (i : G) : tent d r i ≤ 1 :=
  max_le (sub_le_self _ (by positivity)) zero_le_one

omit [Fintype G] [AddCommGroup G] in
lemma tent_zero (hr : 0 < r) (hi : 1/(16*r) ≤ ‖d i‖) : tent d r i = 0 := by
  exact max_eq_right (sub_nonpos.mpr ((div_le_iff₀' (by positivity)).mp hi))

lemma tent_change (h : Grid d J) (hr : 0 < r) (x y : G) :
    |tent d r x - tent d r y| ≤ 16*r*‖d (x-y)‖ := by
  refine (abs_max_sub_max_le_abs ..).trans ?_
  rw [show 1-16*r*‖d x‖ - (1-16*r*‖d y‖) = 16*r*(‖d y‖-‖d x‖) by ring,
    abs_mul,abs_of_pos (by positivity : 0 < 16*r),abs_sub_comm]
  exact mul_le_mul_of_nonneg_left (h.dist ..) (by positivity)

lemma tent_sum_upper (h : Grid d J) (hr : r ∈ Ioc (0:ℝ) 1) :
    ∑ i, tent d r i ≤ 4*J/r^2 := by
  have hp := hr.1
  have he : 1/(16*r) ≤ 1/r := by gcongr; linarith
  refine (h.small_sum hr zero_le_one zero_le_one
    (fun _ hi => tent_zero hp (he.trans hi.le)) (tent_le d hp)).trans_eq ?_
  ring

lemma tent_sum_lower (h : Grid d J) (hr : 0 < r) (hu : r ≤ 1/32)
    (hv : 1/r ≤ breadth d) :
    (2048*J*r^2)⁻¹ ≤ ∑ i, tent d r i := by
  let t := 1/(32*r)
  let S := patch d 0 t
  have hj := h.jpos
  have h1 : 1 ≤ t := by unfold t; rw [le_div_iff₀ (by positivity)]; linarith
  have hs : t ≤ breadth d := le_trans (by unfold t; gcongr; linarith) hv
  have hh (i) (hi : i ∈ S) : (1:ℝ)/2 ≤ tent d r i := by
    have ha := patch_iff.mp hi
    rw [sep,zero_sub,h.neg] at ha
    exact (show 1/2 ≤ 1 - 16*r*‖d i‖ by
      linarith [(le_div_iff₀' (by positivity : 0 < 32*r)).mp ha]).trans (le_max_left _ _)
  calc
    _ = t^2/J * (1/2) := by unfold t; field_simp; ring
    _ ≤ (S.card:ℝ)*(1/2) := mul_le_mul_of_nonneg_right (h.lower _ _ h1 hs) (by norm_num)
    _ = ∑ _i ∈ S, (1:ℝ)/2 := by rw [Finset.sum_const,nsmul_eq_mul]
    _ ≤ ∑ i ∈ S, tent d r i := Finset.sum_le_sum hh
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => tent_pos ..)

end Holsm
