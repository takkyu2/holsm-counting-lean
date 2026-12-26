module

public import Holsm.Optics

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate
open Metric Real

namespace Holsm

variable {S P : Response} {J K r : ℝ} {p v : Plane}

lemma Optical.all (h : Optical S J) (hr : r ∈ Ioc (0:ℝ) 1) (p : Plane) :
    S r p ≤ RayBound.width J * (r+‖p‖) * ‖p‖^2 := by
  rcases le_total ‖p‖ 1 with hp|hp
  · exact h.small hr hp
  have hj := h.one
  have hw : 16*exp J ≤ RayBound.width J := by
    obtain ⟨hz,hz',_⟩ := RayBound.zoom_spec hj
    unfold RayBound.width RayBound.budget
    rw [le_div_iff₀ hz]
    have he : exp J ≤ exp (2*J) := exp_le_exp.mpr (by linarith)
    nlinarith [mul_le_mul_of_nonneg_left hz' (exp_pos J).le,exp_pos J]
  obtain ⟨f,_,hf,he⟩ := h.holo 1 ⟨zero_lt_one,le_rfl⟩ p 0 (by simp)
  have hu : S 1 p ≤ exp J := by
    have hu := hf ((0:ℝ):ℂ) (by simp)
    rw [he] at hu
    simpa [Real.norm_eq_abs,abs_of_nonneg (h.pos 1 ⟨zero_lt_one,le_rfl⟩ p)] using hu
  refine (h.mono r 1 hr.1 hr.2 le_rfl p).trans ?_
  have hh : 1 ≤ (r+‖p‖)*‖p‖^2 :=
    one_le_mul_of_one_le_of_one_le (by linarith [hr.1]) (one_le_pow₀ hp)
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left hu (by norm_num)).trans
    (hw.trans (le_mul_of_one_le_right ((by positivity : 0 ≤ 16*exp J).trans hw) hh))

def localSize (J : ℝ) := 512 * RayBound.width J
def size (J : ℝ) := 64 * localSize J * exp 3

lemma localSize_one (hj : 1 ≤ J) : 1 ≤ localSize J := by
  obtain ⟨_,_,_,hh,_⟩ := RayBound.zoom_spec hj
  unfold localSize
  linarith

structure Dom (S P : Response) (J K r : ℝ) : Prop where
  opt : Optical S J
  hr : r ∈ Ioc (0:ℝ) 1
  big : 1 ≤ K
  holo : ∀ p v : Plane, ‖v‖ ≤ 1 →
    ∃ f : ℂ → ℂ, DifferentiableOn ℂ f (closedBall 0 1) ∧
      (∀ z : ℂ, ‖z‖ ≤ 1 → ‖f z‖ ≤ r^3*exp (K/r)) ∧
      ∀ x : ℝ, f x = (P r (p+x • v) : ℂ)
  dom : ∀ p : Plane, |P r p| ≤ 64*S r p

namespace Dom

lemma line (h : Dom S P J K r) (hp : ‖p‖ ≤ r) (hv : ‖v‖ ≤ 1) :
    ∃ f : ℂ → ℂ, DifferentiableOn ℂ f (closedBall 0 (r/K)) ∧
      (∀ z : ℂ, ‖z‖ ≤ r/K → ‖f z‖ ≤ size J * r^3) ∧
      ∀ x : ℝ, f x = (P r (p+x • v) : ℂ) := by
  have hr := h.hr.1
  have hk := h.big
  have hk' : 0 < K := by linarith
  have ht : r/K ≤ r := div_le_self hr.le hk
  have hu := ht.trans h.hr.2
  obtain ⟨f,hf,hb,he⟩ := h.holo p v hv
  have hd := localSize_one h.opt.one
  have hw : 0 ≤ RayBound.width J := by unfold localSize at hd; linarith
  have hh (x : ℝ) (_ : |x| ≤ 1) : ‖f x‖ ≤ localSize J*(r + |x|)^3 := by
    rw [he,Complex.norm_real,Real.norm_eq_abs]
    have hy : ‖p+x • v‖ ≤ r + |x| := by
      refine (norm_add_le ..).trans (add_le_add hp ?_)
      rw [norm_smul,Real.norm_eq_abs]
      exact mul_le_of_le_one_right (abs_nonneg _) hv
    refine (h.dom _).trans ((mul_le_mul_of_nonneg_left (h.opt.all h.hr _) (by norm_num)).trans ?_)
    calc
      _ ≤ 64*(RayBound.width J*((r + |x|)+(r + |x|))*(r + |x|)^2) := by
        gcongr
        exact le_add_of_nonneg_right (abs_nonneg _)
      _ ≤ _ := by
        unfold localSize
        linarith only [mul_nonneg hw (pow_nonneg (show 0 ≤ r + |x| by positivity) 3)]
  refine ⟨f,hf.mono (closedBall_subset_closedBall hu),?_,he⟩
  intro z hz
  have hz' : ‖z‖ ≤ 1/(K/r) := by simpa [div_div_eq_mul_div] using hz
  have ht' : 1/(K/r) ≤ r := by simpa [div_div_eq_mul_div] using ht
  apply cubic_near hf ((le_div_iff₀ hr).mpr (by linarith [h.hr.2]))
    (show 0 ≤ localSize J by linarith) hr ht' _ hh hz'
  intro w hw
  exact (hb w hw).trans (mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_left (by positivity) hd) (exp_pos _).le)

lemma shift (h : Dom S P J K r) (hp : ‖p‖ ≤ r) {q : Plane} (hq : ‖q-p‖ ≤ r/K) :
    |P r q - P r p| ≤ 2*size J*K*r^2 * ‖q-p‖ := by
  have hk := h.big
  have hk' : 0 < K := by linarith
  have hr := h.hr.1
  let v := ‖q-p‖⁻¹ • (q-p)
  have hv : ‖v‖ ≤ 1 := by
    unfold v
    rw [norm_smul,Real.norm_of_nonneg (by positivity)]
    rcases eq_or_ne (q-p) 0 with hz|hz
    · simp [hz]
    rw [inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)]
  have hq' : p + ‖q-p‖ • v = q := by
    unfold v
    rcases eq_or_ne (q-p) 0 with hz|hz
    · simp [sub_eq_zero.mp hz]
    rw [smul_inv_smul₀ (norm_ne_zero_iff.mpr hz),add_sub_cancel]
  obtain ⟨f,hf,hb,he⟩ := h.line hp hv
  have hh := disk_move hf (by positivity) hb (w:=(‖q-p‖:ℂ)) (by simpa using hq)
  rw [he,hq',← Complex.ofReal_zero,he,zero_smul,add_zero,← Complex.ofReal_sub,
    Complex.norm_real,Real.norm_eq_abs,Complex.norm_real,Real.norm_eq_abs,abs_norm] at hh
  exact hh.trans_eq (by field_simp)

lemma odd (h : Dom S P J K r) {x : ℝ} (hx : |x| ≤ r/K) :
    |P r (x • axis) - P r (-(x • axis))| ≤ 4*size J*K^3 * |x|^3 := by
  have hk := h.big
  have hk' : 0 < K := by linarith
  have hr := h.hr.1
  obtain ⟨f,hf,hb,he⟩ := h.line (p:=0) (by simpa using hr.le) (v:=axis) (by simp)
  have hflat : ∀ x : ℝ, |x| ≤ r/K → ‖f x‖ ≤ (64*(RayBound.width J*2))*x^2 := by
    intro y hy
    rw [he,zero_add,Complex.norm_real,Real.norm_eq_abs]
    have hl : |y| ≤ 1 := hy.trans ((div_le_self hr.le hk).trans h.hr.2)
    refine (h.dom _).trans ((mul_le_mul_of_nonneg_left
      (h.opt.sharp (v:=axis) (by simp) h.hr hl).1 (by norm_num)).trans ?_)
    obtain ⟨_,_,_,hw,_⟩ := RayBound.zoom_spec h.opt.one
    have hi : r+|y| ≤ 2 := by linarith [h.hr.2]
    nlinarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hi
      (by linarith : 0 ≤ RayBound.width J)) (sq_nonneg y)]
  obtain ⟨h0,hh⟩ := axis_flat hf (by positivity) hflat
  have hu := odd_disk hf (by positivity) h0 hh hb (w:=(x:ℂ)) (by simpa using hx)
  rw [← Complex.ofReal_neg,he,he,zero_add,zero_add,neg_smul,← Complex.ofReal_sub,
    Complex.norm_real,Real.norm_eq_abs,Complex.norm_real,Real.norm_eq_abs] at hu
  exact hu.trans_eq (by field_simp)

end Dom

end Holsm
