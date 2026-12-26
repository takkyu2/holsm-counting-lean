module

public import Holsm.Correlation
public import Holsm.Limits

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate

namespace Holsm

variable {G : Type} [AddCommGroup G] [Fintype G]

variable {d : G → Plane} {J B : ℝ} {a : G → G → ℂ} {p v : Plane}

def along (d : G → Plane) (a : G → G → ℂ) (p v : Plane) (z : ℂ) : ℂ :=
  (waves d a p v z + conj (waves d a p v (conj z)))/2

lemma wave_real (p v w : Plane) (x : ℝ) :
    wave p v w x = phase (pairing (p+x • v) w) 1 := by
  unfold wave phase pairing
  simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  push_cast
  ring_nf

lemma along_real (d : G → Plane) (a : G → G → ℂ) (p v : Plane) (x : ℝ) :
    along d a p v x = (actual d a (p+x • v) : ℂ) := by
  rw [along,Complex.conj_ofReal,actual,Complex.re_eq_add_conj]
  simp only [waves,wave_real]
  simp only [wave,phase,zero_mul,add_zero,mul_one]

lemma along_diff (d : G → Plane) (a : G → G → ℂ) (p v : Plane) :
    Differentiable ℂ (along d a p v) := by
  have hh : Differentiable ℂ (waves d a p v) := by unfold waves wave; fun_prop
  have hc : Differentiable ℂ (conj ∘ waves d a p v ∘ conj) :=
    fun z => by simpa using (hh (conj z)).conj_conj
  exact (hh.add hc).div_const _

lemma wave_bound (p w : Plane) (hv : ‖v‖ ≤ 1) {z : ℂ} (hz : ‖z‖ ≤ 2) :
    ‖wave p v w z‖ ≤ Real.exp (4*‖w‖) := by
  rw [wave,Complex.norm_exp,Real.exp_le_exp]
  simp only [Complex.mul_re,Complex.I_re,Complex.I_im,mul_zero,mul_one,zero_sub,
    Complex.add_im,Complex.ofReal_im,zero_add,Complex.mul_im,Complex.ofReal_re]
  have hu := (Complex.abs_im_le_norm z).trans hz
  have ht := (pair_le v w).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hv (by norm_num)) (norm_nonneg _))
  refine (neg_le_abs _).trans ?_
  rw [abs_mul]
  exact (mul_le_mul hu ht (abs_nonneg _) (by norm_num)).trans_eq (by ring)

lemma grid_mean (h : Grid d J) (hb : 0 ≤ B)
    (ha : ∀ i j, ‖a i j‖ ≤ B * Real.exp (-4 * sep d i j)) :
    ‖(vol G:ℂ)⁻¹ * ∑ i, ∑ j, a i j‖ ≤ B*(98*J) := by
  have hv := vol_pos G
  rw [norm_mul,norm_inv,Complex.norm_real,Real.norm_of_nonneg hv.le,inv_mul_le_iff₀ hv]
  refine (norm_sum_le ..).trans ?_
  have hh (i : G) : ‖∑ j, a i j‖ ≤ B*(98*J) := by
    refine (norm_sum_le ..).trans ((Finset.sum_le_sum (fun j _ => ha i j)).trans ?_)
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (sum_exp h i) hb
  simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,vol] using
    Finset.sum_le_sum (s:=Finset.univ) (fun i _ => hh i)

lemma waves_bound (h : Grid d J) (hb : 0 ≤ B)
    (ha : ∀ i j, ‖a i j‖ ≤ B * Real.exp (-8 * sep d i j))
    (p : Plane) (hv : ‖v‖ ≤ 1) {z : ℂ} (hz : ‖z‖ ≤ 2) :
    ‖waves d a p v z‖ ≤ B*(98*J) := by
  apply grid_mean h hb
  intro i j
  rw [norm_mul]
  refine (mul_le_mul (wave_bound _ _ hv hz) (ha i j) (norm_nonneg _) (Real.exp_pos _).le).trans_eq ?_
  rw [mul_left_comm,← Real.exp_add]
  unfold sep
  ring_nf

lemma along_bound (h : Grid d J) (hb : 0 ≤ B)
    (ha : ∀ i j, ‖a i j‖ ≤ B * Real.exp (-8 * sep d i j))
    (p : Plane) (hv : ‖v‖ ≤ 1) {z : ℂ} (hz : ‖z‖ ≤ 2) :
    ‖along d a p v z‖ ≤ B*(98*J) := by
  rw [along,norm_div,Complex.norm_ofNat,div_le_iff₀ (by norm_num)]
  refine (norm_add_le ..).trans ?_
  rw [Complex.norm_conj]
  linarith [waves_bound h hb ha p hv hz,waves_bound h hb ha p hv (z:=conj z) (by simpa using hz)]

lemma phase_lip (x y : ℝ) : ‖phase x 1 - phase y 1‖ ≤ |x-y| := by
  have hh : ∀ t ∈ (Set.univ : Set ℝ), HasDerivWithinAt (phase 1)
      ((↑(1:ℝ) * Complex.I) * phase 1 t) Set.univ t :=
    fun t _ => (phase_deriv _ _).hasDerivWithinAt
  have hn (t : ℝ) (_ : t ∈ (Set.univ : Set ℝ)) :
      ‖((↑(1:ℝ) * Complex.I) * phase 1 t)‖ ≤ 1 := by
    rw [norm_mul,phase_norm]; simp
  have hl := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hh hn convex_univ
    (Set.mem_univ y) (Set.mem_univ x)
  simpa [phase,Real.norm_eq_abs] using hl

lemma unit_dir (q : Plane) : ∃ v : Plane, ‖v‖ ≤ 1 ∧ ‖q‖ • v = q := by
  refine ⟨‖q‖⁻¹ • q,?_,?_⟩
  · rw [norm_smul,Real.norm_of_nonneg (by positivity)]
    rcases eq_or_ne q 0 with h|h
    · simp [h]
    rw [inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]
  · rcases eq_or_ne q 0 with h|h
    · simp [h]
    rw [smul_inv_smul₀ (norm_ne_zero_iff.mpr h)]

lemma actual_le (h : Grid d J) (hb : 0 ≤ B)
    (ha : ∀ i j, ‖a i j‖ ≤ B * Real.exp (-8 * sep d i j)) (p : Plane) :
    |actual d a p| ≤ B*(98*J) :=
  (Complex.abs_re_le_norm _).trans (waves_bound h hb ha p (by simp) (by simp))

lemma actual_lip (h : Grid d J) (hb : 0 ≤ B)
    (ha : ∀ i j, ‖a i j‖ ≤ B * Real.exp (-8 * sep d i j)) {p q : Plane}
    (hq : ‖q-p‖ ≤ 1) : |actual d a q - actual d a p| ≤
      (2*(B*(98*J))) * ‖q-p‖ := by
  obtain ⟨v,hv,he⟩ := unit_dir (q-p)
  have hq' : p + ‖q-p‖ • v = q := by rw [he,add_sub_cancel]
  have hh := disk_move (along_diff d a p v).differentiableOn zero_lt_one
    (fun z hz => along_bound h hb ha p hv (hz.trans (by norm_num)))
    (w:=(‖q-p‖:ℂ)) (by simpa using hq)
  rw [along_real,hq',← Complex.ofReal_zero,along_real,zero_smul,add_zero,← Complex.ofReal_sub,
    Complex.norm_real,Real.norm_eq_abs,Complex.norm_real,Real.norm_eq_abs,abs_norm,div_one] at hh
  exact hh

end Holsm
