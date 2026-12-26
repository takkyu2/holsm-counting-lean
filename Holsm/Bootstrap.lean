module

public import Holsm.Quotient

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate
open Metric Real

namespace Holsm

/-- All constants are uniform in direction. The second Taylor coefficient
is the only real-axis input besides spectral monotonicity. -/
structure RayBound (f : ℝ → ℂ → ℂ) (J : ℝ) : Prop where
  one : 1 ≤ J
  holo : ∀ r ∈ Ioc (0:ℝ) 1, DifferentiableOn ℂ (f r) (closedBall 0 1)
  even : ∀ r ∈ Ioc (0:ℝ) 1, ∀ z, f r (-z) = f r z
  growth : ∀ r ∈ Ioc (0:ℝ) 1, ∀ z : ℂ, ‖z‖ ≤ 1 → ‖f r z‖ ≤ r * exp (J/r)
  axis : ∀ r ∈ Ioc (0:ℝ) 1, ‖f r 0‖ ≤ J*r
  mono : ∀ r s : ℝ, 0 < r → r ≤ s → s ≤ 1 → ∀ x : ℝ, |x| ≤ 1 →
    ‖f r x‖ ≤ 16*‖f s x‖

variable {f : ℝ → ℂ → ℂ} {J r B a : ℝ}

def SmallRay (f : ℝ → ℂ → ℂ) (a B r : ℝ) :=
  ∀ x : ℝ, |x| ≤ a*r → ‖f r x‖ ≤ B*r

namespace RayBound

lemma start (h : RayBound f J) (hb : exp (2*J) ≤ B) (hr : r ∈ Ioc (0:ℝ) 1)
    (hr' : 1 ≤ 2*r) {x : ℝ} (hx : |x| ≤ 1) : ‖f r x‖ ≤ B*r := by
  have hj := h.one
  have hp := hr.1
  refine (h.growth r hr _ (by simpa using hx)).trans ?_
  rw [mul_comm B]
  exact mul_le_mul_of_nonneg_left ((exp_le_exp.mpr ((div_le_iff₀ hp).mpr
    (by nlinarith))).trans hb) hp.le

lemma global (h : RayBound f J) (hb : exp (2*J) ≤ B) (ha : 0 < a) (ha' : a ≤ 1)
    (hr : r ∈ Ioc (0:ℝ) 1) (hi : ∀ s, r ≤ s → s ≤ 1 → SmallRay f a B s)
    {x : ℝ} (hx : |x| ≤ 1) : ‖f r x‖ ≤ (32*B/a)*(r+|x|) := by
  have hp := hr.1
  have ht := (exp_pos _).trans_le hb
  let s := min 1 (r+|x|/a)
  have hs : r ≤ s := le_min hr.2 (le_add_of_nonneg_right (by positivity))
  have hs' : s ≤ 1 := min_le_left _ _
  have hh : ‖f s x‖ ≤ B*s := by
    rcases le_total 1 (r+|x|/a) with hh|hh
    · have hs1 : s = 1 := min_eq_left hh
      rw [hs1]
      exact h.start hb ⟨zero_lt_one,le_rfl⟩ (by norm_num) hx
    · refine hi s hs hs' _ ?_
      rw [show s = _ from min_eq_right hh,mul_add,mul_div_cancel₀ _ ha.ne']
      exact le_add_of_nonneg_left (by positivity)
  refine (h.mono r s hp hs hs' x hx).trans ((mul_le_mul_of_nonneg_left hh (by norm_num)).trans ?_)
  rw [← mul_assoc,div_mul_eq_mul_div,le_div_iff₀ ha]
  have hs2 := (le_div_iff₀ ha).mp (show s-r ≤ |x|/a by
    linarith [show s ≤ r+|x|/a from min_le_right _ _])
  have hs3 : s*a ≤ 2*(r+|x|) := by nlinarith [abs_nonneg x]
  linarith only [mul_le_mul_of_nonneg_left hs3 ht.le]

lemma step_real (h : RayBound f J) (hb : exp (2*J) ≤ B) (ha : 0 < a) (ha' : a ≤ 1)
    (hr : r ∈ Ioc (0:ℝ) 1) (hi : ∀ s, 2*r ≤ s → s ≤ 1 → SmallRay f a B s)
    {x : ℝ} (hx : |x| ≤ 1) : ‖f r x‖ ≤ (1024*B/a)*(r+|x|) := by
  have hp := hr.1
  have ht := (exp_pos _).trans_le hb
  rcases le_total 1 (2*r) with hs | hs
  · refine (h.start hb hr hs hx).trans ?_
    rw [div_mul_eq_mul_div,le_div_iff₀ ha]
    have hh : r*a ≤ 1024*(r+|x|) := by nlinarith [abs_nonneg x]
    linarith only [mul_le_mul_of_nonneg_left hh ht.le]
  have hh := h.global hb ha ha' (show 2*r ∈ Ioc (0:ℝ) 1 from ⟨by positivity,hs⟩) hi hx
  refine (h.mono _ _ hp (by linarith : r ≤ 2*r) hs x hx).trans ?_
  refine (mul_le_mul_of_nonneg_left hh (by norm_num)).trans ?_
  rw [show 1024*B/a = 32*(32*B/a) by ring]
  linarith only [mul_nonneg (by positivity : 0 ≤ 32*B/a) (abs_nonneg x)]

lemma vary (h : RayBound f J) {D : ℝ} (hd : 1 ≤ D) (hr : r ∈ Ioc (0:ℝ) 1)
    (hi : ∀ x : ℝ, |x| ≤ 1 → ‖f r x‖ ≤ D*(r+|x|)) {x : ℝ} (hx : |x| ≤ 1) :
    ‖f r x - f r 0‖ ≤ (8*D*exp 3*J^2)*x^2/r := by
  have hj := h.one
  have hp := hr.1
  have hj' : 0 < J := by linarith
  have hk := (le_div_iff₀ hp).mpr (by linarith [hr.2] : 1*r ≤ J)
  have hs : 1/(J/r) ≤ r := by
    rw [div_div_eq_mul_div,div_le_iff₀ hj']; nlinarith
  refine (weighted_change (h.holo r hr) (h.even r hr) hk (by linarith : 0 ≤ D)
    hp hs (fun z hz => (h.growth r hr z hz).trans ?_) hi hx).trans_eq ?_
  · exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hp.le hd) (exp_pos _).le
  · field_simp; ring

def zoom (J : ℝ) := 1/(16384*exp 3*J^2)
def budget (J : ℝ) := exp (2*J)
def width (J : ℝ) := 1024*budget J / zoom J
def cost (J : ℝ) := 8*width J*exp 3*J^2

lemma zoom_spec (hj : 1 ≤ J) : 0 < zoom J ∧ zoom J ≤ 1 ∧
    2*J ≤ budget J ∧ 1 ≤ width J ∧ cost J * zoom J ^ 2 = budget J / 2 := by
  have hj' : 0 < J := by linarith
  have hz : 0 < zoom J := by unfold zoom; positivity
  have hz' : zoom J ≤ 1 := by
    unfold zoom
    rw [div_le_iff₀ (by positivity)]
    have h := one_le_exp_iff.mpr (by norm_num : (0:ℝ) ≤ 3)
    nlinarith [one_le_mul_of_one_le_of_one_le h (one_le_pow₀ (n:=2) hj)]
  have hb : 2*J ≤ budget J := by unfold budget; linarith [Real.add_one_le_exp (2*J)]
  refine ⟨hz,hz',hb,?_,?_⟩
  · unfold width; rw [le_div_iff₀ hz]; linarith
  · unfold cost width zoom; field_simp; ring

lemma uniform (h : RayBound f J) (hr : r ∈ Ioc (0:ℝ) 1) :
    SmallRay f (zoom J) (budget J) r := by
  obtain ⟨ha,ha',hb,hd,he⟩ := zoom_spec h.one
  have hj := h.one
  have hc : 0 ≤ cost J := by
    have hh : 0 < width J := by linarith
    unfold cost
    positivity
  suffices ∀ n : ℕ, ∀ s ∈ Ioc (0:ℝ) 1, 1 ≤ 2^n*s → SmallRay f (zoom J) (budget J) s by
    obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (1/r) (by norm_num : (1:ℝ) < 2)
    exact this n r hr ((div_lt_iff₀ hr.1).mp hn).le
  intro n
  induction n with
  | zero =>
    intro s hs hle x hx
    simp only [pow_zero,one_mul] at hle
    exact h.start le_rfl hs (by linarith) (hx.trans ((mul_le_of_le_one_left hs.1.le ha').trans hs.2))
  | succ n ih =>
    intro s hs hle x hx
    have hs' := hs.1
    have hu : |x| ≤ 1 := hx.trans ((mul_le_of_le_one_left hs.1.le ha').trans hs.2)
    have hi (u : ℝ) (hu : 2*s ≤ u) (hu' : u ≤ 1) : SmallRay f (zoom J) (budget J) u := by
      rw [pow_succ,mul_assoc] at hle
      exact ih u ⟨by linarith,hu'⟩ (hle.trans (mul_le_mul_of_nonneg_left hu (by positivity)))
    have hv := h.vary hd hs (fun y hy => h.step_real le_rfl ha ha' hs hi hy) hu
    change ‖f s x - f s 0‖ ≤ cost J * x^2/s at hv
    have hq : cost J * x^2/s ≤ budget J/2*s := by
      rw [div_le_iff₀ hs',← he]
      have hh := pow_le_pow_left₀ (abs_nonneg _) hx 2
      rw [sq_abs] at hh
      exact (mul_le_mul_of_nonneg_left hh hc).trans_eq (by ring)
    linarith only [norm_sub_norm_le (f s x) (f s 0),h.axis s hs,hv,hq,
      mul_le_mul_of_nonneg_right hb hs'.le]

lemma sharp (h : RayBound f J) (hr : r ∈ Ioc (0:ℝ) 1)
    {x : ℝ} (hx : |x| ≤ 1) :
    ‖f r x‖ ≤ width J * (r+|x|) ∧ ‖f r x - f r 0‖ ≤ cost J * x^2/r := by
  obtain ⟨ha,ha',_,hd,_⟩ := zoom_spec h.one
  have hh (x : ℝ) (hx : |x| ≤ 1) : ‖f r x‖ ≤ width J * (r+|x|) :=
    h.step_real le_rfl ha ha' hr (fun s hs hs' => h.uniform ⟨by linarith [hr.1],hs'⟩) hx
  exact ⟨hh _ hx,h.vary hd hr hh hx⟩

end RayBound

end Holsm
