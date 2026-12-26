module

public import Holsm.Bootstrap
public import Holsm.Cubic

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate
open Metric Real

namespace Holsm

@[simp] lemma norm_axis : ‖axis‖ = 1 := by simp [axis,Prod.norm_def]

abbrev Response := ℝ → Plane → ℝ

/-- Growth of the continuation in any real direction, on a fixed disk. -/
def LineControl (S : Response) (J : ℝ) : Prop :=
  ∀ r ∈ Ioc (0:ℝ) 1, ∀ p v : Plane, ‖v‖ ≤ 1 →
    ∃ f : ℂ → ℂ, DifferentiableOn ℂ f (closedBall 0 1) ∧
      (∀ z : ℂ, ‖z‖ ≤ 1 → ‖f z‖ ≤ r^3*exp (J/r)) ∧
      ∀ x : ℝ, f x = (S r (p+x • v) : ℂ)

/-- The long-wave input concerns the directional limit at fixed r only. -/
structure Optical (S : Response) (J : ℝ) : Prop where
  one : 1 ≤ J
  holo : LineControl S J
  pos : ∀ r ∈ Ioc (0:ℝ) 1, ∀ p, 0 ≤ S r p
  even : ∀ r ∈ Ioc (0:ℝ) 1, ∀ p, S r (-p) = S r p
  mono : ∀ r s : ℝ, 0 < r → r ≤ s → s ≤ 1 → ∀ p, S r p ≤ 16*S s p
  upper : ∀ r ∈ Ioc (0:ℝ) 1, ∀ v : Plane, ‖v‖ ≤ 1 →
    ∀ᶠ x : ℝ in 𝓝[>] 0, S r (x • v) ≤ J*r*x^2
  lower : ∀ r ∈ Ioc (0:ℝ) 1, ∀ᶠ x : ℝ in 𝓝[>] 0, r/J*x^2 ≤ S r (x • axis)

variable {S : Response} {J r : ℝ} {v : Plane}

lemma real_axis_lim (f : ℂ → ℂ) (hf : DifferentiableOn ℂ f (closedBall 0 1)) :
    Tendsto (fun t : ℝ => ‖f t‖) (𝓝[>] 0) (𝓝 ‖f 0‖) := by
  have ht := hf.continuousOn.continuousAt (closedBall_mem_nhds 0 one_pos)
  exact ht.norm.tendsto.comp ((by simpa using Complex.continuous_ofReal.tendsto (0:ℝ) :
    Tendsto Complex.ofReal (𝓝 0) (𝓝 0)).mono_left nhdsWithin_le_nhds)

lemma optical_line (h : Optical S J) (hv : ‖v‖ ≤ 1) (hr : r ∈ Ioc (0:ℝ) 1) :
    ∃ f : ℂ → ℂ, DifferentiableOn ℂ f (closedBall 0 1) ∧ (∀ z, f (-z) = f z) ∧
      (∀ z : ℂ, ‖z‖ ≤ 1 → ‖f z‖ ≤ r*exp (J/r)) ∧
      (∀ x : ℝ, ‖f x‖*x^2 = S r (x • v)) ∧ ‖f 0‖ ≤ J*r ∧
      (v = axis → r/J ≤ ‖f 0‖) := by
  obtain ⟨g,hg,hb,he⟩ := h.holo _ hr 0 v hv
  let F := fun z : ℂ => (g z + g (-z))/2
  have hgf : DifferentiableOn ℂ (fun z => g (-z)) (closedBall 0 1) :=
    hg.comp (differentiableOn_id.neg) (by intro z hz; simpa using hz)
  have hd : DifferentiableOn ℂ F (closedBall 0 1) := (hg.add hgf).div_const _
  have hvn (z : ℂ) : F (-z) = F z := by simp only [F,neg_neg,add_comm]
  have hrx (x : ℝ) : ‖F x‖ = S r (x • v) := by
    have h1 : F x = (S r (x • v) : ℂ) := by
      unfold F
      rw [← Complex.ofReal_neg,he,he,zero_add,zero_add,neg_smul,h.even r hr]
      ring
    rw [h1,Complex.norm_real,Real.norm_of_nonneg (h.pos _ hr _)]
  have h0 : F 0 = 0 := by
    apply norm_le_zero_iff.mp
    have hu : Tendsto (fun x : ℝ => J*r*x^2) (𝓝[>] 0) (𝓝 0) := by
      simpa [Pi.mul_def,Pi.pow_def] using (tendsto_nhdsWithin_of_tendsto_nhds (s:=Ioi (0:ℝ))
        ((continuous_const (y:=J*r)).mul (continuous_id.pow 2) |>.tendsto 0))
    apply le_of_tendsto_of_tendsto (real_axis_lim _ hd) hu
    exact (h.upper _ hr v hv).mono fun x hx => (hrx x).le.trans hx
  have hh : dslope F 0 0 = 0 := by rw [dslope_same]; exact (even_deriv hd hvn).deriv
  have hfd := second_disk hd zero_lt_one
  have ha (x : ℝ) : ‖second F x‖*x^2 = S r (x • v) := by
    rw [← hrx,← second_mult h0 hh,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  refine ⟨second F,hfd,even_second hd hvn h0,?_,ha,?_,?_⟩
  · intro z hz
    apply second_unit hd hvn h0 _ hz
    intro w hw
    have hp := hr.1
    unfold F
    rw [norm_div,Complex.norm_ofNat,div_le_iff₀ (by norm_num)]
    have hl : r^3 ≤ r := pow_le_of_le_one hp.le hr.2 (by decide)
    exact (norm_add_le ..).trans (by linarith [hb w hw,hb (-w) (by simpa using hw),mul_le_mul_of_nonneg_right hl (exp_pos (J/r)).le])
  · apply le_of_tendsto (real_axis_lim _ hfd)
    filter_upwards [h.upper _ hr v hv,self_mem_nhdsWithin] with x hx hx'
    exact le_of_mul_le_mul_right ((ha x).le.trans hx) (pow_pos (show 0 < x from hx') _)
  · rintro rfl
    apply ge_of_tendsto (real_axis_lim _ hfd)
    filter_upwards [h.lower _ hr,self_mem_nhdsWithin] with x hx hx'
    exact le_of_mul_le_mul_right (hx.trans_eq (ha x).symm) (pow_pos (show 0 < x from hx') _)

lemma Optical.sharp (h : Optical S J) (hv : ‖v‖ ≤ 1)
    (hr : r ∈ Ioc (0:ℝ) 1) {x : ℝ} (hx : |x| ≤ 1) :
    S r (x • v) ≤ RayBound.width J * (r+|x|) * x^2 ∧
    (v = axis → (r/J - RayBound.cost J * x^2/r) * x^2 ≤ S r (x • v)) := by
  choose F hF using fun s (hs : s ∈ Ioc (0:ℝ) 1) => optical_line h hv hs
  let f := fun (s : ℝ) => if hs : s ∈ Ioc (0:ℝ) 1 then F s hs else fun _ => (0:ℂ)
  have he {s : ℝ} (hs : s ∈ Ioc (0:ℝ) 1) (x : ℝ) : ‖f s x‖*x^2 = S s (x • v) := by
    rw [show f s = F s hs from dite_eq_left hs]
    exact (hF s hs).2.2.2.1 x
  have hh : RayBound f J := by
    refine ⟨h.one,?_,?_,?_,?_,?_⟩
    · intro s hs; rw [show f s = F s hs from dite_eq_left hs]; exact (hF s hs).1
    · intro s hs; rw [show f s = F s hs from dite_eq_left hs]; exact (hF s hs).2.1
    · intro s hs; rw [show f s = F s hs from dite_eq_left hs]; exact (hF s hs).2.2.1
    · intro s hs; rw [show f s = F s hs from dite_eq_left hs]; exact (hF s hs).2.2.2.2.1
    · intro s t hs hst ht y _
      have hs' : s ∈ Ioc (0:ℝ) 1 := ⟨hs,hst.trans ht⟩
      have ht' : t ∈ Ioc (0:ℝ) 1 := ⟨hs.trans_le hst,ht⟩
      have hu (z : ℝ) (hz : z ≠ 0) : ‖f s z‖ ≤ 16*‖f t z‖ := by
        apply le_of_mul_le_mul_right _ (sq_pos_of_ne_zero hz)
        rw [mul_assoc,he hs',he ht']
        exact h.mono _ _ hs hst ht _
      by_cases hy : y = 0
      · rw [hy,Complex.ofReal_zero]
        have hd (s : ℝ) (hs : s ∈ Ioc (0:ℝ) 1) : DifferentiableOn ℂ (f s) (closedBall 0 1) := by
          rw [show f s = F s hs from dite_eq_left hs]; exact (hF s hs).1
        exact le_of_tendsto_of_tendsto (real_axis_lim _ (hd s hs'))
          ((real_axis_lim _ (hd t ht')).const_mul 16)
          (by filter_upwards [self_mem_nhdsWithin] with z hz; exact hu z (show 0 < z from hz).ne')
      exact hu y hy
  rw [← he hr]
  have h1 := hh.sharp hr hx
  refine ⟨mul_le_mul_of_nonneg_right h1.1 (sq_nonneg _),?_⟩
  intro ha
  have hl : r/J ≤ ‖f r 0‖ := by
    rw [show f r = F r hr from dite_eq_left hr]; exact (hF r hr).2.2.2.2.2 ha
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  linarith [h1.2,norm_sub_norm_le (f r 0) (f r x),norm_sub_rev (f r x) (f r 0)]

lemma Optical.small (h : Optical S J) (hr : r ∈ Ioc (0:ℝ) 1) {p : Plane} (hp : ‖p‖ ≤ 1) :
    S r p ≤ RayBound.width J * (r+‖p‖) * ‖p‖^2 := by
  have ht : ‖‖p‖⁻¹ • p‖ ≤ 1 := by
    rw [norm_smul,Real.norm_of_nonneg (by positivity)]
    rcases eq_or_ne p 0 with rfl|hn
    · simp
    rw [inv_mul_cancel₀ (norm_ne_zero_iff.mpr hn)]
  have hq : ‖p‖ • (‖p‖⁻¹ • p) = p := by
    rcases eq_or_ne p 0 with rfl|hn
    · simp
    rw [smul_inv_smul₀ (norm_ne_zero_iff.mpr hn)]
  simpa only [abs_norm,hq] using (h.sharp ht hr (x:=‖p‖) (by simpa using hp)).1

end Holsm
