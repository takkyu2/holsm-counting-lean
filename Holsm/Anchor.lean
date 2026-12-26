module

public import Holsm.Calibration

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate

namespace Holsm

variable {J K γ c ρ r : ℝ} {S P : Response} {p q : Plane}

def center (γ r : ℝ) : Plane := (γ*r) • axis

def coreValue (P : Response) (γ r : ℝ) := P r (center γ r) + P r (-(center γ r))

open RayBound

def shoulder (S : Response) (M r : ℝ) (p : Plane) :=
  floorCoeff M * (S r p - 64*(S (r/M) p + S (M*r) p/M^2))

lemma shoulder_le {M : ℝ} (h : Optical S J) (hM : M = ratio J) (hr : 0 < r) (hu : M*r ≤ 1)
    (hx : ‖p‖ ≤ r/M) :
    floorCoeff M * (S r p - 64*(2*width J*(r/M)*‖p‖^2 + 2*width J*(r/M)*‖p‖^2))
      ≤ shoulder S M r p := by
  have hm : 1 ≤ M := hM.symm ▸ (ratio_spec h.one).1
  have hm' : 0 < M := by linarith
  obtain ⟨_,_,_,hw,_⟩ := zoom_spec h.one
  have hp : 0 < width J := by linarith
  have h0 : r/M ≤ M*r := (div_le_self hr.le hm).trans (le_mul_of_one_le_left hr.le hm)
  have h1 := h.all (show r/M ∈ Ioc (0:ℝ) 1 from ⟨by positivity,h0.trans hu⟩) p
  have h2 := h.all (show M*r ∈ Ioc (0:ℝ) 1 from ⟨by positivity,hu⟩) p
  unfold shoulder
  refine mul_le_mul_of_nonneg_left (sub_le_sub_left (mul_le_mul_of_nonneg_left
    (add_le_add ?_ ?_) (by norm_num)) _) (by unfold floorCoeff; positivity)
  · refine h1.trans ?_
    rw [show 2*width J*(r/M) = width J*(r/M+r/M) by ring]
    gcongr
  · rw [div_le_iff₀ (by positivity)]
    refine h2.trans ?_
    rw [show 2*width J*(r/M)*‖p‖^2*M^2 = width J*(M*r+M*r)*‖p‖^2 by field_simp; ring]
    gcongr; exact hx.trans h0

lemma Calibration.cpos (a : Calibration J K γ c ρ) : 0 < c := by
  have hd := (ratio_spec a.one).2.2.2
  have hg := a.pos
  rw [a.mass]; positivity

lemma Calibration.gunit (a : Calibration J K γ c ρ) : γ ≤ 1 :=
  a.disk.trans (div_le_self zero_le_one a.big)

lemma Calibration.center_norm (a : Calibration J K γ c ρ) (hr : 0 < r) :
    ‖center γ r‖ = γ*r := by
  have hg := a.pos
  rw [center,norm_smul,norm_axis,mul_one,Real.norm_of_nonneg (by positivity)]

lemma Calibration.anchor (a : Calibration J K γ c ρ) (h : Optical S J)
    (hr : 0 < r) (hu : ratio J*r ≤ 1) : 32*c*r^3 ≤ shoulder S (ratio J) r (center γ r) := by
  have hj := a.one
  have hj' : 0 < J := by linarith
  have hg := a.pos
  have hm := (ratio_spec hj).1
  have hm' : 0 < ratio J := by linarith
  have hr' : r ≤ 1 := by nlinarith
  have hs : ‖center γ r‖ ≤ r/ratio J := by
    rw [a.center_norm hr]
    exact (mul_le_mul_of_nonneg_right a.scale hr.le).trans_eq (by ring)
  refine le_trans ?_ (shoulder_le h rfl hr hu hs)
  rw [a.center_norm hr]
  have h0 := (h.sharp (v:=axis) (by simp) (r:=r) ⟨hr,hr'⟩
    (x:=γ*r) (by rw [abs_of_pos (by positivity)]; nlinarith [a.gunit])).2 rfl
  have hl : r/(2*J)*(γ*r)^2 ≤ S r (center γ r) := by
    refine le_trans ?_ h0
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    rw [show cost J*(γ*r)^2/r = cost J * γ^2 * r by field_simp]
    have he : r/(2*J) = 1/(2*J)*r := by ring
    rw [he]
    have hh : r/J = 2*(1/(2*J)*r) := by ring
    rw [hh]; linarith [mul_le_mul_of_nonneg_right a.lower hr.le]
  have hbd : 256*width J*(r/ratio J) ≤ r/(4*J) := by
    obtain ⟨_,_,_,hw,_⟩ := zoom_spec hj
    have hw' : 0 < width J := by linarith
    unfold ratio
    field_simp
    linarith
  rw [a.mass,unitMass,show 32*(floorCoeff (ratio J)/(4*J)*γ^2/32)*r^3 =
      floorCoeff (ratio J)*(r/(4*J)*(γ*r)^2) by ring]
  apply mul_le_mul_of_nonneg_left _ (by unfold floorCoeff; positivity)
  rw [show r/(2*J) = 2*(r/(4*J)) by ring] at hl
  linarith only [hl,mul_le_mul_of_nonneg_right hbd (sq_nonneg (γ*r))]

/-- Valid also in any one component dominated by the original state. -/
lemma Calibration.near (a : Calibration J K γ c ρ) (h : Dom S P J K r)
    (hq : ‖q-center γ r‖ ≤ ρ*r ∨ ‖q-(-center γ r)‖ ≤ ρ*r) :
    coreValue P γ r ≤ 2 * P r q + 3*c*r^3 := by
  have hr := h.hr.1
  have hk := a.big
  have hk' : 0 < K := by linarith
  have hg := a.pos
  have hs := size_pos a.one
  have he : γ*r ≤ r/K := (mul_le_mul_of_nonneg_right a.disk hr.le).trans_eq (by ring)
  have hu : |P r (center γ r) - P r (-(center γ r))| ≤ c*r^3 := by
    have ho := h.odd (x:=γ*r) (by rwa [abs_of_pos (by positivity)])
    rw [abs_of_pos (show 0 < γ*r by positivity)] at ho
    rw [a.mass]
    exact ho.trans (by linarith only [mul_le_mul_of_nonneg_right a.cube (show 0 ≤ γ^2*r^3 by positivity)])
  have hv : ‖center γ r‖ ≤ r :=
    (a.center_norm hr).le.trans (mul_le_of_le_one_left hr.le a.gunit)
  have hh (p : Plane) (hp : ‖p‖ ≤ r) (hq : ‖q-p‖ ≤ ρ*r) :
      |P r q - P r p| ≤ c*r^3 := by
    have hd := h.shift hp (hq.trans ((mul_le_mul_of_nonneg_right a.small hr.le).trans he))
    exact hd.trans ((mul_le_mul_of_nonneg_left hq (by positivity)).trans
      (by linarith only [mul_le_mul_of_nonneg_right a.move (pow_nonneg hr.le 3)]))
  unfold coreValue
  rcases hq with ht|ht
  · linarith only [(abs_le.mp hu).1,(abs_le.mp (hh _ hv ht)).1]
  · linarith only [(abs_le.mp hu).2,(abs_le.mp (hh _ (by rwa [norm_neg]) ht)).1]

lemma Calibration.pocket (a : Calibration J K γ c ρ) (h : Dom S P J K r)
    (hu : ratio J*r ≤ 1)
    (hb : shoulder S (ratio J) r (center γ r) ≤ coreValue P γ r)
    (hq : ‖q-center γ r‖ ≤ ρ*r ∨ ‖q-(-center γ r)‖ ≤ ρ*r) :
    14*c*r^3 ≤ P r q := by
  linarith only [a.near h hq,hb,a.anchor h.opt h.hr.1 hu,
    mul_nonneg a.cpos.le (pow_nonneg h.hr.1.le 3)]

end Holsm
