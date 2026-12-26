module

public import Holsm.Variation

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate
open Classical
open ContinuousLinearMap

namespace Holsm

namespace Spin

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
variable {X H W : Op F} {t : ℝ}

/-- Twice the dissipative first variation in the direction X. -/
def changeOp (X H : Op F) :=
  star X * H * X + star X * H * X - star X * X * H - H * (star X * X)

def denom (X : Op F) (t : ℝ) : Op F := 1 + ((t^2:ℝ):ℂ) • (star X * X)
def stay (X : Op F) (t : ℝ) : Op F := 1 - ((t^2:ℝ):ℂ) • (star X * X)
def jump (X : Op F) (t : ℝ) : Op F := ((2*t:ℝ):ℂ) • X

lemma delta (X H : Op F) (t : ℝ) :
    sandwich (stay X t) H + sandwich (jump X t) H - sandwich (denom X t) H =
      ((2*t^2:ℝ):ℂ) • changeOp X H := by
  simp only [sandwich_eval,stay,jump,denom,changeOp,star_add,star_sub,star_smul,star_one,
    star_mul,star_star,Complex.star_def,Complex.conj_ofReal,sub_mul,mul_sub,add_mul,mul_add,
    one_mul,mul_one,smul_mul_assoc,mul_smul_comm,Complex.ofReal_mul,Complex.ofReal_pow,
    Complex.ofReal_ofNat,smul_smul,map_pow,map_ofNat]
  module

lemma normal_delta (h : denom X t * W = 1) (H : Op F) :
    sandwich (stay X t * W) H + sandwich (jump X t * W) H - H =
      ((2*t^2:ℝ):ℂ) • sandwich W (changeOp X H) := by
  have hc (B : Op F) : sandwich (B * W) H = sandwich W (sandwich B H) := by
    simp only [sandwich_eval,star_mul,mul_assoc]
  have hd := congrArg (sandwich W) (delta X H t)
  rw [map_sub,map_add,map_smul,← hc,← hc,← hc,h,sandwich_eval (1:Op F),star_one,
    one_mul,mul_one] at hd
  exact hd

/-- Exact normalization for every sufficiently small step, even for
non-normal perturbations. -/
def stepOp (X : Op F) (t : ℝ) (h : IsUnit (denom X t)) : Operation F where
  a := stay X t * Ring.inverse (denom X t)
  b := jump X t * Ring.inverse (denom X t)
  total := by
    have he := normal_delta (Ring.mul_inverse_cancel _ h) 1
    have hc : changeOp X 1 = 0 := by simp only [changeOp,mul_one,one_mul]; abel
    rw [hc,map_zero,smul_zero,sub_eq_zero] at he
    simpa only [sandwich_eval,mul_one] using he

lemma denom_zero (X : Op F) : denom X 0 = 1 := by simp [denom]

lemma denom_lim (X : Op F) : Tendsto (denom X) (𝓝 0) (𝓝 1) := by
  rw [← denom_zero X]
  exact (show Continuous (denom X) by unfold denom; fun_prop).continuousAt

lemma step_lim (X : Op F) :
    Tendsto (fun t => Ring.inverse (denom X t)) (𝓝 0) (𝓝 1) := by
  have h : ContinuousAt Ring.inverse (1:Op F) :=
    NormedRing.inverse_continuousAt (1 : (Op F)ˣ)
  simpa only [Ring.inverse_one,Function.comp_def] using h.tendsto.comp (denom_lim X)

lemma step_eventually (X : Op F) : ∀ᶠ t in 𝓝 (0:ℝ), IsUnit (denom X t) :=
  denom_lim X (Units.isOpen.mem_nhds isUnit_one)

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

lemma mapped_delta (π : Op E →⋆ₐ[ℂ] Op F) (B : Op E) (h : IsUnit (denom B t)) (H : Op F)
    (v : F) (hp : energy H v ≤ energy (sandwich (π (stepOp B t h).a) H +
      sandwich (π (stepOp B t h).b) H) v) (ht : 0 < t) :
    0 ≤ energy (sandwich (π (Ring.inverse (denom B t))) (changeOp (π B) H)) v := by
  have hd : π (denom B t) = denom (π B) t := by
    rw [denom,denom,map_add,map_one,map_smul,map_mul,map_star]
  have he : denom (π B) t * π (Ring.inverse (denom B t)) = 1 := by
    rw [← hd,← map_mul,Ring.mul_inverse_cancel _ h,map_one]
  have ha : π (stepOp B t h).a = stay (π B) t * π (Ring.inverse (denom B t)) := by
    simp only [stepOp,stay,map_mul,map_sub,map_one,map_smul,map_star]
  have hb : π (stepOp B t h).b = jump (π B) t * π (Ring.inverse (denom B t)) := by
    simp only [stepOp,jump,map_mul,map_smul]
  rw [ha,hb] at hp
  have hy := sub_nonneg.mpr hp
  rw [energy,energy,← Complex.sub_re,← inner_sub_right,← sub_apply,normal_delta he,
    smul_apply,inner_smul_right,Complex.re_ofReal_mul] at hy
  exact nonneg_of_mul_nonneg_right hy (by positivity)

variable {σ ι : Type} [Fintype σ] [DecidableEq σ] [Fintype ι]
variable {A : Model σ ι} {p p' : Period} {J M : ℝ}
variable {I K : Type} [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K]

lemma Representation.minimum.change {r : Representation σ F} (h : r.minimum A)
    (f : I ↪ Site) (B : Op (Spins σ I)) : 0 ≤ energy (changeOp (r.π f B) (r.localH A f)) r.v := by
  let Z := changeOp (r.π f B) (r.localH A f)
  let L := fun Y : Op (Spins σ I) => energy (sandwich (r.π f Y) Z) r.v
  have hp : Continuous (r.π f) := (r.π f).toAlgHom.toLinearMap.continuous_of_finiteDimensional
  have hl : Continuous L := by
    simp only [L,energy,sandwich_eval]
    fun_prop
  have hv := (hl.continuousAt (x:=1)).tendsto.comp ((step_lim B).mono_left
    (show 𝓝[>] (0:ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds))
  have h₀ : 0 ≤ L 1 := by
    apply ge_of_tendsto hv
    filter_upwards [(step_eventually B).filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with t ht ht'
    exact mapped_delta (r.π f) B ht (r.localH A f) r.v ((stepOp B t ht).variational r f h) ht'
  simpa only [L,sandwich_eval,map_one,star_one,one_mul,mul_one] using h₀

end Spin

end Holsm
