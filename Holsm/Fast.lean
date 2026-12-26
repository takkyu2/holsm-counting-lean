module

public import Holsm.TimeBounds

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate

namespace Holsm

variable {f g : ℝ → ℂ} {C D T : ℝ}

lemma fastTime.inc (hf : fastTime f C) (h : C ≤ D) : fastTime f D := by
  refine ⟨hf.1.trans_le h,fun T ht => timeBound.mono (hf.2 T ht) le_rfl h ?_⟩
  gcongr

lemma finiteTime.fast (hf : finiteTime f) : ∃ C, fastTime f C := by
  obtain ⟨T,C,ht,hc,hf⟩ := hf
  let D := C*(1+T)^16
  have hd : C ≤ D := le_mul_of_one_le_right hc.le
    (one_le_pow₀ (by linarith : 1 ≤ 1+T))
  have hd' := hc.trans_le hd
  refine ⟨D,hd',?_⟩
  intro u hu
  rcases le_total T u with h|h
  · exact timeBound.mono hf h hd (by positivity)
  intro V _ _ _ ι _ x v M N hm hn hM hN
  have hh : C ≤ D/(1+u)^16 := by
    rw [le_div_iff₀ (by positivity)]
    unfold D; gcongr
  exact (timeBound.localOnly hf x v hn (fun t _ => hN t)).trans
    ((mul_le_mul_of_nonneg_right hh hn).trans (le_add_of_nonneg_left (by positivity)))

def flipF (f : ℝ → ℂ) (z : ℝ) := conj (f (-z))

lemma phase_neg_left (x t : ℝ) : phase (-x) t = conj (phase x t) := by
  rw [← phase_neg]; simp [phase]

lemma timeBound.flip (hf : timeBound f T C D) (hc : 0 ≤ C) (hd : 0 ≤ D) :
    timeBound (flipF f) T C D := by
  intro V _ _ _ ι _ x v M N hm hn hM hN
  let w := ∑ i, flipF f (x i) • v i
  by_cases hw : w = 0
  · change ‖w‖ ≤ _
    rw [hw,norm_zero]; positivity
  obtain ⟨L,hL,hv⟩ := exists_dual_vector ℂ w (norm_ne_zero_iff.mpr hw)
  change L w = (‖w‖:ℂ) at hv
  have he (t : ℝ) : ‖∑ i, phase (-x i) t * conj (L (v i))‖ ≤ ‖∑ i, phase (x i) t • v i‖ := by
    simp only [phase_neg_left,← map_mul,← map_sum,Complex.norm_conj]
    have hi := L.le_opNorm (∑ i, phase (x i) t • v i)
    simpa only [map_sum,map_smul,smul_eq_mul,hL,one_mul] using hi
  have hh := hf (fun i => -x i) (fun i => conj (L (v i))) hm hn
    (fun t h => (he t).trans (hM t h)) (fun t => (he t).trans (hN t))
  have hu : conj (L w) = ∑ i, f (-x i) • conj (L (v i)) := by
    simp only [w,map_sum,map_smul,smul_eq_mul,map_mul,flipF,starRingEnd_self_apply]
  change ‖w‖ ≤ _
  rw [← hu,hv,Complex.norm_conj,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _)] at hh
  exact hh

lemma fastTime.flip (hf : fastTime f C) : fastTime (flipF f) C :=
  ⟨hf.1, fun t ht => timeBound.flip (hf.2 _ ht) hf.1.le
    (div_nonneg hf.1.le (by positivity))⟩

lemma fastTime.const : fastTime (fun _ => 1) 1 := by
  refine ⟨zero_lt_one,?_⟩
  intro T ht V _ _ _ ι _ x v M N hm hn hM hN
  simpa only [phase_zero,one_mul] using (hM 0 (by simpa using ht)).trans
    (le_add_of_nonneg_right (show 0 ≤ 1/(1+T)^16*N by positivity))

def smoothFilter (f : ℝ → ℂ) := HasCompactSupport f ∧ ContDiff ℝ (↑(⊤ : ℕ∞)) f

def freq (f : ℝ → ℂ) (x : ℝ) := (x:ℂ) * f x

lemma smoothFilter.fast (h : smoothFilter f) : ∃ C, fastTime f C :=
  schwartz_time (h.1.toSchwartzMap h.2)

lemma smoothFilter.times (h : smoothFilter f) : smoothFilter (freq f) :=
  ⟨HasCompactSupport.mul_left (f:=Complex.ofReal) h.1,Complex.ofRealCLM.contDiff.mul h.2⟩

lemma smooth_window {a b : ℝ} (ha : 0 < a) (hb : a ≤ b) :
    ∃ g, smoothFilter g ∧ WindowFn g (a/2) (2*b) ∧ ∀ z ∈ Icc a b, g z = 1 := by
  let f : ContDiffBump ((a+b)/2) := ⟨(b-a)/2+a/4,(b-a)/2+a/2,by linarith,by linarith⟩
  let g (z : ℝ) := (f z : ℂ)
  have hc : ContDiff ℝ (↑(⊤ : ℕ∞)) g := Complex.ofRealCLM.contDiff.comp f.contDiff
  have hs : HasCompactSupport g :=
    f.hasCompactSupport.comp_left (g:=Complex.ofReal) (by simp)
  refine ⟨g,⟨hs,hc⟩,⟨by positivity,by linarith,?_,?_,schwartz_time (hs.toSchwartzMap hc)⟩,?_⟩
  · intro z hz
    change (f z : ℂ) = 0
    apply Complex.ofReal_eq_zero.mpr
    apply f.zero_of_le_dist
    rw [Real.dist_eq]
    change (b-a)/2+a/2 ≤ _
    by_contra! h
    exact hz ⟨by linarith [(abs_lt.mp h).1],by linarith [(abs_lt.mp h).2]⟩
  · intro z
    unfold g
    rw [Complex.norm_real,Real.norm_of_nonneg f.nonneg]
    exact f.le_one
  · intro z hz
    suffices f z = 1 by simp [g,this]
    apply f.one_of_mem_closedBall
    rw [Metric.mem_closedBall,Real.dist_eq,abs_le]
    change -( (b-a)/2+a/4) ≤ _ ∧ _ ≤ (b-a)/2+a/4
    constructor <;> linarith [hz.1,hz.2]

end Holsm
