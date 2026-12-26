module

public import Holsm.Packet

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate
open FourierTransform

namespace Holsm

lemma inv_schwartz (f : SchwartzMap ℝ ℂ) (x : ℝ) :
    ∫ t : ℝ, phase x (2*Real.pi*t) * (𝓕 f) t = f x := by
  have he := congrArg (fun g : SchwartzMap ℝ ℂ => g x) (FourierPair.fourierInv_fourier_eq (F:=SchwartzMap ℝ ℂ) f)
  change (⇑(𝓕⁻ (𝓕 f : SchwartzMap ℝ ℂ) : SchwartzMap ℝ ℂ)) x = f x at he
  rw [SchwartzMap.fourierInv_coe,Real.fourierInv_eq'] at he
  refine Eq.trans (integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)) he
  simp only [Real.inner_apply,smul_eq_mul,phase,show x * (2 * Real.pi * t) = 2 * Real.pi * (t*x) by ring]

lemma schwartz_time (f : SchwartzMap ℝ ℂ) : ∃ C, fastTime f C := by
  let g := 𝓕 f
  let b := (1+2*Real.pi)^16
  have hb : 0 < b := by unfold b; positivity
  let G (t : ℝ) := b*(‖g t‖ + ‖t‖^16 * ‖g t‖)
  have hi : Integrable G volume :=
    ((g.integrable (μ:=volume)).norm.add (g.integrable_pow_mul volume 16)).const_mul b
  have hg (t : ℝ) : (1+|2*Real.pi*t|)^16*‖g t‖ ≤ G t := by
    rw [abs_mul,abs_of_pos (show 0 < 2*Real.pi by positivity),← Real.norm_eq_abs]
    have hl : 1+2*Real.pi*‖t‖ ≤ (1+2*Real.pi)*max 1 ‖t‖ := by
      nlinarith [le_max_left (1:ℝ) ‖t‖,mul_le_mul_of_nonneg_left (le_max_right (1:ℝ) ‖t‖)
        Real.pi_pos.le]
    refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hl 16)
      (norm_nonneg _)).trans ?_
    rw [mul_pow,mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hb.le
    rcases le_total 1 ‖t‖ with h|h
    · rw [max_eq_right h]; exact le_add_of_nonneg_left (norm_nonneg _)
    · rw [max_eq_left h,one_pow,one_mul]; exact le_add_of_nonneg_right (by positivity)
  have hp : 0 ≤ ∫ t, G t := integral_nonneg fun t => by unfold G; positivity
  refine ⟨(∫ t, G t)+1,by positivity,?_⟩
  intro T ht V _ _ _ ι _ x v M N hm hn hM hN
  let F (i : ι) (t : ℝ) := (phase (x i) (2*Real.pi*t) * g t) • v i
  have hi' (i : ι) : Integrable (F i) volume := by
    refine (g.integrable.norm.mul_const ‖v i‖).mono' (by unfold F phase; fun_prop) ?_
    exact Filter.Eventually.of_forall fun t => by simp [F,norm_smul,phase_norm]
  have he : ∑ i, f (x i) • v i = ∫ t : ℝ, ∑ i, F i t := by
    rw [integral_finsetSum _ fun i _ => hi' i]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← inv_schwartz f (x i)]
    exact (integral_smul_const _ _).symm
  rw [he]
  have hb' (t : ℝ) : ‖∑ i, F i t‖ ≤ G t * (M + N/(1+T)^16) := by
    simp only [F,mul_comm _ (g _),mul_smul,← Finset.smul_sum,norm_smul]
    have hG : 0 ≤ G t := by unfold G; positivity
    by_cases h : |2*Real.pi*t| ≤ T
    · have hl : ‖g t‖ ≤ G t :=
        (le_mul_of_one_le_left (norm_nonneg _)
          (one_le_pow₀ (by linarith [abs_nonneg (2*Real.pi*t)] : 1 ≤ 1+|2*Real.pi*t|))).trans (hg t)
      exact mul_le_mul hl ((hM _ h).trans (le_add_of_nonneg_right (by positivity)))
        (norm_nonneg _) hG
    · have hl : ‖g t‖ ≤ G t / (1+T)^16 := by
        rw [le_div_iff₀ (by positivity),mul_comm]
        refine le_trans ?_ (hg t)
        gcongr
        exact (not_le.mp h).le
      exact (mul_le_mul hl (hN _) (norm_nonneg _) (by positivity)).trans (by
        rw [mul_add,div_mul_eq_mul_div,mul_div_assoc]
        exact le_add_of_nonneg_left (mul_nonneg hG hm))
  refine (norm_integral_le_of_norm_le (hi.mul_const (M+N/(1+T)^16))
    (Filter.Eventually.of_forall hb')).trans ?_
  rw [integral_mul_const,mul_add,mul_div_assoc',div_mul_eq_mul_div]
  gcongr <;> linarith

def WindowFn (g : ℝ → ℂ) (a b : ℝ) : Prop :=
  0 < a ∧ a ≤ b ∧ (∀ z, z ∉ Icc a b → g z = 0) ∧ (∀ z, ‖g z‖ ≤ 1) ∧
  (∃ C, fastTime g C)

lemma window_exists {a b : ℝ} (ha : 0 < a) (hb : a ≤ b) :
    ∃ g, WindowFn g (a/2) (2*b) ∧ ∀ z ∈ Icc a b, g z = 1 := by
  let f : ContDiffBump ((a+b)/2) := ⟨(b-a)/2+a/4,(b-a)/2+a/2,by linarith,by linarith⟩
  let g (z : ℝ) := (f z : ℂ)
  have hc : ContDiff ℝ (↑(⊤ : ℕ∞)) g := Complex.ofRealCLM.contDiff.comp f.contDiff
  have hs : HasCompactSupport g :=
    f.hasCompactSupport.comp_left (g:=Complex.ofReal) (by simp)
  refine ⟨g,⟨by positivity,by linarith,?_,?_,schwartz_time (hs.toSchwartzMap hc)⟩,?_⟩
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
