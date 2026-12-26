module

public import Holsm.Definitions

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate

namespace Holsm

lemma phase_norm (x t : ℝ) : ‖phase x t‖ = 1 := Complex.norm_exp_ofReal_mul_I _

lemma phase_add (x t u : ℝ) : phase x (t+u) = phase x t * phase x u := by
  simp [phase,mul_add,add_mul,Complex.exp_add]

lemma phase_zero (x : ℝ) : phase x 0 = 1 := by simp [phase]

lemma phase_neg (x t : ℝ) : phase x (-t) = conj (phase x t) := by
  simp [phase,← Complex.exp_conj]

/-- A multiplier estimate tested on arbitrary finite vector-valued exponential sums.
D controls times outside the indicated interval. -/
def timeBound (f : ℝ → ℂ) (T C D : ℝ) : Prop :=
  ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]
    {ι : Type} [Fintype ι] (x : ι → ℝ) (v : ι → V) {M N : ℝ},
    0 ≤ M → 0 ≤ N →
    (∀ t : ℝ, |t| ≤ T → ‖∑ i, phase (x i) t • v i‖ ≤ M) →
    (∀ t : ℝ, ‖∑ i, phase (x i) t • v i‖ ≤ N) →
    ‖∑ i, f (x i) • v i‖ ≤ C*M+D*N

def finiteTime (f : ℝ → ℂ) : Prop := ∃ T C : ℝ, 0 < T ∧ 0 < C ∧ timeBound f T C 0

def fastTime (f : ℝ → ℂ) (C : ℝ) : Prop :=
  0 < C ∧ ∀ T : ℝ, 0 ≤ T → timeBound f T C (C/(1+T)^16)

variable {f g : ℝ → ℂ} {T C D : ℝ}

lemma timeBound.mono (hf : timeBound f T C D) {u c d : ℝ}
    (ht : T ≤ u) (hc : C ≤ c) (hd : D ≤ d) : timeBound f u c d := by
  intro V _ _ _ ι _ x v M N hm hn hM hN
  exact (hf x v hm hn (fun t h => hM _ (h.trans ht)) hN).trans
    (add_le_add (mul_le_mul_of_nonneg_right hc hm) (mul_le_mul_of_nonneg_right hd hn))

lemma timeBound.localOnly (hf : timeBound f T C 0)
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]
    {ι : Type} [Fintype ι] (x : ι → ℝ) (v : ι → V) {M : ℝ}
    (hm : 0 ≤ M) (hM : ∀ t : ℝ, |t| ≤ T → ‖∑ i, phase (x i) t • v i‖ ≤ M) :
    ‖∑ i, f (x i) • v i‖ ≤ C*M := by
  have hN (t : ℝ) : ‖∑ i, phase (x i) t • v i‖ ≤ ∑ i, ‖v i‖ := by
    refine (norm_sum_le ..).trans ?_
    simp only [norm_smul,phase_norm,one_mul,le_refl]
  simpa using hf x v (N:=∑ i, ‖v i‖) hm (by positivity) hM hN

lemma finiteTime.add (hf : finiteTime f) (hg : finiteTime g) :
    finiteTime (fun x => f x + g x) := by
  obtain ⟨T,C,ht,hc,hf⟩ := hf
  obtain ⟨U,D,hu,hd,hg⟩ := hg
  refine ⟨T+U,C+D,by positivity,by positivity,?_⟩
  intro V _ _ _ ι _ x v M N hm hn hM hN
  simp only [add_smul,Finset.sum_add_distrib,zero_mul,add_zero,add_mul]
  exact (norm_add_le ..).trans (add_le_add
    (hf.localOnly x v hm fun t h => hM _ (by linarith))
    (hg.localOnly x v hm fun t h => hM _ (by linarith)))

lemma finiteTime.mul (hf : finiteTime f) (hg : finiteTime g) :
    finiteTime (fun x => f x * g x) := by
  obtain ⟨T,C,ht,hc,hf⟩ := hf
  obtain ⟨U,D,hu,hd,hg⟩ := hg
  refine ⟨T+U,C*D,by positivity,by positivity,?_⟩
  intro V _ _ _ ι _ x v M N hm hn hM hN
  simp only [mul_smul,zero_mul,add_zero,mul_assoc]
  apply hf.localOnly x (fun i => g (x i) • v i) (by positivity)
  intro t h
  simp_rw [smul_comm _ (g _)]
  apply hg.localOnly x (fun i => phase (x i) t • v i) hm
  intro u h'
  simp only [← mul_smul,← phase_add]
  exact hM _ ((abs_add_le ..).trans (by linarith))

lemma finiteTime.osc (u : ℝ) : finiteTime (fun x => phase x u) := by
  refine ⟨|u|+1,1,by positivity,by norm_num,?_⟩
  intro V _ _ _ ι _ x v M N hm hn hM hN
  simpa using hM u (by linarith)

lemma finiteTime.scale (hf : finiteTime f) (z : ℂ) :
    finiteTime (fun x => z * f x) := by
  obtain ⟨T,C,ht,hc,hf⟩ := hf
  refine ⟨T,(‖z‖+1)*C,ht,by positivity,?_⟩
  intro V _ _ _ ι _ x v M N hm hn hM hN
  simp only [mul_smul,← Finset.smul_sum,norm_smul,zero_mul,add_zero,mul_assoc]
  exact mul_le_mul (by linarith) (hf.localOnly x v hm (fun t h => hM _ h))
    (norm_nonneg _) (by positivity)

lemma finiteTime.const (z : ℂ) : finiteTime (fun _ => z) := by
  simpa only [phase_zero,mul_one] using (finiteTime.osc 0).scale z

lemma finiteTime.sub (hf : finiteTime f) (hg : finiteTime g) :
    finiteTime (fun x => f x - g x) := by
  simpa [sub_eq_add_neg] using hf.add (hg.scale (-1))

lemma finiteTime.pow (hf : finiteTime f) (m : ℕ) :
    finiteTime (fun x => f x ^ m) := by
  induction m with
  | zero => simp only [pow_zero]; exact finiteTime.const 1
  | succ m ih => simp only [pow_succ]; exact ih.mul hf

lemma finiteTime.flip (hf : finiteTime f) : finiteTime (fun x => f (-x)) := by
  obtain ⟨T,C,ht,hc,hf⟩ := hf
  refine ⟨T,C,ht,hc,?_⟩
  intro V _ _ _ ι _ x v M N hm hn hM hN
  rw [zero_mul,add_zero]
  apply hf.localOnly (fun i => -x i) v hm
  intro t h
  simpa only [phase,neg_mul,mul_neg] using hM (-t) (by simpa using h)

end Holsm
