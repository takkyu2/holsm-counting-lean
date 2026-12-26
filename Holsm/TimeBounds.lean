module

public import Holsm.Multiplier

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate

namespace Holsm

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
variable {H K A B U : Op E} {f g : ℝ → ℂ} {x y : E} {e d r a b : ℝ}

variable {T C D M N : ℝ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]

lemma timeBound.action (hf : timeBound f T C D)
    (h : IsSelfAdjoint H) (A : Op E) (r : ℝ) (L : Op E →ₗ[ℂ] V)
    (hm : 0 ≤ M) (hn : 0 ≤ N)
    (hM : ∀ t : ℝ, |t| ≤ T → ‖L (evolve (Complex.I • H) A (t/r))‖ ≤ M)
    (hN : ∀ t : ℝ, ‖L (evolve (Complex.I • H) A (t/r))‖ ≤ N) :
    ‖L (mult h f r A)‖ ≤ C*M+D*N := by
  simp only [← mult_osc h A r,mult,map_sum,map_smul] at hM hN ⊢
  exact hf (gapAt h r) (fun k => L (line h k.1 * A * line h k.2)) hm hn hM hN

lemma timeBound.actionLocal (hf : timeBound f T C 0)
    (h : IsSelfAdjoint H) (A : Op E) (r : ℝ) (L : Op E →ₗ[ℂ] V)
    (hm : 0 ≤ M) (hM : ∀ t : ℝ, |t| ≤ T → ‖L (evolve (Complex.I • H) A (t/r))‖ ≤ M) :
    ‖L (mult h f r A)‖ ≤ C*M := by
  simp only [← mult_osc h A r,mult,map_sum,map_smul] at hM ⊢
  exact hf.localOnly (gapAt h r) (fun k => L (line h k.1 * A * line h k.2)) hm hM

lemma fastTime.bound (hf : fastTime f C) (h : IsSelfAdjoint H) (A : Op E) (r : ℝ) :
    ‖mult h f r A‖ ≤ 2*C*‖A‖ := by
  have he (t) : ‖LinearMap.id (R:=ℂ) (evolve (Complex.I • H) A (t/r))‖ ≤ ‖A‖ :=
    (evolve_isometry (iskew h.star_eq) A (t/r)).le
  exact (timeBound.action (hf.2 0 le_rfl) h A r LinearMap.id (norm_nonneg A) (norm_nonneg A)
    (fun t _ => he t) he).trans_eq (by ring)

def commL (B : Op E) : Op E →ₗ[ℂ] Op E where
  toFun A := bracket A B
  map_add' A C := by simp only [bracket,add_mul,mul_add]; abel
  map_smul' c A := by simp [bracket,smul_sub]

lemma timeBound.commutator (hf : timeBound f T C D) (h : IsSelfAdjoint H)
    (A B : Op E) (r : ℝ) (hm : 0 ≤ M)
    (hM : ∀ t : ℝ, |t| ≤ T → ‖bracket (evolve (Complex.I • H) A (t/r)) B‖ ≤ M) :
    ‖bracket (mult h f r A) B‖ ≤ C*M+D*(2*‖A‖*‖B‖) := by
  refine hf.action h A r (commL B) hm (by positivity) hM fun t => (bracket_norm ..).trans_eq ?_
  rw [evolve_isometry (iskew h.star_eq)]

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
variable {J : Op F}

lemma timeBound.pair (hf : timeBound f T C D) (h : IsSelfAdjoint H) (k : IsSelfAdjoint J)
    (A : Op E) (B : Op F) (r : ℝ) (L : Op E →ₗ[ℂ] V) (P : Op F →ₗ[ℂ] V)
    (hm : 0 ≤ M) (hn : 0 ≤ N)
    (hM : ∀ t : ℝ, |t| ≤ T →
      ‖L (evolve (Complex.I • H) A (t/r)) - P (evolve (Complex.I • J) B (t/r))‖ ≤ M)
    (hN : ∀ t : ℝ, ‖L (evolve (Complex.I • H) A (t/r)) -
      P (evolve (Complex.I • J) B (t/r))‖ ≤ N) :
    ‖L (mult h f r A) - P (mult k f r B)‖ ≤ C*M+D*N := by
  let x := Sum.elim (gapAt h r) (gapAt k r)
  let v := Sum.elim (fun i : Idx E × Idx E => L (line h i.1 * A * line h i.2))
    (fun i : Idx F × Idx F => -P (line k i.1 * B * line k i.2))
  have he (g : ℝ → ℂ) : ∑ i, g (x i) • v i = L (mult h g r A) - P (mult k g r B) := by
    rw [Fintype.sum_sum_type]
    simp only [x,v,Sum.elim_inl,Sum.elim_inr,smul_neg,Finset.sum_neg_distrib,
      sub_eq_add_neg,mult,map_sum,map_smul]
  rw [← he]
  apply hf x v hm hn
  · intro t ht
    rw [he (fun z => phase z t),mult_osc,mult_osc]
    exact hM t ht
  · intro t
    rw [he (fun z => phase z t),mult_osc,mult_osc]
    exact hN t

end Holsm
