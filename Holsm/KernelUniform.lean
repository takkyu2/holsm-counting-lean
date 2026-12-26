module

public import Holsm.TimeContraction
public import Holsm.PatchRow

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate

namespace Holsm

namespace Ward

variable {s : Source} {A : s.G → Op s.E} {J T C r R : ℝ} {F : ℝ → ℝ}

lemma kernel_convergence (m : LocalDynamics s J A) (r R : ℝ) :
    Tendsto (fun n => m.localValue (approxKernel n) r R 0)
      atTop (𝓝 (m.localValue kernel r R 0)) := by
  have hc (i j : s.G) :
      Tendsto (fun n => m.finiteCoeff (approxKernel n) r R i j) atTop
        (𝓝 (m.finiteCoeff kernel r R i j)) := by
    unfold LocalDynamics.finiteCoeff
    by_cases h : sep s.d i j ≤ R
    · simp only [ite_eq_left h]
      let e := m.fragment j R
      have hx : Tendsto (fun n => mult e (fun z => (approxKernel n z:ℂ)) r (A j))
          atTop (𝓝 (mult e (fun z => (kernel z:ℂ)) r (A j))) := by
        unfold mult
        refine tendsto_finsetSum _ fun k _ => ?_
        exact (Complex.continuous_ofReal.continuousAt.tendsto.comp
          (approx_tendsto (gapAt e r k))).smul tendsto_const_nhds
      have hu : Continuous (fun X : Op s.E => ⟪s.Ω,((r:ℂ) • bracket (star (A i)) X) s.Ω⟫_ℂ) := by
        unfold bracket; fun_prop
      exact (hu.tendsto _).comp hx
    · simp only [ite_eq_right h]
      exact tendsto_const_nhds
  unfold LocalDynamics.localValue actual waves
  apply Complex.continuous_re.continuousAt.tendsto.comp
  refine tendsto_const_nhds.mul (tendsto_finsetSum _ fun i _ =>
    tendsto_finsetSum _ fun j _ => ?_)
  exact tendsto_const_nhds.mul (hc i j)

lemma summable_light (J T C r : ℝ) :
    Summable (fun n : ℕ => lightMass J (T+n) (C*(15/16)^n) r) := by
  let M := 1 + reach J T r
  let a := rate (J^2) 8 / r
  let d := r*(C*(2*(J^2)^2))
  have hs (k : ℕ) : Summable (fun n : ℕ => (n:ℝ)^k*(15/16:ℝ)^n) :=
    summable_pow_mul_geometric_of_norm_lt_one _ (by norm_num)
  refine ((((hs 0).mul_left (d*(J*M^2+98*J))).add
    ((hs 1).mul_left (d*J*2*M*a))).add ((hs 2).mul_left (d*J*a^2))).congr ?_
  intro n
  simp only [lightMass,totalLight,M,reach,a,d,div_eq_mul_inv]
  ring

lemma tail_bound {f : ℕ → ℝ} (h : Summable f) (hn : ∀ i, 0 ≤ f i)
    {y : ℕ → ℝ} {z : ℝ} (hy : Tendsto y atTop (𝓝 z))
    (hd : ∀ n, |y (n+1)-y n| ≤ f n) (n : ℕ) :
    |y n-z| ≤ ∑' k, f (k+n) := by
  have hi : Tendsto (fun k : ℕ => k+n) atTop atTop :=
    tendsto_atTop_mono (fun k => Nat.le_add_right k n) tendsto_id
  have hl : Tendsto (fun k => |y n-y (k+n)|) atTop (𝓝 |y n-z|) :=
    (tendsto_const_nhds.sub (hy.comp hi)).abs
  have hf : Summable (fun k => f (k+n)) := h.comp_injective (i:=fun k => k+n) (fun _ _ h => Nat.add_right_cancel h)
  apply le_of_tendsto hl
  filter_upwards with k
  rw [abs_sub_comm,← show ∑ i ∈ Finset.range k, (y (i+1+n)-y (i+n)) = y (k+n)-y n by
    simpa [add_right_comm _ 1 n] using Finset.sum_range_sub (fun i => y (i+n)) k]
  refine (Finset.abs_sum_le_sum_abs ..).trans ((Finset.sum_le_sum ?_).trans
    (hf.sum_le_tsum _ (fun i _ => hn (i+n))))
  intro i _
  rw [add_right_comm _ 1 n]
  exact hd _

theorem kernel_uniform (hj : 0 < J) (hr : 0 < r) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ {s : Source} {A : s.G → Op s.E} (m : LocalDynamics s J A),
      (∀ i, star (A i) = A i) → ∀ R : ℝ,
      |m.localValue (approxKernel n) r R 0 - m.localValue kernel r R 0| ≤ ε := by
  obtain ⟨T,C,ht,hc,h⟩ := increment_time
  let f (n : ℕ) := lightMass J (T+n) (C*(15/16)^n) r
  have hn (n) : 0 ≤ f n := by
    have := reach_pos hj (show 0 < T + (n:ℕ) by positivity) hr
    unfold f lightMass totalLight; positivity
  filter_upwards [(tendsto_sum_nat_add f).eventually (ge_mem_nhds he)] with n hh
  intro s A m ha R
  refine (tail_bound (summable_light ..) hn (kernel_convergence m r R) ?_ n).trans hh
  intro k
  rw [← local_sub]
  exact light_mass m ha (by positivity) (by positivity) hr (h k) R

end Ward

end Holsm
