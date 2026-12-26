module

public import Holsm.KernelUniform

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate

namespace Holsm

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
variable {H K : Op E} {r c : ℝ}

/-- Subtracting a scalar bottom changes neither frequency differences
nor the multiplier, even when the two eigenbases are chosen independently. -/
lemma mult_shift (h : IsSelfAdjoint H) (k : IsSelfAdjoint K)
    (he : K = H + (c:ℂ) • 1) (f : ℝ → ℂ) (r : ℝ) (A : Op E) :
    mult h f r A = mult k f r A := by
  have hk (i) : K (basisH h i) = ((ev h i + c : ℝ):ℂ) • basisH h i := by
    rw [he,add_apply,smul_apply,apply_basis,
      Complex.ofReal_add,add_smul]
    rfl
  refine mult_ext h fun i j => ?_
  rw [mult_elem h f r A (apply_basis h j) (apply_basis h i),
    mult_elem k f r A (hk j) (hk i),add_sub_add_right_eq_sub]

lemma sample_kernel (h : IsSelfAdjoint H) (hr : 0 < r) (A : Op E) (x : E) :
    sample h kernel r A x = response h r A x := by
  have odd (z : ℝ) : kernel (-z) = -kernel z := by simp [kernel,neg_div]
  have he (z : ℝ) : r*kernel (z/r) = z/(1+(z/r)^2) := by
    rw [kernel,← mul_div_assoc,mul_div_cancel₀ _ hr.ne']
  simp only [sample,response,odd,spect_neg,sub_neg_eq_add,mul_add,← spect_mul,he]

namespace LocalDynamics
variable {s : Source} {A : s.G → Op s.E} {J : ℝ}

lemma full (m : LocalDynamics s J A) (hs : ∃ c : ℝ, s.K = bulk s.h + (c:ℂ) • 1)
    (f : ℝ → ℝ) (r : ℝ) :
    m.localValue f r ‖s.d‖ 0 = actual s.d (m.exactCoeff f r) 0 := by
  obtain ⟨a,ha⟩ := hs
  have hu (i j) : sep s.d i j ≤ ‖s.d‖ := norm_le_pi_norm _ _
  have hv (j) : fragmentH s j ‖s.d‖ = bulk s.h := by
    rw [fragmentH]
    congr 1
    funext i
    simp [confined,patch_iff,hu]
  have he (j) := mult_shift (m.fragment j ‖s.d‖) m.pos.1
    (show s.K = fragmentH s j ‖s.d‖ + (a:ℂ) • 1 by rw [hv,ha]) (fun z => (f z:ℂ)) r (A j)
  unfold localValue
  congr 1
  funext i j
  rw [finiteCoeff,ite_eq_left (hu i j),exactCoeff,localCorr,localCorr,he]

lemma whole_ground (m : LocalDynamics s J A) (hx : s.K s.Ω = 0) (hr : 0 < r) :
    actual s.d (m.exactCoeff kernel r) 0 = response m.pos.1 r (four 0 A) s.Ω := by
  rw [← sample_kernel _ hr,← signed_zero _ _ _ _ hx,energy,corr_eval]
  simp [actual,waves,wave,pairing,exactCoeff]

/-- Uniform replacement of the global zero-mode commutator by a spatial
patch. Both end errors use the same norm-convergent multiplier series. -/
theorem localized (hj : 0 < J) (hr : 0 < r) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ R : ℝ in atTop, ∀ {s : Source} {A : s.G → Op s.E} (m : LocalDynamics s J A),
      (∃ c : ℝ, s.K = bulk s.h + (c:ℂ) • 1) → (∀ i, star (A i) = A i) →
      R*J ≤ side s.G →
      |actual s.d (m.exactCoeff kernel r) 0 - m.localValue kernel r R 0| ≤ ε := by
  have hp : 0 < ε/3 := by positivity
  obtain ⟨n,hn⟩ := (Ward.kernel_uniform hj hr hp).exists
  obtain ⟨T,C,ht,hc,hf⟩ := approx_time n
  have hlim : Tendsto (fun R : ℝ => totalScale J T C r * Real.exp (-4*R)) atTop (𝓝 0) := by
    have hb : Tendsto (fun R : ℝ => -4*R) atTop atBot :=
      tendsto_id.const_mul_atTop_of_neg (by norm_num)
    simpa using (Real.tendsto_exp_atBot.comp hb).const_mul (totalScale J T C r)
  filter_upwards [eventually_ge_atTop 0,hlim.eventually (ge_mem_nhds hp)] with R hR hR'
  intro s A m hs ha hl
  have hw : R ≤ s.width J := (le_div_iff₀ hj).mpr (hl.trans (le_max_left ..))
  have hz := hn m ha ‖s.d‖
  rw [m.full hs,m.full hs,abs_sub_comm] at hz
  have hf' := (m.value_error ht hc hr hf ⟨hR,hw⟩ 0).trans hR'
  exact (abs_sub_le _ _ _).trans ((add_le_add hz
    ((abs_sub_le _ _ _).trans (add_le_add hf' (hn m ha R)))).trans_eq (by ring))

end LocalDynamics

end Holsm
