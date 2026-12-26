module

public import Holsm.Cross

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate

namespace Holsm

namespace BulkNet

variable {N : BulkNet} {U : Ultrafilter ℕ} {p q : N.Modes} {x y : Plane}
  {F : ℝ → ℝ} {T C r : ℝ} {v : N.Vector}

lemma signal_fourth (N : BulkNet) (hU : (U : Filter ℕ) ≤ atTop)
    (hr : r ∈ Ioc (0:ℝ) 1) :
    ∃ B : ℝ, 0 < B ∧ ∀ p q : Plane, N.signal U r (p+q) ≤
      2*(N.signal U r p + N.signal U r q) + B * ‖p‖^2 * ‖q‖^2 := by
  obtain ⟨T,C,ht,hc,hf⟩ := major_ft
  have hv := (N.cold_omega hU).bound
  let M := thermalCost N.J T C r
  have hm : 0 < M := thermal_pos N.jpos hc hr.1
  have hj := N.jpos
  refine ⟨8*M*(98*N.J),by positivity,?_⟩
  intro p q
  have h (x : Plane) := field_tend (N:=N) (v:=N.omega) (F:=maj) U hv hf ht hc hr.1 x
  have hu : Tendsto (fun i => fourth (actual (N.src i).d (N.coefficient N.omega maj r i)) p q)
      (U : Filter ℕ) (𝓝 (fourth (N.signal U r) p q)) :=
    (((((h (p+q)).add (h (-(p+q)))).add (h (p-q))).add (h (-(p-q)))).sub
      (((((h p).add (h (-p))).add (h q)).add (h (-q))).const_mul 2)).add ((h 0).const_mul 4)
  have hb := le_of_tendsto hu (Eventually.of_forall fun i =>
    fourth_bound (N.valid i).micro.grid hm.le (c_bound hv hf ht hc hr.1 i) p q)
  have hn : 0 ≤ N.signal U r (p-q) := (N.cold_omega hU).nonneg hU hr.1 _
  simp only [fourth,N.signal_even hU hr.1,N.signal_zero hU hr] at hb
  linear_combination hb/2 + hn

lemma along_small {f : Plane → ℝ} {p : Plane} {D : ℝ} (hd : 0 ≤ D)
    (hz : f 0 = 0) (he : ∀ q, f (-q) = f q)
    (hb : ∀ᶠ t : ℝ in 𝓝[>] 0, f (t • p) ≤ D*t^2) {a : ℝ} (ha : |a| ≤ 1) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, f ((t*a) • p) ≤ D*t^2 := by
  by_cases h : a = 0
  · simp only [h,mul_zero,zero_smul,hz]
    exact Eventually.of_forall fun t => by positivity
  have ht : Tendsto (fun t : ℝ => t*|a|) (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    have hh : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    refine ⟨by simpa using hh.mul_const |a|,?_⟩
    filter_upwards [self_mem_nhdsWithin] with t ht'
    exact mul_pos ht' (abs_pos.mpr h)
  filter_upwards [ht.eventually hb] with t ht'
  have hg : f ((t*a) • p) = f ((t*|a|) • p) := by
    rcases le_total 0 a with ha'|ha'
    · rw [abs_of_nonneg ha']
    rw [abs_of_nonpos ha',mul_neg,neg_smul,he]
  rw [hg]
  refine ht'.trans (mul_le_mul_of_nonneg_left ?_ hd)
  rw [mul_pow]
  exact mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ (abs_nonneg _) ha)

lemma all_dirs (N : BulkNet) (hU : (U : Filter ℕ) ≤ atTop)
    (hr : r ∈ Ioc (0:ℝ) 1) (x : Plane) (hx : ‖x‖ ≤ 1) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, N.signal U r (t • x) ≤ 17*N.J*r*t^2 := by
  obtain ⟨B,hB,h⟩ := N.signal_fourth hU hr
  have hj := N.jpos
  have hr' := hr.1
  have hu : Tendsto (fun t : ℝ => B*t^2) (𝓝[>] 0) (𝓝 0) := by
    simpa [Pi.mul_def,Pi.pow_def] using (tendsto_nhdsWithin_of_tendsto_nhds (s:=Ioi (0:ℝ))
      ((continuous_const (y:=B)).mul (continuous_id.pow 2) |>.tendsto 0))
  have he (p : Plane) (hp : p = axis ∨ p = north) {a : ℝ} (ha : |a| ≤ 1) :
      ∀ᶠ t : ℝ in 𝓝[>] 0, N.signal U r ((t*a) • p) ≤ 4*N.J*r*t^2 :=
    along_small (by positivity) (N.signal_zero hU hr) (N.signal_even hU hr.1)
      ((axis_bound hU hr hp).mono fun _ hi => hi.1) ha
  rw [Prod.norm_def,max_le_iff,Real.norm_eq_abs,Real.norm_eq_abs] at hx
  filter_upwards [he axis (.inl rfl) hx.1,he north (.inr rfl) hx.2,
    hu.eventually (ge_mem_nhds (mul_pos hj hr'))] with t hp hq ht
  have hn (a : ℝ) (ha : |a| ≤ 1) (p : Plane) (h : ‖p‖ = 1) :
      ‖(t*a) • p‖^2 ≤ t^2 := by
    rw [norm_smul,h,mul_one,Real.norm_eq_abs,sq_abs,mul_pow]
    exact mul_le_of_le_one_right (sq_nonneg _) (by
      rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) ha)
  rw [show t • x = (t*x.1) • axis + (t*x.2) • north by ext <;> simp [axis,north]]
  refine (h _ _).trans ?_
  have h1 := hn _ hx.1 _ norm_axis
  have h2 := hn _ hx.2 _ norm_north
  have hz := mul_le_mul (mul_le_mul_of_nonneg_left h1 hB.le) h2 (sq_nonneg _) (by positivity)
  linear_combination 2*hp + 2*hq + hz + t^2*ht

end BulkNet

end Holsm
