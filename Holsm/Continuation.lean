module

public import Holsm.Network

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate
open Real

namespace Holsm

def bandwidth (J T C : ℝ) := velocity J*T + C*amplitude J*(98*J) + 2

lemma thermal_pos {J T C r : ℝ} (hj : 0 < J) (hc : 0 < C) (hr : 0 < r) :
    0 < thermalCost J T C r := by
  have := amplitude_pos hj
  unfold thermalCost; positivity

lemma bandwidth_one {J T C : ℝ} (hj : 0 < J) (ht : 0 < T) (hc : 0 < C) :
    1 ≤ bandwidth J T C := by
  have := velocity_pos hj
  have := amplitude_pos hj
  unfold bandwidth
  have hh : 0 < velocity J*T + C*amplitude J*(98*J) := by positivity
  linarith

lemma thermal_growth {J T C r : ℝ} (hj : 0 < J) (hc : 0 < C) (hr : r ∈ Ioc (0:ℝ) 1) :
    thermalCost J T C r * (98*J) ≤ r^3 * exp (bandwidth J T C / r) := by
  let D := C*amplitude J*(98*J)
  have hp := hr.1
  have hd : 0 < D := by have := amplitude_pos hj; unfold D; positivity
  have h₁ : D ≤ exp (D/r) := by
    linarith [Real.add_one_le_exp (D/r),le_div_self hd.le hp hr.2]
  have h₂ : 1 ≤ r * exp (1/r) :=
    (div_le_iff₀' hp).mp (by linarith [Real.add_one_le_exp (1/r)])
  have h₃ : 1 ≤ r^2 * exp (2/r) := by
    rw [show (2:ℝ)/r = 1/r+1/r by ring,exp_add,← sq,← mul_pow]
    exact one_le_pow₀ h₂
  unfold thermalCost bandwidth
  calc
    _ = r * (exp (velocity J*T/r) * D * 1) := by unfold D; rw [mul_div_assoc]; ring
    _ ≤ r * (exp (velocity J*T/r) * exp (D/r) * (r^2*exp (2/r))) := by gcongr
    _ = _ := by rw [add_div,add_div,exp_add,exp_add]; unfold D; ring

namespace BulkNet

variable {N : BulkNet} {U : Ultrafilter ℕ} {p q : N.Modes} {x y : Plane}
  {F : ℝ → ℝ} {T C r : ℝ} {v : N.Vector}

lemma c_bound (hv : ∀ i, ‖v i‖ ≤ 1)
    (hf : timeBound (fun z => (F z:ℂ)) T C 0) (ht : 0 < T) (hc : 0 < C) (hr : 0 < r)
    (i : ℕ) (x y : (N.src i).G) :
    ‖N.coefficient v F r i x y‖ ≤ thermalCost N.J T C r * exp (-8 * sep (N.src i).d x y) := by
  refine (norm_inner_le_norm ..).trans ?_
  refine (mul_le_of_le_one_left (norm_nonneg _) (hv i)).trans ?_
  exact ((localCorr (N.valid i).pos.1 F r (N.src i).probe x y).le_opNorm _).trans
    ((mul_le_of_le_one_right (norm_nonneg _) (hv i)).trans ((N.valid i).corr hf ht hc hr x y))

lemma field_tend (U : Ultrafilter ℕ) (hv : ∀ i, ‖v i‖ ≤ 1)
    (hf : timeBound (fun z => (F z:ℂ)) T C 0) (ht : 0 < T) (hc : 0 < C) (hr : 0 < r)
    (x : Plane) : Tendsto (N.fieldAt v F r x) (U : Filter ℕ) (𝓝 (N.field U v F r x)) := by
  apply ul_tend (M:=thermalCost N.J T C r * (98*N.J))
  exact Eventually.of_forall fun i => by
    rw [Real.norm_eq_abs]
    exact actual_le (N.valid i).micro.grid (thermal_pos N.jpos hc hr).le (c_bound hv hf ht hc hr i) x

lemma field_control (U : Ultrafilter ℕ) (hv : ∀ i, ‖v i‖ ≤ 1)
    (hf : timeBound (fun z => (F z:ℂ)) T C 0) (ht : 0 < T) (hc : 0 < C) :
    LineControl (N.field U v F) (bandwidth N.J T C) := by
  intro r hr p u hu
  let f := fun i => along (N.src i).d (N.coefficient v F r i) p u
  let M := thermalCost N.J T C r * (98*N.J)
  have hm := mul_pos (thermal_pos (T:=T) N.jpos hc hr.1) (mul_pos (by norm_num : 0 < (98:ℝ)) N.jpos)
  have hb (i : ℕ) (z : ℂ) (hz : ‖z‖ ≤ 2) : ‖f i z‖ ≤ M :=
    along_bound (N.valid i).micro.grid (thermal_pos N.jpos hc hr.1).le
      (c_bound hv hf ht hc hr.1 i) p hu hz
  refine ⟨fun z => ul U (fun i => f i z),ul_holo U hm (fun i => along_diff _ _ _ _) hb,?_,?_⟩
  · intro z hz
    have hu' : ∀ᶠ i in (U : Filter ℕ), ‖f i z‖ ≤ M :=
      Eventually.of_forall fun i => hb i z (by linarith)
    exact (le_of_tendsto (ul_tend hu').norm hu').trans (thermal_growth N.jpos hc hr)
  · intro x
    apply ul_const
    exact (Complex.continuous_ofReal.continuousAt.tendsto.comp
      (field_tend U hv hf ht hc hr.1 (p+x • u))).congr'
      (Eventually.of_forall fun i => (along_real ..).symm)

lemma op_tend (hv : ∀ i, ‖v i‖ ≤ 1) (hf : finiteTime (fun z => (F z:ℂ)))
    (hr : 0 < r) (hp : N.ToPoint U p x) :
    Tendsto (fun i => energy (N.op F r p i) (v i)) (U : Filter ℕ) (𝓝 (N.field U v F r x)) := by
  obtain ⟨T,C,ht,hc,hf⟩ := hf
  have hu := field_tend U hv hf ht hc hr x
  obtain ⟨u,hu',hp⟩ := hp
  have hz : Tendsto (fun i => ‖u i-x‖) (U : Filter ℕ) (𝓝 0) := by
    simpa using (hu'.sub_const x).norm
  let D := 2*(thermalCost N.J T C r * (98*N.J))
  have hb : Tendsto (fun i => D*‖u i-x‖) (U : Filter ℕ) (𝓝 0) := by simpa using hz.const_mul D
  have hs : Tendsto (fun i => energy (N.op F r p i) (v i) - N.fieldAt v F r x i)
      (U : Filter ℕ) (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hb
    filter_upwards [hp,hz.eventually (ge_mem_nhds zero_lt_one)] with i hi hh
    rw [Real.norm_eq_abs,res_exact _ _ _ _ _ _ hi]
    exact actual_lip (N.valid i).micro.grid (thermal_pos N.jpos hc hr).le
      (c_bound hv hf ht hc hr i) hh
  simpa using hs.add hu

lemma major_ft : finiteTime (fun z => (maj z:ℂ)) := by
  simpa only [← major_cast] using (show finiteTime (fun z => major z) from major_time)

lemma sample_tend (hz : ∀ i, (N.src i).K (N.omega i) = 0)
    (hf : finiteTime (fun z => (F z:ℂ))) (hr : 0 < r) (hp : N.ToPoint U p x) :
    Tendsto (fun i => sample (N.valid i).pos.1 F r (N.density p i) (N.omega i))
      (U : Filter ℕ) (𝓝 (N.field U N.omega F r x)) := by
  exact (op_tend (v:=N.omega) (fun i => (N.valid i).unit.le) hf hr hp).congr'
    (Eventually.of_forall fun i => signed_zero _ _ _ _ (hz i))

end BulkNet

end Holsm
