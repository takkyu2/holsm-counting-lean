module

public import Holsm.LocalLimit
public import Holsm.Canonical

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate

namespace Holsm

variable {ι : Type} [Fintype ι] {ρ : ι → Plane} {J : ℝ}
variable {S : ℕ → Source} {A : ∀ i, ι → (S i).G → Op (S i).E}

def readingsAt (m : ∀ i, Observation (S i) (A i) J) (ha : (Fintype.card ι:ℝ) ≤ J)
    (ρ : ι → Plane) : LocalTests :=
  fun n R r q i => ((m i).dynamics ha q ρ).localValue (approxKernel n) r R q

lemma Observation.cold (m : ∀ i, Observation (S i) (A i) J) (h : nearGround S) :
    Tendsto (fun i => energy (S i).K (S i).Ω) atTop (𝓝 0) := by
  refine squeeze_zero (fun i => (m i).pos.2 _) (fun i => ?_) h
  refine (le_abs_self _).trans ((Complex.abs_re_le_norm _).trans ((norm_inner_le_norm ..).trans ?_))
  rw [(m i).unit,one_mul]

theorem compatible_readings (m : ∀ i, Observation (S i) (A i) J)
    (ha : (Fintype.card ι:ℝ) ≤ J) (ρ : ι → Plane)
    (l : Tendsto (fun i => side (S i).G) atTop atTop)
    (g : Tendsto (fun i => breadth (S i).d) atTop atTop)
    (h : nearGround S) :
    compatible S (measured m ρ) (readingsAt m ha ρ) := by
  intro r hr q ε he n
  let v := fun i => (m i).dynamics ha q ρ
  filter_upwards [LocalDynamics.static_approx v l g (Observation.cold m h) hr (approx_time n) q he]
    with R hR
  filter_upwards [hR] with δ hd
  filter_upwards [hd] with i hi
  let P := mesh (S i).d q δ
  let Y p := four p (cell (S i) q ρ (A i))
  let Z p := response (m i).pos.1 r (Y p) (S i).Ω
  have ht : (1-(15/16:ℝ)^n)*(∑ p ∈ P, Z p) ≤ (v i).bins (approxKernel n) r q δ := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun _ _ => (approx_response (m i).pos hr n _ _).1
  have hu : (v i).bins (approxKernel n) r q δ ≤ ∑ p ∈ P, Z p :=
    Finset.sum_le_sum fun _ _ => (approx_response (m i).pos hr n _ _).2
  have hh := abs_le.mp ((normalize_average hi.1).mp hi.2)
  have hp : 0 < (P.card:ℝ) := hi.1
  have hw (p) : measured m ρ r q i p = Z p := by simp only [measured,Z,Y,cell_four]
  simp only [hw,← mul_div_assoc]
  change (1-(15/16:ℝ)^n)*(∑ p ∈ P, Z p)/P.card - ε ≤ (v i).localValue (approxKernel n) r R q ∧
    (v i).localValue (approxKernel n) r R q ≤ (∑ p ∈ P, Z p)/P.card + ε ∧ 0 < (P.card:ℝ)
  exact ⟨by linarith only [hh.2,div_le_div_of_nonneg_right ht hp.le],
    by linarith only [hh.1,div_le_div_of_nonneg_right hu hp.le],hp⟩

/-- An agreement of local states: for each fixed finite observable,
the two sequences of expectations differ by o(1). -/
def agreement (X Y : LocalTests) : Prop :=
  ∀ n R r q, Tendsto (fun i => X n R r q i - Y n R r q i) atTop (𝓝 0)

lemma localBM.congr {X Y : LocalTests} (a : localBM X) (h : agreement X Y) : localBM Y := by
  obtain ⟨F,hf,hk⟩ := a
  refine ⟨F,?_,hk⟩
  filter_upwards [hf] with r hr
  intro v hv ε he
  filter_upwards [hr v hv (ε/2) (by positivity),self_mem_nhdsWithin] with t ht ht'
  change 0 < t at ht'
  filter_upwards [ht] with n hn
  filter_upwards [hn] with R hR
  have hh := (h n R r (t • v)).abs
  rw [abs_zero] at hh
  filter_upwards [hR,hh.eventually (ge_mem_nhds (show 0 < ε/2*t^2 by positivity))] with i hi hi'
  rw [abs_sub_comm] at hi'
  exact (abs_sub_le _ _ _).trans ((add_le_add hi' hi).trans_eq (by ring))

variable {T : ∀ i, (S i).G → Op (S i).E} {k₀ : ∀ i, AddChar (S i).G ℂ}

/-- Open-shell multiplicity from the local limiting state. No finite-system optical
convergence is needed in this statement. -/
theorem local_shell (m : ∀ i, Canonical (S i) (A i) J (T i) (k₀ i))
    (l : Tendsto (fun i => side (S i).G) atTop atTop)
    (g : Tendsto (fun i => breadth (S i).d) atTop atTop)
    {ε : ℕ → ℝ} (hu : Tendsto ε atTop (𝓝 0))
    (he : ∀ i, (S i).Ω ∈ levels (S i).K (Icc 0 (ε i)))
    (ha : (Fintype.card ι:ℝ) ≤ J)
    {X : LocalTests} (hx : agreement X (readingsAt (fun i => (m i).obs) ha ρ)) (hb : localBM X) :
    ∃ c > 0, ∀ E > 0, ∀ δ ∈ Ioo (0:ℝ) (1/2), ∀ b > (0:ℝ),
    ∀ᶠ i in atTop, ∀ k : AddChar (S i).G ℂ, (k - k₀ i) ∈ mesh (S i).d 0 (c*E) →
      vol (S i).G ^ b ≤
        (countAt (S i).K (T i) k (Ioo ((1-δ)*E) ((1+δ)*E)) : ℝ) := by
  have hh := compatible_readings (fun i => (m i).obs) ha ρ l g (quasi_ground m hu he)
  exact canonical_shell m l g hu he (hh.bm.mp (hb.congr hx))

end Holsm
