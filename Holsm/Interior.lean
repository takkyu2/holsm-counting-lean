module

public import Holsm.Stiffness

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate

namespace Holsm

namespace Source

open Classical in
def core (s : Source) (R : ℝ) :=
  Finset.univ.filter fun x => ∀ y, sep s.d x y ≤ R → y ∈ s.inside

open Classical in
def edge (s : Source) (R : ℝ) :=
  Finset.univ.filter fun x => (∃ y ∈ s.inside, sep s.d x y ≤ R) ∧ x ∉ s.core R

variable {s : Source} {R J r : ℝ} {x : s.G}

lemma core_iff : x ∈ s.core R ↔ ∀ y, sep s.d x y ≤ R → y ∈ s.inside := by simp [core]
lemma edge_iff : x ∈ s.edge R ↔ (∃ y ∈ s.inside, sep s.d x y ≤ R) ∧ x ∉ s.core R := by
  simp [edge]

lemma core_identity (m : Realized s J) (hr : 0 < r) (hR : 1/r ≤ R) (hx : x ∈ s.core R) :
    bundle s.d r s.probe x = bundle s.d r s.n x := by
  classical
  unfold bundle collect
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : sep s.d x i ≤ R
  · simp [probe,core_iff.mp hx i hi]
  have he : 1/r < ‖s.d (i-x)‖ := by
    change 1/r < sep s.d i x
    rw [m.micro.grid.sep_symm]
    exact hR.trans_lt (lt_of_not_ge hi)
  rw [envelope_support m.micro.grid hr he,Complex.ofReal_zero,zero_smul,zero_smul]

lemma outside_zero (m : Realized s J) (hr : 0 < r) (hR : 1/r ≤ R)
    (hx : x ∉ s.core R) (hy : x ∉ s.edge R) : bundle s.d r s.probe x = 0 := by
  classical
  unfold bundle collect
  refine Finset.sum_eq_zero fun i _ => ?_
  by_cases hi : i ∈ s.inside
  · have he : 1/r < ‖s.d (i-x)‖ := by
      change 1/r < sep s.d i x
      rw [m.micro.grid.sep_symm]
      exact hR.trans_lt (lt_of_not_ge fun ht => hy (edge_iff.mpr ⟨⟨i,hi,ht⟩,hx⟩))
    rw [envelope_support m.micro.grid hr he,Complex.ofReal_zero,zero_smul]
  simp [probe,hi]

end Source

namespace BulkNet

variable {N : BulkNet} {U : Ultrafilter ℕ} {p q : N.Modes} {x y : Plane}
  {F : ℝ → ℝ} {T C r : ℝ} {v : N.Vector}
variable {J K γ c ρ : ℝ}

/-- Følner condition for the observation region, measured relative to
the auxiliary volume. It is automatic for a torus sampled everywhere. -/
def Interior (N : BulkNet) : Prop :=
  ∀ R > (0:ℝ), Tendsto (fun i => ((N.src i).edge R).card / vol (N.src i).G) atTop (𝓝 0)

def insideLoad (N : BulkNet) (r : ℝ) (g : ℝ → ℂ) (R : ℝ) (i : ℕ) :=
  ∑ x ∈ (N.src i).core R,
    ‖readMap (N.valid i).pos.1 r g (jetMap (N.valid i).pos.1 r (N.probes r i x (N.omega i)))‖^2

lemma load_waste (N : BulkNet) (hb : N.Bottom) (h : N.Interior) {ε : ℝ} (w : Band ε)
    (hr : r ∈ Ioc (0:ℝ) 1) {R : ℝ} (hR : 1/r ≤ R) {η : ℝ} (he : 0 < η) :
    ∀ᶠ i in atTop, N.readLoad r w.g i ≤
      N.insideLoad r w.g R i + vol (N.src i).G * η := by
  classical
  obtain ⟨C,hc⟩ := jet_time.fast
  let D := (2*C*(16*N.J^3/r^2))^2
  have hp := hr.1
  have hR' := (by positivity : 0 < 1/r).trans_le hR
  have hl : Tendsto (fun i => (((N.src i).edge R).card / vol (N.src i).G) * D) atTop (𝓝 0) := by
    simpa using (h R hR').mul_const D
  filter_upwards [hl.eventually (ge_mem_nhds he)] with i hi
  let s := N.src i
  let F (x : s.G) := ‖readMap (N.valid i).pos.1 r w.g
    (jetMap (N.valid i).pos.1 r (N.probes r i x (N.omega i)))‖^2
  have hu (x : s.G) : F x ≤ D := by
    have hj := hc.1
    have hn := bundle_norm (N.valid i).micro.grid hr ((N.src i).probe_bound (N.valid i)) x
    have hh := hc.bound (N.valid i).pos.1 (N.probes r i x) r
    have hv := (N.valid i).unit
    refine pow_le_pow_left₀ (norm_nonneg _) ((act_contract (read_norm _ _ w) _).trans ?_) _
    rw [jetMap,← diag_mult_zero _ _ _ _ (hb i)]
    exact ((mult _ _ _ _).le_opNorm _).trans
      ((mul_le_of_le_one_right (norm_nonneg _) hv.le).trans
        (hh.trans (mul_le_mul_of_nonneg_left hn (by positivity))))
  have hz (x : s.G) (_ : x ∈ (Finset.univ : Finset s.G)) (hx : x ∉ (s.core R ∪ s.edge R)) :
      F x = 0 := by
    rw [Finset.mem_union,not_or] at hx
    have he' : N.probes r i x = 0 := Source.outside_zero (N.valid i) hp hR hx.1 hx.2
    simp [F,he']
  have hd : Disjoint (s.core R) (s.edge R) :=
    Finset.disjoint_left.mpr fun _ hx hy => (Source.edge_iff.mp hy).2 hx
  change ∑ x, F x ≤ ∑ x ∈ s.core R, F x + vol s.G * η
  rw [← Finset.sum_subset (Finset.subset_univ _) hz,Finset.sum_union hd]
  refine add_le_add le_rfl ((Finset.sum_le_card_nsmul _ F D (fun i _ => hu i)).trans ?_)
  rw [nsmul_eq_mul]
  rw [div_mul_eq_mul_div] at hi
  exact (div_le_iff₀' (vol_pos _)).mp hi

end BulkNet

end Holsm
