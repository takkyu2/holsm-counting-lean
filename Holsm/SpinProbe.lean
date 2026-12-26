module

public import Holsm.SpinReference
public import Holsm.SliceMeter

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate
open Classical

namespace Holsm

namespace Spin

variable {σ ι : Type} [Fintype σ] [DecidableEq σ] [Fintype ι]
variable {A : Model σ ι} {p p' : Period} {J M : ℝ}
variable {R : ℝ}

open Ward

lemma Unrolled.full (c : Unrolled A p J R) (x : p.G) (s : ℝ) (v : Plane) :
    anchored p.d c.room.term c.room.herm (polarization p.d (atom A p) Finset.univ (2*J) A.ρ v)
      R s x = onSites σ (shiftBy x (c.roll 0)) (A.test R (A.window R) s v) := by
  have he : shiftBy x (c.roll 0) = c.roll x := by
    ext u
    change x+(0+p.q u) = _
    rw [zero_add]
    rfl
  rw [he,← c.roll_test (by linarith [c.room.size.pos] : J ≤ 2*J)]
  simp [mask]

lemma Reference.origin_probe (b : Reference A) (c : Unrolled A b.p J R) (s : ℝ) (v : Plane) :
    kubo b.crystal.d b.crystal.h (b.model c.room).herm b.crystal.B Finset.univ (2*J) A.ρ
      (fun Y => ⟪b.Ω,Y b.Ω⟫_ℂ) R s v =
    energy (onSites σ (c.roll 0) (A.test R (A.window R) s v)) (b.Ω:Spins σ b.p.G) := by
  refine (restricted_mean c.room.grid b.X.Q_self c.room.herm (b.X.Q_term c.room) (atom A b.p)
    b.X.Q_atom (2*J) A.ρ R s v b.Ω).trans ?_
  simp only [c.full,b.shifted,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  exact mul_div_cancel_left₀ _ (vol_pos _).ne'

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
variable {r : Representation σ F} {b : ℕ → Reference A}

lemma localLimit.probe (ll : localLimit b r) (m : ∀ i, Room A (b i).p J)
    (g : growing (fun i => (b i).p.q)) (hR : 0 ≤ R) (s : ℝ) (v : Plane) :
    Tendsto (torusTests (fun i => (b i).model (m i)) A.ρ R s v) atTop (𝓝 (r.uniform A R s v)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [g (3*(R+J)),ll (A.window R) (A.test R (A.window R) s v) (ε/2) (by positivity)]
    with i hi ht
  have c : Unrolled A (b i).p J R := ⟨m i,hR,hi⟩
  have hh := ht (c.roll 0) (fun z => zero_add _)
  rw [torusTests,(b i).origin_probe c,Real.dist_eq]
  refine lt_of_le_of_lt ?_ (half_lt_self hε)
  have he := (Complex.abs_re_le_norm _).trans hh
  rw [Complex.sub_re] at he
  exact he

lemma localLimit.optical (ll : localLimit b r) (m : ∀ i, Room A (b i).p J)
    (g : growing (fun i => (b i).p.q)) (hb : r.metallic A) :
    opticalBM (torusTests (fun i => (b i).model (m i)) A.ρ) := by
  obtain ⟨L,hl,hf⟩ := hb
  apply hl.optical
  filter_upwards [hf] with s hs
  intro v hv ε hε
  have he : 0 < ε/2 := by positivity
  filter_upwards [eventually_ge_atTop 0,Metric.tendsto_nhds.mp (hs v hv) _ he] with R hR hh
  filter_upwards [Metric.tendsto_nhds.mp (ll.probe m g hR s v) _ he] with i hi
  rw [Real.dist_eq] at hh hi
  exact (abs_sub_le _ _ _).trans ((add_le_add hi.le hh.le).trans_eq (by ring))

end Spin

end Holsm
