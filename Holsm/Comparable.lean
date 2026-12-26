module

public import Holsm.Offset

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate

namespace Holsm

/-- Comparison of two response readouts to the accuracy needed in
the ordered infrared limit. -/
def comparable (s : ℕ → Source) (W Y : Readout s) : Prop :=
  ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ v : Plane, v = axis ∨ v = north →
    ∀ ε > (0:ℝ), ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ᶠ i in atTop,
      let S := mesh (s i).d (t • v) δ
      let w := ∑ p ∈ S, W r (t • v) i p
      let y := ∑ p ∈ S, Y r (t • v) i p
      y ≤ 2*w + S.card*(ε*t^2) ∧ w ≤ 2*y + S.card*(ε*t^2)

variable {s : ℕ → Source} {W Y : Readout s}

lemma infrared.of_comparable (hw : infrared s W) (h : comparable s W Y) : infrared s Y := by
  obtain ⟨K,hk,hf⟩ := hw
  refine ⟨4*K,by positivity,?_⟩
  filter_upwards [hf,h,self_mem_nhdsWithin] with r hr hr' hp
  change 0 < r at hp
  intro v hv
  let ε := min (K*r) (r/(2*K))
  have he : 0 < ε := by unfold ε; positivity
  filter_upwards [hr v hv,hr' v hv ε he] with t ht ht'
  intro η hη
  obtain ⟨b,hb,hh⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp ht'
  obtain ⟨δ,hd,hc⟩ := ht _ (lt_min hη (show 0 < b from hb))
  have hy := hh (show δ ∈ Ioc (0:ℝ) b from ⟨hd.1,hd.2.trans (min_le_right ..)⟩)
  refine ⟨δ,⟨hd.1,hd.2.trans (min_le_left ..)⟩,?_⟩
  filter_upwards [hc,hy] with i hi hi'
  let S := mesh (s i).d (t • v) δ
  have ha : 2*(K*r)+ε ≤ 4*K*r := by linarith [show ε ≤ K*r from min_le_left ..,mul_pos hk hp]
  have hb' : 2*(r/(4*K))+ε ≤ r/K :=
    (add_le_add le_rfl (show ε ≤ r/(2*K) from min_le_right ..)).trans_eq (by ring)
  constructor
  · linear_combination hi'.1 + 2*hi.1 + S.card*t^2*ha
  · intro hx
    linear_combination (hi'.2 + hi.2 hx + S.card*t^2*hb') / 2

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
variable {H A B : Op E} {r : ℝ} {x : E}

lemma response_swap (h : PositiveH H) (r : ℝ) (A B : Op E) (x : E) :
    response h.1 r B x ≤ 2*response h.1 r A x + 2*response h.1 r (A-B) x ∧
    response h.1 r A x ≤ 2*response h.1 r B x + 2*response h.1 r (A-B) x := by
  constructor
  · simpa only [sub_sub_cancel] using response_sub h r A (A-B) x
  · have hh := response_sub h r B (B-A) x
    rw [sub_sub_cancel,show B-A = -(A-B) by abel,response_neg] at hh
    exact hh

lemma response_swap_sum {I : Type} (h : PositiveH H) (r : ℝ) (A B : I → Op E) (x : E)
    (S : Finset I) {ε : ℝ}
    (he : 2*(∑ p ∈ S, response h.1 r (A p-B p) x) ≤ ε) :
    (∑ p ∈ S, response h.1 r (B p) x) ≤ 2*(∑ p ∈ S, response h.1 r (A p) x) + ε ∧
    (∑ p ∈ S, response h.1 r (A p) x) ≤ 2*(∑ p ∈ S, response h.1 r (B p) x) + ε := by
  constructor
  · refine (Finset.sum_le_sum fun p _ => (response_swap h r (A p) (B p) x).1).trans ?_
    rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum]
    exact add_le_add le_rfl he
  · refine (Finset.sum_le_sum fun p _ => (response_swap h r (A p) (B p) x).2).trans ?_
    rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum]
    exact add_le_add le_rfl he

variable {J δ ε : ℝ}

lemma relative_small (m : ∀ i, Realized (s i) J)
    (w : Tendsto (fun i => breadth (s i).d) atTop atTop)
    {f : ℕ → ℝ} (h : Tendsto f atTop (𝓝 0)) (he : 0 < ε) (q : Plane) (hd : δ ∈ Ioc (0:ℝ) 1) :
    ∀ᶠ i in atTop, vol (s i).G*f i ≤ (mesh (s i).d q δ).card * ε := by
  have hj := (m 0).micro.grid.jpos
  have hs : Tendsto (fun i => J / breadth (s i).d) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop w
  have hδ := hd.1
  filter_upwards [hs.eventually (ge_mem_nhds hδ),
    h.eventually (ge_mem_nhds (show 0 < δ^2/J*ε by positivity))] with i hi hi'
  exact (mul_le_mul_of_nonneg_left hi' (vol_pos _).le).trans
    ((le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_right
      ((m i).micro.grid.dual q δ hi hd.2) he.le))

end Holsm
