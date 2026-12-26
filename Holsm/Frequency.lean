module

public import Holsm.Infrared

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate

namespace Holsm

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
variable {H : Op E} {r u : ℝ}

lemma response_mono (h : PositiveH H) (hu : 0 < u) (hr : u ≤ r) (A : Op E) (x : E) :
    response h.1 u A x ≤ response h.1 r A x ∧
    response h.1 r A x ≤ (r/u)^2*response h.1 u A x := by
  have hr' := hu.trans_le hr
  have lo (t : ℝ) (ht : 0 ≤ t) : t/(1+(t/u)^2) ≤ t/(1+(t/r)^2) := by
    gcongr
  have hi (t : ℝ) (ht : 0 ≤ t) : t/(1+(t/r)^2) ≤ (r/u)^2*(t/(1+(t/u)^2)) := by
    field_simp
    nlinarith only [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hu.le hr 2) ht]
  rw [response,response,mul_add,← spect_mul,← spect_mul]
  exact ⟨add_le_add (spect_le h _ lo) (spect_le h _ lo),
    add_le_add (spect_le h _ hi) (spect_le h _ hi)⟩

variable {s : ℕ → Source} {J : ℝ} {m : ∀ i, Realized (s i) J}

lemma infrared.extend (h : infrared s (cellResponse m)) :
    ∃ B, ∃ hb : J ≤ B, LongWave s (fun i => (m i).increase hb) := by
  obtain ⟨K,hk,h⟩ := h
  obtain ⟨b,hb,hh⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp h
  change 0 < b at hb
  let B := max J (K/min b 1)
  have hj := (m 0).micro.grid.jpos
  have hB : 0 < B := hj.trans_le (le_max_left ..)
  refine ⟨B,le_max_left ..,?_⟩
  intro r hr v hv
  let u := min r b
  have hp : 0 < r := hr.1
  have hu : 0 < u := lt_min hp hb
  have hur : u ≤ r := min_le_left _ _
  have hkb : K ≤ B*min b 1 := (div_le_iff₀ (lt_min hb zero_lt_one)).mp (le_max_right ..)
  have hk' : K*r ≤ B*u := calc
    _ ≤ B*min b 1*r := mul_le_mul_of_nonneg_right hkb hp.le
    _ ≤ B*u := by
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ hB.le
      exact le_min (mul_le_of_le_one_left hp.le (min_le_right ..))
        ((mul_le_of_le_one_right (lt_min hb zero_lt_one).le hr.2).trans (min_le_left ..))
  have h₁ : r/B ≤ u/K := (div_le_div_iff₀ hB hk).mpr (by linarith)
  have h₂ : (r/u)^2*(K*u) ≤ B*r := by
    field_simp
    linarith only [hk']
  filter_upwards [hh (show u ∈ Ioc (0:ℝ) b from ⟨hu,min_le_right ..⟩) v hv] with t ht
  intro η hη
  obtain ⟨δ,hd,hv'⟩ := ht η hη
  refine ⟨δ,hd,?_⟩
  filter_upwards [hv'] with i hi
  let S := mesh (s i).d (t • v) δ
  let W := fun y => ∑ p ∈ S, cellResponse m y (t • v) i p
  change W u ≤ S.card * (K*u*t^2) ∧ (v = axis → S.card * (u/K*t^2) ≤ W u) at hi
  change W r ≤ S.card * (B*r*t^2) ∧ (v = axis → S.card * (r/B*t^2) ≤ W r)
  constructor
  · have upper : W r ≤ (r/u)^2 * W u := by
      unfold W cellResponse
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun p _ => (response_mono (m i).pos hu hur _ _).2
    linear_combination upper + (r/u)^2*hi.1 + S.card*t^2*h₂
  intro he
  have lower : W u ≤ W r :=
    Finset.sum_le_sum fun p _ => (response_mono (m i).pos hu hur _ _).1
  linear_combination lower + hi.2 he + S.card*t^2*h₁

/-- This is a construction. No choice of bound at intermediate
frequencies is required of the microscopic system. -/
def netOf (m : ∀ i, Realized (s i) J)
    (l : Tendsto (fun i => side (s i).G) atTop atTop)
    (w : Tendsto (fun i => breadth (s i).d) atTop atTop)
    (c : Tendsto (fun i => energy (s i).K (s i).Ω) atTop (𝓝 0))
    (a : infrared s (cellResponse m)) : BulkNet where
  src := s
  J := a.extend.choose
  valid i := (m i).increase a.extend.choose_spec.choose
  large := l
  wide := w
  cold := c
  optical := a.extend.choose_spec.choose_spec

end Holsm
