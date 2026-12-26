module

public import Holsm.Weak

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate

namespace Holsm

lemma small_le {a b : ℝ} (h : ∀ ε > (0:ℝ), a ≤ b + ε) : a ≤ b := by
  by_contra! hh
  linarith [h ((a-b)/2) (by linarith)]

namespace BulkNet

variable {N : BulkNet} {U : Ultrafilter ℕ} {p q : N.Modes} {x y : Plane}
  {F : ℝ → ℝ} {T C r : ℝ} {v : N.Vector}

lemma axis_bound (hU : (U : Filter ℕ) ≤ atTop) (hr : r ∈ Ioc (0:ℝ) 1)
    (hx : x = axis ∨ x = north) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, N.signal U r (t • x) ≤ 4*N.J*r*t^2 ∧
      (x = axis → r/(4*N.J)*t^2 ≤ N.signal U r (t • x)) := by
  filter_upwards [N.optical r hr x hx] with t ht
  have hh (η : ℝ) (he : 0 < η) :
      N.signal U r (t • x) ≤ 4*N.J*r*t^2 + η ∧
      (x = axis → r/(4*N.J)*t^2 ≤ N.signal U r (t • x) + η) := by
    obtain ⟨τ,hτ,hm⟩ := mean_limit N hU hr.1 (t • x) he
    obtain ⟨δ,hd,hw⟩ := ht τ hτ
    obtain ⟨i,hi,hi'⟩ := ((hm δ hd).and (hw.filter_mono hU)).exists
    let S := mesh (N.src i).d (t • x) δ
    let W := fun p => response (N.valid i).pos.1 r (four p (N.src i).probe) (N.omega i)
    have hw₁ : ∑ p ∈ S, W p ≤ 4 * ∑ p ∈ S, N.readings r i p := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun p _ => (response_sandwich (N.valid i).pos hr.1 _ _).1
    have hw₂ : ∑ p ∈ S, N.readings r i p ≤ 4 * ∑ p ∈ S, W p := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun p _ => (response_sandwich (N.valid i).pos hr.1 _ _).2
    have hp : 0 < (S.card:ℝ) := hi.1
    have hb : |∑ p ∈ S, N.readings r i p - S.card*N.signal U r (t • x)| ≤ S.card*η := hi.2
    have hu : ∑ p ∈ S, W p ≤ S.card*(N.J*r*t^2) := hi'.1
    constructor
    · apply le_of_mul_le_mul_left _ hp
      linear_combination (abs_le.mp hb).1 + hw₂ + 4*hu
    · intro hx'
      have hl : S.card*(r/N.J*t^2) ≤ ∑ p ∈ S, W p := hi'.2 hx'
      rw [show r/(4*N.J) = r/N.J/4 by rw [div_div,mul_comm N.J]]
      apply le_of_mul_le_mul_left _ hp
      linear_combination (abs_le.mp hb).2 + hw₁/4 + hl/4
  exact ⟨small_le fun _ he => (hh _ he).1,fun hx' => small_le fun _ he => (hh _ he).2 hx'⟩

lemma signal_even (N : BulkNet) (hU : (U : Filter ℕ) ≤ atTop) (hr : 0 < r)
    (x : Plane) : N.signal U r (-x) = N.signal U r x := by
  have hv := N.cold_omega hU
  have h := hv.impact hr major_ft
  obtain ⟨p,hp,ht,hu⟩ := h.two h.minus hU x
  exact tendsto_nhds_unique (hv.tend major_ft hr hp.neg hu) ((hv.tend major_ft hr hp ht).congr'
    (Eventually.of_forall fun i => by dsimp only; rw [← density_star,sample_even]))

lemma signal_mono (N : BulkNet) (hU : (U : Filter ℕ) ≤ atTop) {s : ℝ}
    (hr : 0 < r) (hs : r ≤ s) (x : Plane) : N.signal U r x ≤ 16*N.signal U s x := by
  have hv := N.cold_omega hU
  obtain ⟨p,hp,ht,hu⟩ := (hv.impact hr major_ft).two
    (hv.impact (hr.trans_le hs) major_ft) hU x
  exact le_of_tendsto_of_tendsto (hv.tend major_ft hr hp ht)
    ((hv.tend major_ft (hr.trans_le hs) hp hu).const_mul 16)
    (Eventually.of_forall fun i => sample_mono (N.valid i).pos hr hs _ _)

lemma signal_zero (N : BulkNet) (hU : (U : Filter ℕ) ≤ atTop)
    (hr : r ∈ Ioc (0:ℝ) 1) : N.signal U r 0 = 0 := by
  obtain ⟨T,C,ht,hc,hf⟩ := major_ft
  obtain ⟨f,hg,_,he⟩ := field_control (N:=N) (F:=maj) (v:=N.omega) U
    (N.cold_omega hU).bound hf ht hc _ hr 0 axis (by simp)
  have ht' : Tendsto (fun x : ℝ => 4*N.J*r*x^2) (𝓝[>] 0) (𝓝 0) := by
    simpa [Pi.mul_def,Pi.pow_def] using (tendsto_nhdsWithin_of_tendsto_nhds (s:=Ioi (0:ℝ))
      ((continuous_const (y:=4*N.J*r)).mul (continuous_id.pow 2) |>.tendsto 0))
  have ha : ‖f 0‖ ≤ 0 := by
    apply le_of_tendsto_of_tendsto (real_axis_lim f hg) ht'
    filter_upwards [axis_bound (N:=N) hU hr (Or.inl rfl)] with x hx
    rw [he,zero_add,Complex.norm_real,
      Real.norm_of_nonneg ((N.cold_omega hU).nonneg hU hr.1 _)]
    exact hx.1
  have hz := norm_le_zero_iff.mp ha
  apply Complex.ofReal_injective
  rw [Complex.ofReal_zero]
  simpa only [zero_smul,zero_add,signal] using (he 0).symm.trans (by simpa using hz)

end BulkNet

end Holsm
