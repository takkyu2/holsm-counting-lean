module

public import Holsm.Cold

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate

namespace Holsm

namespace BulkNet

variable {N : BulkNet} {U : Ultrafilter ℕ} {p q : N.Modes} {x y : Plane}
  {F : ℝ → ℝ} {T C r : ℝ} {v : N.Vector}

variable {A : ∀ i, AddChar (N.src i).G ℂ → ℝ}

lemma Rare.approx (h : N.Rare U A) (i : ℕ) (x : Plane) {δ : ℝ}
    (hd : N.J / breadth (N.src i).d ≤ δ) (hd' : δ ≤ 1)
    (hm : Real.sqrt (Real.sqrt (N.costAvg A i)) ≤ δ) :
    ∃ p ∈ mesh (N.src i).d x δ, A i p ≤ N.J * Real.sqrt (N.costAvg A i) := by
  classical
  let b := N.costAvg A i
  let V := vol (N.src i).G
  let S := mesh (N.src i).d x δ
  have hj := N.jpos
  have hl := breadth_pos (N.src i).d
  have hv : 0 < V := vol_pos _
  have hp : 0 < δ := lt_of_lt_of_le (by positivity) hd
  have hb : 0 ≤ b := div_nonneg (Finset.sum_nonneg fun _ _ => h.nn i _) hv.le
  have hc : V * δ^2/N.J ≤ (S.card:ℝ) := (N.valid i).micro.grid.dual _ _ hd hd'
  have hs : S.Nonempty := Finset.card_pos.mp (by
    have : 0 < (S.card:ℝ) := lt_of_lt_of_le (by positivity) hc
    exact_mod_cast this)
  have hu : ∑ p ∈ S, A i p ≤ ∑ _p ∈ S, N.J*Real.sqrt b := by
    rw [Finset.sum_const,nsmul_eq_mul]
    have he : ∑ p, A i p = V*b := by unfold b costAvg; exact (mul_div_cancel₀ _ hv.ne').symm
    refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
        (fun p _ _ => h.nn i p)).trans (he.le.trans ?_)
    have ht : Real.sqrt b ≤ δ^2 := (Real.sqrt_le_iff.mp hm).2
    calc
      _ = (V*Real.sqrt b/N.J)*(N.J*Real.sqrt b) := by
        rw [div_mul_eq_mul_div,show V*Real.sqrt b*(N.J*Real.sqrt b) =
          V*b*N.J by linear_combination V*N.J*(Real.sq_sqrt hb)]
        field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right ((div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left ht hv.le) hj.le).trans hc) (by positivity)
  by_contra! hn
  exact (not_lt.mpr hu) (Finset.sum_lt_sum_of_nonempty hs fun p hp => hn _ hp)

lemma Rare.select (h : N.Rare U A) (hU : (U : Filter ℕ) ≤ atTop) (x : Plane) :
    ∃ p : N.Modes, N.ToPoint U p x ∧ Tendsto (fun i => A i (p i)) (U : Filter ℕ) (𝓝 0) := by
  let b := N.costAvg A
  let δ := fun i => N.J / breadth (N.src i).d + Real.sqrt (Real.sqrt (b i))
  have hz : Tendsto (fun i => Real.sqrt (b i)) (U : Filter ℕ) (𝓝 0) := by
    simpa [b] using h.zero.sqrt
  have hd : Tendsto δ (U : Filter ℕ) (𝓝 0) := by
    simpa [δ] using (N.grid_rate.mono_left hU).add hz.sqrt
  have hv (i : ℕ) : ∃ (p : AddChar (N.src i).G ℂ) (u : Plane), δ i ≤ 1 →
      matchesAt (N.src i).d p u ∧ ‖u-x‖ ≤ δ i ∧ A i p ≤ N.J*Real.sqrt (b i) := by
    by_cases hi : δ i ≤ 1
    · have hj := N.jpos
      have hl := breadth_pos (N.src i).d
      obtain ⟨p,hp,hb⟩ := h.approx i x (le_add_of_nonneg_right (by positivity))
        hi (le_add_of_nonneg_left (by positivity))
      obtain ⟨u,hu,hx⟩ := mesh_iff.mp hp
      exact ⟨p,u,fun _ => ⟨hu,hx,hb⟩⟩
    exact ⟨0,0,fun hh => False.elim (hi hh)⟩
  choose p u hu using hv
  have ht := hd.eventually (ge_mem_nhds zero_lt_one)
  refine ⟨p,⟨u,?_,ht.mono fun i hi => (hu i hi).1⟩,?_⟩
  · rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
      (ht.mono fun i hi => (hu i hi).2.1) hd
  · exact squeeze_zero' (Eventually.of_forall fun i => h.nn i _)
      (ht.mono fun i hi => (hu i hi).2.2) (by simpa using hz.const_mul N.J)


end BulkNet

namespace BulkNet

variable {N : BulkNet} {U : Ultrafilter ℕ} {p q : N.Modes} {x y : Plane}
  {F : ℝ → ℝ} {T C r : ℝ} {v : N.Vector}

lemma Rare.two {A B : ∀ i, AddChar (N.src i).G ℂ → ℝ} (h : N.Rare U A)
    (k : N.Rare U B) (hU : (U : Filter ℕ) ≤ atTop) (x : Plane) :
    ∃ p : N.Modes, N.ToPoint U p x ∧ Tendsto (fun i => A i (p i)) (U : Filter ℕ) (𝓝 0) ∧
      Tendsto (fun i => B i (p i)) (U : Filter ℕ) (𝓝 0) := by
  obtain ⟨p,hp,ht⟩ := (h.add k).select hU x
  exact ⟨p,hp,squeeze_zero (fun i => h.nn i _) (fun i => le_add_of_nonneg_right (k.nn i _)) ht,
    squeeze_zero (fun i => k.nn i _) (fun i => le_add_of_nonneg_left (h.nn i _)) ht⟩

lemma Cold.tend (h : N.Cold U v) (hf : finiteTime (fun z => (F z:ℂ)))
    (hr : 0 < r) (hp : N.ToPoint U p x)
    (hd : Tendsto (fun i => N.impact v F r i (p i)) (U : Filter ℕ) (𝓝 0)) :
    Tendsto (fun i => sample (N.valid i).pos.1 F r (N.density p i) (v i))
      (U : Filter ℕ) (𝓝 (N.field U v F r x)) := by
  have hh := op_tend h.bound hf hr hp
  have ht : Tendsto (fun i => energy (N.op F r p i) (v i) -
      sample (N.valid i).pos.1 F r (N.density p i) (v i)) (U : Filter ℕ) (𝓝 0) :=
    by rw [tendsto_iff_norm_sub_tendsto_zero]; simp only [sub_zero,Real.norm_eq_abs]; exact hd
  simpa only [sub_zero,sub_sub_cancel] using hh.sub ht

lemma Cold.nonneg (h : N.Cold U v) (hU : (U : Filter ℕ) ≤ atTop)
    (hr : 0 < r) (x : Plane) : 0 ≤ N.field U v maj r x := by
  obtain ⟨p,hp,ht⟩ := (h.impact hr major_ft).select hU x
  exact ge_of_tendsto (h.tend major_ft hr hp ht)
    (Eventually.of_forall fun i => sample_nonneg (N.valid i).pos hr _ _)

lemma Cold.abs (h : N.Cold U v) (hU : (U : Filter ℕ) ≤ atTop)
    (hr : 0 < r) {ε : ℝ} (hl : 0 < ε) (hu : ε ≤ 1) (x : Plane) :
    |N.field U v (minor ε) r x| ≤ 64*N.field U v maj r x := by
  have hf : finiteTime (fun z => (minor ε z:ℂ)) := minor_time _
  obtain ⟨p,hp,ht,hs⟩ := (h.impact hr hf).two (h.impact hr major_ft) hU x
  exact le_of_tendsto_of_tendsto (h.tend hf hr hp ht).abs
    ((h.tend major_ft hr hp hs).const_mul 64)
    (Eventually.of_forall fun i => sample_abs (N.valid i).pos hr hl hu _ _)

end BulkNet

end Holsm
