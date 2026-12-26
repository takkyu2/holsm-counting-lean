module

public import Holsm.Rare

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate

namespace Holsm

namespace BulkNet

variable {N : BulkNet} {U : Ultrafilter ℕ} {p q : N.Modes} {x y : Plane}
  {F : ℝ → ℝ} {T C r : ℝ} {v : N.Vector}

variable {A B : ∀ i, AddChar (N.src i).G ℂ → ℝ} {δ η : ℝ}

lemma Rare.minus (h : N.Rare U A) : N.Rare U (fun i p => A i (-p)) := by
  refine ⟨fun i p => h.nn _ _,h.zero.congr' (Eventually.of_forall fun i => ?_)⟩
  unfold costAvg
  congr 1
  exact Fintype.sum_equiv (Equiv.neg _) _ _ (fun p => by simp)

lemma Rare.separate (h : N.Rare U A) (k : N.Rare U B)
    (ht : Tendsto (fun i => (A+B) i (p i)) (U : Filter ℕ) (𝓝 0)) :
    Tendsto (fun i => A i (p i)) (U : Filter ℕ) (𝓝 0) ∧
    Tendsto (fun i => B i (p i)) (U : Filter ℕ) (𝓝 0) :=
  ⟨squeeze_zero (fun i => h.nn i _) (fun i => le_add_of_nonneg_right (k.nn i _)) ht,
    squeeze_zero (fun i => k.nn i _) (fun i => le_add_of_nonneg_left (h.nn i _)) ht⟩

lemma Rare.cheap (h : N.Rare U A) (hU : (U : Filter ℕ) ≤ atTop)
    (x : Plane) (hd : δ ∈ Ioc (0:ℝ) 1) (he : 0 < η) :
    ∀ᶠ i in (U : Filter ℕ), let S := mesh (N.src i).d x δ
      0 < (S.card:ℝ) ∧ ∑ p ∈ S, A i p ≤ S.card*η := by
  have hj := N.jpos
  have hp := hd.1
  filter_upwards [(N.grid_rate.mono_left hU).eventually (ge_mem_nhds hp),
    h.zero.eventually (ge_mem_nhds (show 0 < δ^2/N.J * η by positivity))] with i hi hi'
  have hv := vol_pos (N.src i).G
  have hc := (N.valid i).micro.grid.dual x δ hi hd.2
  refine ⟨lt_of_lt_of_le (by positivity) hc,?_⟩
  have hh := (div_le_iff₀' hv).mp hi'
  exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    (fun p _ _ => h.nn i p)).trans (hh.trans ((le_of_eq (by ring)).trans
      (mul_le_mul_of_nonneg_right hc he.le)))

abbrev signal (N : BulkNet) (U : Ultrafilter ℕ) := N.field U N.omega maj

def readings (N : BulkNet) (r : ℝ) (i : ℕ) (p : AddChar (N.src i).G ℂ) :=
  sample (N.valid i).pos.1 maj r (four p (N.src i).probe) (N.omega i)

lemma mean_limit (N : BulkNet) (hU : (U : Filter ℕ) ≤ atTop) (hr : 0 < r)
    (x : Plane) (he : 0 < η) :
    ∃ τ > 0, ∀ δ ∈ Ioc (0:ℝ) τ, ∀ᶠ i in (U : Filter ℕ),
      let S := mesh (N.src i).d x δ
      0 < (S.card:ℝ) ∧ |∑ p ∈ S, N.readings r i p - S.card*N.signal U r x| ≤ S.card*η := by
  obtain ⟨T,C,ht,hc,hf⟩ := major_ft
  have hv := (N.cold_omega hU).bound
  let D := 2*(thermalCost N.J T C r * (98*N.J))
  have hj := N.jpos
  have hm := thermal_pos (T:=T) hj hc hr
  have hd : 0 < D := by unfold D; positivity
  refine ⟨min 1 ((η/4)/D),by positivity,?_⟩
  intro δ hδ
  have hh : δ ≤ 1 := hδ.2.trans (min_le_left ..)
  have hu := (le_div_iff₀' hd).mp (hδ.2.trans (min_le_right ..))
  have hc' := (N.cold_omega hU).impact hr major_ft
  have hg := field_tend (N:=N) (v:=N.omega) (F:=maj) U hv hf ht hc hr x
  filter_upwards [hc'.cheap hU x ⟨hδ.1,hh⟩ (show 0 < η/2 by positivity),
    Metric.tendsto_nhds.mp hg (η/4) (by positivity)] with i hi hi'
  let S := mesh (N.src i).d x δ
  have hb (p) (hp : p ∈ S) :
      |N.readings r i p - N.signal U r x| ≤ N.impact N.omega maj r i p + η/2 := by
    obtain ⟨q,hq,hq'⟩ := mesh_iff.mp hp
    have hu' : |N.fieldAt N.omega maj r q i - N.fieldAt N.omega maj r x i| ≤ η/4 :=
      (actual_lip (N.valid i).micro.grid hm.le (c_bound hv hf ht hc hr i)
        (hq'.trans hh)).trans ((mul_le_mul_of_nonneg_left hq' hd.le).trans hu)
    have he' : |N.fieldAt N.omega maj r x i - N.signal U r x| ≤ η/4 := by
      rw [← Real.dist_eq]
      exact hi'.le
    have hj' : |N.readings r i p - N.fieldAt N.omega maj r q i| = N.impact N.omega maj r i p := by
      have hh' : energy (signed (N.valid i).pos.1 maj r (four p (N.src i).probe)) (N.omega i) =
          N.fieldAt N.omega maj r q i := by
        rw [energy,corr_eval,fieldAt,actual,waves]
        unfold matchesAt at hq
        simp only [hq,phase,coefficient,wave,mul_one,zero_mul,add_zero]
      rw [impact,hh',abs_sub_comm]; rfl
    rw [← hj']
    exact (abs_sub_le _ _ _).trans (add_le_add le_rfl
      ((abs_sub_le _ _ _).trans ((add_le_add hu' he').trans_eq (by ring))))
  refine ⟨hi.1,?_⟩
  have ht' : ∑ _p ∈ S, N.signal U r x = S.card*N.signal U r x := by simp
  rw [← ht',← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs ..).trans ((Finset.sum_le_sum hb).trans ?_)
  rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul]
  exact (add_le_add hi.2 le_rfl).trans_eq (by ring)

end BulkNet

end Holsm
