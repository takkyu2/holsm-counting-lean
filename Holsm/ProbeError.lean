module

public import Holsm.BulkProbe

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate
open Classical

namespace Holsm

namespace Spin

variable {σ ι : Type} [Fintype σ] [DecidableEq σ] [Fintype ι]
variable {A : Model σ ι} {p p' : Period} {J M : ℝ}
variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
variable (r : Representation σ F)
open Ward

namespace Torus

variable (X : Torus A) {R : ℝ}

lemma fixed_error (a : Regular A X.p J) (c : Unrolled A X.p J R) (s : ℝ) (v : Plane) :
    |X.part r a.room R s v-r.uniform A R s v| ≤
      (1288*(R+J)*J*(2*‖A.test R (A.window R) s v‖))/side X.p.G := by
  let Y := A.test R (A.window R) s v
  let f := fun x => (r.evalAt (cell X.p 0) (onSites σ (c.roll x) Y)).re
  let u := r.uniform A R s v
  have hx (x) : mask A R X.p x Finset.univ = A.window R := by simp [mask]
  have he : X.part r a.room R s v = (∑ x, f x)/vol X.p.G := by
    rw [part,kubo_mean a.room.grid]
    refine congrArg (· / vol X.p.G) (Finset.sum_congr rfl fun x _ => ?_)
    rw [← c.roll_test (by linarith [a.size.pos] : J ≤ 2*J),hx]
  have hb (g : ↥(A.window R) ↪ Site) : |(⟪r.v,r.π g Y r.v⟫_ℂ).re| ≤ ‖Y‖ := by
    refine (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm ..).trans ?_)
    rw [r.unit,one_mul]
    exact ((r.π g Y).le_opNorm r.v).trans (by rw [r.unit,mul_one]; exact NonUnitalStarAlgHom.norm_apply_le (r.π g) Y)
  have hf (x) : f x = (⟪r.v,r.π ((c.roll x).trans (cell X.p 0)) Y r.v⟫_ℂ).re := by
    change (⟪r.v,r.π _ _ r.v⟫_ℂ).re = _
    rw [r.nest]
  have hu : |u| ≤ ‖Y‖ := hb (inc (A.window R))
  let T := cutSites X.p.cut (R+J)
  have ho (x) (hh : x ∉ T) : f x = u := by
    have ht : (c.roll x).trans (cell X.p 0) = move (cell X.p 0 x) (inc (A.window R)) :=
      Function.Embedding.ext fun z => cell_off X.p 0 hh (Model.short_window a.size c.radius z)
    rw [hf,ht,r.same]
    rfl
  have hd : |∑ x, (f x-u)| ≤ (1288*(R+J)*J*side X.p.G) * (2*‖Y‖) := by
    have hz : ∑ x ∈ T, (f x-u) = ∑ x, (f x-u) :=
      Finset.sum_subset (Finset.subset_univ _) fun x _ h => sub_eq_zero.mpr (ho x h)
    rw [← hz]
    refine (Finset.abs_sum_le_sum_abs ..).trans ((Finset.sum_le_card_nsmul _ _ (2*‖Y‖)
      (fun x _ => (abs_sub _ _).trans ((add_le_add ((congrArg abs (hf x)).le.trans
        (hb _)) hu).trans_eq (two_mul _).symm))).trans ?_)
    rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (cut_size a.shape X.p.nearest
      (add_nonneg c.radius a.size.pos.le)) (by positivity)
  rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at hd
  have hi := side_pos X.p.G
  rw [he]
  change |(∑ x, f x)/vol X.p.G-u| ≤ _
  rw [div_sub' (vol_pos X.p.G).ne',abs_div,abs_of_pos (vol_pos X.p.G)]
  refine (div_le_div_of_nonneg_right hd (vol_pos _).le).trans_eq ?_
  rw [← side_sq]
  unfold Y
  field_simp

end Torus

end Spin

end Holsm
