module

public import Holsm.Masking

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate
open Classical

namespace Holsm

namespace Spin

variable {σ ι : Type} [Fintype σ] [DecidableEq σ] [Fintype ι]
variable {A : Model σ ι} {p p' : Period} {J M : ℝ}
variable {x y : p.G} {z t w : Site} {R : ℝ}
variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
variable (r : Representation σ F)

open Ward

variable {s C : ℝ} {v : Plane}

omit [Fintype ι] in
lemma rim_between (b : RegionBlock F ι) {x y z : b.G} (hy : y ∈ b.inside)
    (hz : z ∉ b.inside) (hy' : sep b.d x y ≤ R) (hz' : sep b.d x z ≤ R) :
    x ∈ b.rim R := by
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,⟨y,hy,hy'⟩,
    fun he => hz ((Finset.mem_filter.mp he).2 z hz')⟩

lemma off_rim (a : Room A p J) (h : 0 ≤ R) (x : p.G) (s : ℝ) (v : Plane)
    (hn : x ∉ (block r a).rim (R+J)) :
    r.read A R (mask A R p x (core p J)) s v =
      if x ∈ core p J then r.uniform A R s v else 0 := by
  have he (z : Site) (hz : z ∈ A.window R) : sep p.d x (x+p.q z) ≤ R+J := by
    rw [a.grid.sep_symm,sep,add_sub_cancel_left]
    exact (p.shortest.short _).trans (Model.short_window a.size h ⟨_,hz⟩)
  have hx : sep p.d x x ≤ R+J := by rw [a.grid.sep_self]; linarith [a.size.pos]
  split
  next h₁ =>
    have hu : mask A R p x (core p J) = A.window R := by
      refine Finset.filter_true_of_mem fun z hz => ?_
      by_contra hb
      exact hn (rim_between (block r a) h₁ hb hx (he z hz))
    rw [hu]
    rfl
  next h₁ =>
    have hu : mask A R p x (core p J) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro z hz
      obtain ⟨ha,hb⟩ := Finset.mem_filter.mp hz
      exact hn (rim_between (block r a) hb h₁ (he z ha) hx)
    rw [hu,r.read_zero]

lemma mask_error (a : Room A p J) (h : 0 ≤ R) (hc : 0 ≤ C)
    (hb : ∀ m ⊆ A.window R, |r.read A R m s v| ≤ C) :
    |(∑ x, r.read A R (mask A R p x (core p J)) s v)/vol p.G -
      (core p J).card/vol p.G * r.uniform A R s v| ≤
        (((block r a).rim (R+J)).card:ℝ)/vol p.G * (2*C) := by
  let f := fun x => r.read A R (mask A R p x (core p J)) s v
  let g := fun x => if x ∈ core p J then r.uniform A R s v else 0
  let T := (block r a).rim (R+J)
  have he : ∑ x, g x = (core p J).card * r.uniform A R s v := by
    simp only [g,← Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter,
      Finset.sum_const,nsmul_eq_mul]
  have ht : |∑ x, (f x-g x)| ≤ T.card * (2*C) := by
    have hz : ∑ x ∈ T, (f x-g x) = ∑ x, (f x-g x) :=
      Finset.sum_subset (Finset.subset_univ T) fun x _ hn =>
        sub_eq_zero.mpr (off_rim r a h x s v hn)
    rw [← hz]
    refine (Finset.abs_sum_le_sum_abs ..).trans ?_
    rw [← nsmul_eq_mul]
    refine Finset.sum_le_card_nsmul _ _ _ fun x _ => ?_
    have hg : |g x| ≤ C := by
      unfold g
      split
      · exact hb _ (le_refl _)
      · rwa [abs_zero]
    exact (abs_sub _ _).trans ((add_le_add (hb _ (Finset.filter_subset ..)) hg).trans_eq
      (two_mul _).symm)
  rw [Finset.sum_sub_distrib,he] at ht
  rw [div_mul_eq_mul_div,← sub_div,abs_div,abs_of_pos (vol_pos p.G),div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right ht (vol_pos _).le

end Spin

end Holsm
