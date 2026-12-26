module

public import Holsm.SpinBox

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate
open Classical

namespace Holsm

namespace Spin

section

variable {I G G' : Type} [Fintype I] [Fintype G] [Fintype G'] [DecidableEq G']
variable {M : Type} [AddCommGroup M]

/-- Replacing a summand by a different one only on a specified finite set. -/
lemma repair (U : Finset G) (f g : G → M) (h : ∀ i ∉ U, f i = g i) :
    ∑ i, f i = (∑ i, g i) + ∑ i : ↥U, (f i - g i) := by
  rw [Finset.sum_coe_sort U (fun i => f i-g i),Finset.sum_subset (Finset.subset_univ _)
    (fun i _ hi => sub_eq_zero.mpr (h i hi)),Finset.sum_sub_distrib,add_sub_cancel]

def omitted (t : I × G → G') := (Finset.univ.image t)ᶜ

lemma missing {t : I × G → G'} (ht : Function.Injective t) :
    ((omitted t).card:ℝ) = vol G' - vol I * vol G := by
  rw [omitted,Finset.card_compl,Nat.cast_sub (Finset.card_le_univ _),
    Finset.card_image_of_injective _ ht,Finset.card_univ,Fintype.card_prod,Nat.cast_mul]
  rfl

def repairs (U : Finset G) (t : I × G → G') (f : G' → M) (g : I → G → M) :
    (I × ↥U) ⊕ ↥(omitted t) → M :=
  Sum.elim (fun x => f (t (x.1,x.2.val)) - g x.1 x.2) (fun x => f x.val)

lemma repair_sum (U : Finset G) {t : I × G → G'} (ht : Function.Injective t)
    (f : G' → M) (g : I → G → M) (h : ∀ k i, i ∉ U → f (t (k,i)) = g k i) :
    ∑ x, f x = (∑ k, ∑ i, g k i) + ∑ j, repairs U t f g j := by
  rw [← Finset.sum_add_sum_compl (Finset.univ.image t) f,Finset.sum_image ht.injOn,
    Fintype.sum_prod_type,Fintype.sum_sum_type]
  have he : ∑ k, ∑ i, f (t (k,i)) =
      (∑ k, ∑ i, g k i) + ∑ k, ∑ i : ↥U, (f (t (k,i.val)) - g k i) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => repair U (fun i => f (t (k,i))) (g k) (h k)
  rw [he,Fintype.sum_prod_type,← add_assoc,← Finset.sum_coe_sort (Finset.univ.image t)ᶜ f]
  rfl

end

/-- Enumerate copies and seam operators only after computing both sums. -/
lemma cover_of_copies {a b : Box} {e f C : ℝ} {I K : Type} [Fintype I] [Fintype K]
    (φ : I → Op a.E →⋆ₐ[ℂ] Op b.E) (B : K → Op b.E) (hc : Copies φ)
    (hp : vol I * vol a.G ≤ vol b.G) (hl : vol b.G-vol I * vol a.G ≤ C*side a.G*side b.G)
    (hb : ∀ k, ‖B k‖ ≤ C) (hm : vol K ≤ C*(vol I*side a.G+side a.G*side b.G))
    (h : b.H + (f:ℂ) • 1 = (∑ i, φ i (a.H + (e:ℂ) • 1)) + ∑ k, B k) :
    Nonempty (Cover a b e f C) := by
  let u := (Fintype.equivFin I).symm
  let v := (Fintype.equivFin K).symm
  refine ⟨⟨Fintype.card I,φ ∘ u,?_,hp,hl,Fintype.card K,B ∘ v,fun k => hb _,hm,?_⟩⟩
  · intro i j hne
    exact hc _ _ (u.injective.ne hne)
  · rw [h,← u.sum_comp (fun i => φ i (a.H + (e:ℂ) • 1)),← v.sum_comp B]
    simp only [map_add,map_smul,map_one,Finset.sum_add_distrib,Finset.sum_const,
      Finset.card_univ,Fintype.card_fin,← Nat.cast_smul_eq_nsmul ℂ,smul_smul,
      Complex.ofReal_mul,Complex.ofReal_natCast,Function.comp_apply]

end Spin

end Holsm
