module

public import Holsm.FarWall

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate

namespace Holsm

variable {G : Type} [AddCommGroup G] [Fintype G]
variable {G' : Type} [AddCommGroup G'] [Fintype G']
variable {d : G → Plane} {e : G' → Plane} {J J' r D : ℝ} {f : G → G'} {z : G}

lemma Chart.offset (a : Chart d e f D) (hg : Grid d J) (hd : 0 ≤ D) (hz : z ∈ patch d 0 D) :
    sep e 0 (f z) ≤ D := by
  have hh := patch_iff.mp hz
  have h₀ : 0 ∈ patch d 0 (2*D) := patch_iff.mpr (by rw [hg.sep_self]; linarith)
  have he := a.iso 0 h₀ z (patch_iff.mpr (by linarith))
  rwa [← he,a.zero] at hh

lemma Chart.sum (a : Chart d e f D) (x : G') {V : Type} [AddCommMonoid V]
    {A : G → V} {B : G' → V} (he : ∀ i ∈ patch d 0 (2*D), A i = B (x+f i)) :
    ∑ i ∈ patch d 0 (2*D), A i = ∑ j ∈ patch e x (2*D), B j := by
  have ht (i : G') : x+i ∈ patch e x (2*D) ↔ i ∈ patch e 0 (2*D) := by
    simp [patch_iff,sep]
  refine Finset.sum_bij (fun i _ => x+f i) (fun i hi => (ht _).mpr (a.bij.1 hi))
    (fun _ hi _ hj h => a.bij.2.1 hi hj (add_left_cancel h)) ?_ he
  intro j hj
  obtain ⟨i,hi,hh⟩ := a.bij.2.2 (show j-x ∈ patch e 0 (2*D) by
    rwa [← ht,add_sub_cancel])
  exact ⟨i,hi,by rw [hh,add_sub_cancel]⟩

lemma patch_envelope (hg : Grid d J) (hr : 0 < r) (hd : 1/r ≤ D)
    {x : G} (hz : sep d x z ≤ D) (y : G) :
    envelope d r (y-z) = r^2 * ∑ i ∈ patch d x (2*D), tent d r (i-z) * tent d r (y-i) := by
  let F (i : G) := tent d r i * tent d r (y-z-i)
  have he : ∑ i, F i = ∑ i, tent d r (i-z) * tent d r (y-i) := by
    rw [← Equiv.sum_comp (Equiv.subRight z) F]
    simp only [F,Equiv.subRight_apply,sub_sub_sub_cancel_right]
  change r^2 * ∑ i, F i = _
  rw [he]
  congr 1
  symm
  refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_
  have ht : 1/r < sep d i z := by
    have hh := hg.tri x z i
    rw [hg.sep_symm i z]
    exact lt_of_not_ge fun k => hi (patch_iff.mpr (by linarith))
  rw [tent_zero hr (show 1/(16*r) ≤ ‖d (i-z)‖ from
    (one_div_le_one_div_of_le hr (by linarith)).trans ht.le),zero_mul]

lemma patch_bundle {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] (hg : Grid d J) (hr : 0 < r)
    (hd : 1/r ≤ D) {x : G} (hz : sep d x z ≤ D) (n : G → Op E) :
    bundle d r n z = ∑ i ∈ patch d x (2*D), (envelope d r (i-z):ℂ) • n i := by
  symm
  refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_
  have ht : 1/r < sep d i z := by
    rw [hg.sep_symm i z]
    exact lt_of_not_ge fun k => hi (patch_iff.mpr (by linarith [hg.tri x z i]))
  rw [envelope_support hg hr ht,Complex.ofReal_zero,zero_smul]

lemma Chart.envelope_eq (a : Chart d e f D) (hg : Grid d J) (hh : Grid e J')
    (hr : 0 < r) (hd : 1/r ≤ D) (hz : z ∈ patch d 0 D)
    (x : G') {y : G} (hy : y ∈ patch d 0 (2*D)) :
    envelope d r (y-z) = envelope e r (x+f y-(x+f z)) := by
  have h0 := (by positivity : 0 ≤ 1/r).trans hd
  have hz' : sep e x (x+f z) ≤ D := by
    simpa only [sep,zero_sub,sub_add_cancel_left] using a.offset hg h0 hz
  have hh' : z ∈ patch d 0 (2*D) := patch_iff.mpr (by linarith [patch_iff.mp hz])
  rw [patch_envelope hg hr hd (patch_iff.mp hz),patch_envelope hh hr hd hz']
  congr 1
  apply a.sum
  intro i hi
  have he := a.iso i hi z hh'
  have he' := a.iso y hy i hi
  unfold sep at he he'
  simp only [tent,add_sub_add_left_eq_sub,he,he']

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]

lemma Chart.bundle_eq (a : Chart d e f D) (hg : Grid d J) (hh : Grid e J')
    (hr : 0 < r) (hd : 1/r ≤ D) (hz : z ∈ patch d 0 D)
    {x : G'} {n : G → Op E} {n' : G' → Op F} {φ : Op E →⋆ₐ[ℂ] Op F}
    (he : ∀ i ∈ patch d 0 (2*D), φ (n i) = n' (x+f i)) :
    φ (bundle d r n z) = bundle e r n' (x+f z) := by
  have h0 := (by positivity : 0 ≤ 1/r).trans hd
  have hz' : sep e x (x+f z) ≤ D := by
    simpa only [sep,zero_sub,sub_add_cancel_left] using a.offset hg h0 hz
  rw [patch_bundle hg hr hd (patch_iff.mp hz),patch_bundle hh hr hd hz',map_sum]
  apply a.sum
  intro i hi
  rw [map_smul,he i hi,a.envelope_eq hg hh hr hd hz x hi]

end Holsm
