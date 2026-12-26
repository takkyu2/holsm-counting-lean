module

public import Holsm.MeanErrors

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate

namespace Holsm

variable {G : Type} [AddCommGroup G] [Fintype G]
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

variable {H : Op E} {A : G → Op E} {x : E} {D δ : ℝ} {F : ℝ → ℝ}
  {g : ℝ → ℂ} {r : ℝ}

lemma mean_signed (h : IsSelfAdjoint H) (hr : 0 < r) (ha : ∀ i, star (A i) = A i)
    (hy : ∀ i, ‖A i x‖ ≤ D)
    (hu : ∀ i, ‖discrepancy h (fun z => (F z:ℂ)) r (A i) x‖ ≤ δ)
    (hv : ∀ i, ‖discrepancy h (fun z => (F (-z):ℂ)) r (A i) x‖ ≤ δ)
    (hd : 0 ≤ D) (he : 0 ≤ δ) :
    ∑ p : AddChar G ℂ, |energy (signed h F r (four p A)) x - sample h F r (four p A) x| ≤
      vol G*(2*r*D*δ) := by
  let Z (f : ℝ → ℝ) (p : AddChar G ℂ) :=
    ‖four p A x‖ * ‖discrepancy h (fun z => (f z:ℂ)) r (four p A) x‖
  have hh (f : ℝ → ℝ) (p : AddChar G ℂ) :
      |(⟪four p A x,mult h (fun z => (f z:ℂ)) r (four p A) x⟫_ℂ).re -
        spect h (four p A x) (fun z => f (z/r))| ≤ Z f p := by
    have hl := diag_energy h (fun t => (f (t/r):ℂ)) (four p A x)
    simp only [Complex.ofReal_re,energy] at hl
    rw [← hl]; exact inner_diff ..
  let L (z : ℝ) := F (-z)
  have he' (p : AddChar G ℂ) :
      |energy (signed h F r (four p A)) x - sample h F r (four p A) x| ≤
      r * (Z F p + Z L (-p)) := by
    rw [signed_element,sample,four_star]
    simp only [ha]
    rw [← mul_sub,abs_mul,abs_of_pos hr]
    apply mul_le_mul_of_nonneg_left _ hr.le
    rw [sub_sub_sub_comm]
    exact (abs_sub ..).trans (add_le_add (hh F p) (hh L (-p)))
  have ht : ∑ p, Z L (-p) ≤ vol G*(D*δ) :=
    (Equiv.sum_comp (Equiv.neg _) (Z L)).le.trans (disc_cross h hy hv hd he)
  have ht' : ∑ p, Z F p ≤ vol G*(D*δ) := disc_cross h hy hu hd he
  refine (Finset.sum_le_sum (fun p _ => he' p)).trans ?_
  rw [← Finset.mul_sum, Finset.sum_add_distrib]
  exact (mul_le_mul_of_nonneg_left (add_le_add ht' ht) hr.le).trans_eq (by ring)

lemma mean_forward (h : IsSelfAdjoint H) (hr : 0 < r) (ha : ∀ i, star (A i) = A i)
    (hy : ∀ i, ‖A i x‖ ≤ D)
    (hu : ∀ i, ‖discrepancy h g r (A i) x‖ ≤ δ)
    (hv : ∀ i, ‖discrepancy h (flipF g) r (A i) x‖ ≤ δ)
    (hd : 0 ≤ D) (he : 0 ≤ δ) (hg : ∀ z, ‖g z‖ ≤ 1) :
    ∑ p : AddChar G ℂ, |r * energy (forward h g r (four p A)) x -
      sample h (fun z => ‖g z‖^2) r (four p A) x| ≤ vol G*(2*r*(2*D*δ+δ^2)) := by
  let Z (f : ℝ → ℂ) (p : AddChar G ℂ) := |‖mult h f r (four p A) x‖^2 -
      ‖diag h (fun t => f (t/r)) (four p A x)‖^2|
  have hh (f : ℝ → ℂ) (p : AddChar G ℂ) :
      |‖mult h f r (four p A) x‖^2 - spect h (four p A x) (fun z => ‖f (z/r)‖^2)| ≤ Z f p := by
    unfold Z; rw [diag_norm]
  have he' (p : AddChar G ℂ) :
      |r * energy (forward h g r (four p A)) x -
        sample h (fun z => ‖g z‖^2) r (four p A) x| ≤ r * (Z g p + Z (flipF g) (-p)) := by
    rw [forward_elem,sample,mult_star,four_star]
    simp only [ha]
    rw [← mul_sub,abs_mul,abs_of_pos hr]
    apply mul_le_mul_of_nonneg_left _ hr.le
    rw [sub_sub_sub_comm]
    refine (abs_sub ..).trans (add_le_add (hh g p) ?_)
    have hl := hh (flipF g) (-p)
    simp only [flipF,Complex.norm_conj] at hl
    exact hl
  have ht : ∑ p, Z (flipF g) (-p) ≤ vol G*(2*D*δ+δ^2) :=
    (Equiv.sum_comp (Equiv.neg _) (Z (flipF g))).le.trans
      (disc_squared h hy hv hd he (fun z => by simpa only [flipF,Complex.norm_conj] using hg (-z)))
  have ht' : ∑ p, Z g p ≤ vol G*(2*D*δ+δ^2) := disc_squared h hy hu hd he hg
  refine (Finset.sum_le_sum (fun p _ => he' p)).trans ?_
  rw [← Finset.mul_sum, Finset.sum_add_distrib]
  exact (mul_le_mul_of_nonneg_left (add_le_add ht' ht) hr.le).trans_eq (by ring)

end Holsm
