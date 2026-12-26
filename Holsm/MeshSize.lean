module

public import Holsm.Gradient

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate

namespace Holsm

variable {G : Type} [AddCommGroup G] [Fintype G]
variable {q : Site →+ G} {l : G → Site} {u v : Site} {x y : G} {R : ℝ}
variable {a : Plane} {r : ℝ}


namespace Shortest

lemma leakage (s : Shortest q l) (hr : 1 ≤ R)
    (hd : 2*(R+2) < breadth (disp l)/25) (a : Plane) (hp : 0 < r) :
    r^2 * ∑ p ∈ (mesh (disp l) a r)ᶜ, ‖four p (modulated l a R)‖^2 ≤ 200*R^2 := by
  let f := modulated l a R
  let d (p : AddChar G ℂ) (z : Site) := ‖p (q z)-phase (pairing a (xy z)) 1‖
  let w (p : AddChar G ℂ) := ‖four p f‖^2
  have hh (p : AddChar G ℂ) (h : p ∉ mesh (disp l) a r) :
      r^2 ≤ 4*(d p e₁^2+d p e₂^2) := by
    obtain ⟨z,hz,_,ht⟩ := s.reciprocal p a
    have hu : r ≤ ‖z-a‖ := le_of_not_ge fun h' => h (mesh_iff.mpr ⟨z,hz,h'⟩)
    have h₁ : r ≤ 2*max (d p e₁) (d p e₂) := by
      simpa [d,pairing,axis,north] using hu.trans ht
    refine (pow_le_pow_left₀ hp.le h₁ 2).trans ?_
    rw [mul_pow]
    rcases le_total (d p e₁) (d p e₂) with he|he
    · rw [max_eq_right he]; nlinarith [sq_nonneg (d p e₁)]
    · rw [max_eq_left he]; nlinarith [sq_nonneg (d p e₂)]
  rw [Finset.mul_sum]
  calc
    _ ≤ ∑ p ∈ (mesh (disp l) a r)ᶜ, 4*(d p e₁^2+d p e₂^2)*w p :=
      Finset.sum_le_sum fun p h =>
        mul_le_mul_of_nonneg_right (hh p (Finset.mem_compl.mp h)) (sq_nonneg _)
    _ ≤ ∑ p, 4*(d p e₁^2+d p e₂^2)*w p :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (by intros; unfold w; positivity)
    _ ≤ _ := by
      simp only [mul_assoc,add_mul,Finset.sum_add_distrib,← Finset.mul_sum]
      have he : ∑ p, d p e₁^2 * w p ≤ 25*R^2 :=
        s.moment (by simp) hr hd a
      have hn : ∑ p, d p e₂^2 * w p ≤ 25*R^2 :=
        s.moment (by simp) hr hd a
      linarith only [he,hn]

lemma many (s : Shortest q l) (a : Plane) (hr : 0 < r)
    (hu : 1 ≤ R) (hd : 2*(R+2) < breadth (disp l)/25) (he : r*R = 100000) :
    vol G * r^2 / 10^20 ≤ ((mesh (disp l) a r).card:ℝ) := by
  let f (p : AddChar G ℂ) := ‖four p (modulated l a R)‖^2
  let m := mesh (disp l) a r
  have hh : r^2 * R^2 = 100000^2 := by rw [← mul_pow,he]
  have hh' : r^2 * R^4 = 100000^2 * R^2 := by rw [← hh];ring
  have lo : R^4/320000 ≤ ∑ p ∈ m, f p := by
    have ha : R^4/160000 ≤ ∑ p, f p := s.mass a hu (by linarith)
    rw [← Finset.sum_add_sum_compl m] at ha
    have hb : r^2 * ∑ p ∈ mᶜ, f p ≤ 200*R^2 := s.leakage hu hd a hr
    apply le_of_mul_le_mul_left _ (pow_pos hr 2)
    linarith only [mul_le_mul_of_nonneg_left ha (sq_nonneg r),hb,hh',sq_nonneg R]
  have hv := vol_pos G
  have hi : vol G * (R^4/320000) ≤ (m.card:ℝ) * (81 * R^6) := by
    refine (mul_le_mul_of_nonneg_left lo hv.le).trans ?_
    rw [Finset.mul_sum,← nsmul_eq_mul]
    exact Finset.sum_le_card_nsmul _ _ _ fun p _ => s.peak a hu p
  have hp : 0 < R := by linarith
  apply le_of_mul_le_mul_left _ (show 0 < 81*R^6 by positivity)
  calc
    _ = (81*100000^2/10^20)*(vol G * R^4) := by rw [← hh]; ring
    _ ≤ vol G * (R^4/320000) := by
      rw [show vol G * (R^4/320000) = (1/320000)*(vol G*R^4) by ring]
      exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    _ ≤ _ := hi.trans_eq (mul_comm ..)

/-- Every (possibly skew or elongated) finite quotient with periods ≥ 3
has all the metric and reciprocal-grid properties used in the proofs. -/
theorem grid (s : Shortest q l) (hn : NoWrap q 3) {J : ℝ} (hj : 10^20 ≤ J) :
    Grid (disp l) J := by
  have hj₀ : 0 < J := by linarith
  refine ⟨by linarith,s.zero,s.minus,s.plus,⟨q e₁,?_⟩,⟨q e₂,?_⟩,s.zone,?_,?_,?_⟩
  · rw [disp,hn.unique s (by norm_num),xy_e₁]
  · rw [disp,hn.unique s (by norm_num),xy_e₂,north]
  · intro x r hr
    refine (s.upper x hr).trans ?_
    calc
      _ ≤ 4*(1+r)^2 := by nlinarith
      _ ≤ _ := by gcongr; linarith
  · intro x r hr he
    refine le_trans ?_ (s.lower x (by linarith) he)
    gcongr;linarith
  · intro a r hr he
    have hb := breadth_pos (disp l)
    have hp := lt_of_lt_of_le (div_pos hj₀ hb) hr
    let R := 100000/r
    have hR : 1 ≤ R := (le_div_iff₀ hp).mpr (by linarith)
    have heq : r*R = 100000 := mul_div_cancel₀ _ hp.ne'
    have hd : 2*(R+2) < breadth (disp l)/25 := by
      apply lt_of_mul_lt_mul_left _ hp.le
      linarith [(div_le_iff₀ hb).mp hr]
    refine le_trans ?_ (s.many a hp hR hd heq)
    have hv := vol_pos G
    gcongr

end Shortest

end Holsm
