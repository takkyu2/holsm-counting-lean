module

public import Holsm.Rows

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate

namespace Holsm

/-- Number of sites lost by a fixed translation. -/
def lost (s : Finset Site) (v : Site) := s.filter fun z => z+v ∉ s

lemma lost_add (s : Finset Site) (u v : Site) :
    (lost s (u+v)).card ≤ (lost s u).card + (lost s v).card := by
  have hh : lost s (u+v) ⊆ lost s u ∪ (lost s v).image (·-u) := by
    intro z hz
    obtain ⟨hs,ht⟩ := Finset.mem_filter.mp hz
    rw [← add_assoc] at ht
    by_cases h : z+u ∈ s
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨z+u,Finset.mem_filter.mpr ⟨h,ht⟩,add_sub_cancel_right ..⟩)
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hs,h⟩)
  exact (Finset.card_le_card hh).trans ((Finset.card_union_le ..).trans
    (Nat.add_le_add_left Finset.card_image_le _))

lemma lost_neg (s : Finset Site) (v : Site) :
    (lost s (-v)).card ≤ (lost s v).card := by
  have hh : (s.filter fun z => z+v ∈ s).card ≤ (s.filter fun z => z+ -v ∈ s).card := by
    refine Finset.card_le_card_of_injOn (·+v) ?_ (add_left_injective v).injOn
    intro z hz
    obtain ⟨hs,ht⟩ := Finset.mem_filter.mp hz
    exact Finset.mem_filter.mpr ⟨ht,by rw [add_neg_cancel_right]; exact hs⟩
  have h₁ := Finset.card_filter_add_card_filter_not (s:=s) (fun z => z+v ∈ s)
  have h₂ := Finset.card_filter_add_card_filter_not (s:=s) (fun z => z+ -v ∈ s)
  unfold lost
  omega

lemma lost_mul (s : Finset Site) (v : Site) (n : ℤ) :
    (lost s (n • v)).card ≤ n.natAbs * (lost s v).card := by
  have hh (k : ℕ) : (lost s (k • v)).card ≤ k*(lost s v).card := by
    induction k with
    | zero => simp [lost]
    | succ k ih =>
      rw [succ_nsmul,Nat.succ_mul]
      exact (lost_add s _ _).trans (Nat.add_le_add_right ih _)
  rcases n with k|k
  · simpa using hh k
  · rw [show Int.negSucc k = -((k+1:ℕ):ℤ) by omega,neg_smul,Nat.cast_smul_eq_nsmul]
    exact (lost_neg ..).trans (hh (k+1))

variable {G : Type} [AddCommGroup G] [Fintype G]
variable {q : Site →+ G} {l l' : G → Site} {x : G} {u v w : Site} {R D : ℝ}

namespace Nearest

lemma upper_x (a : Nearest q l) (h : ∀ z ∈ region l, ‖xy z‖ ≤ D) :
    ((lost (region l) (1,0)).card:ℝ) ≤ 2*D+1 := by
  have hd : 0 ≤ D := (norm_nonneg _).trans (h _ (a.owns 0))
  have h₀ : 0 ≤ ⌊D⌋ := Int.floor_nonneg.mpr hd
  have hb : (lost (region l) (1,0)).card ≤ (Finset.Icc (-⌊D⌋) ⌊D⌋).card := by
    refine Finset.card_le_card_of_injOn Prod.snd ?_ ?_
    · intro z hz
      exact (Finset.mem_product.mp (mem_square.mpr (h z (Finset.mem_filter.mp hz).1))).2
    · intro i hi j hj e
      have hi' := Finset.mem_filter.mp hi
      have hj' := Finset.mem_filter.mp hj
      change i.2 = j.2 at e
      rcases lt_trichotomy i.1 j.1 with he|he|he
      · exact (hi'.2 (a.segment hi'.1 hj'.1
          ⟨by simp,by simp⟩ ⟨by simp;omega,by simpa using e.le⟩ (.inr e))).elim
      · exact Prod.ext he e
      · exact (hj'.2 (a.segment hj'.1 hi'.1
          ⟨by simp,by simp⟩ ⟨by simp;omega,by simpa using e.ge⟩ (.inr e.symm))).elim
  refine (Nat.cast_le.mpr hb).trans ?_
  rw [Int.card_Icc,← Int.cast_natCast,Int.toNat_of_nonneg (by omega)]
  push_cast
  linarith [Int.floor_le D]

lemma upper_y (a : Nearest q l) (h : ∀ z ∈ region l, ‖xy z‖ ≤ D) :
    ((lost (region l) (0,1)).card:ℝ) ≤ 2*D+1 := by
  have hd : 0 ≤ D := (norm_nonneg _).trans (h _ (a.owns 0))
  have h₀ : 0 ≤ ⌊D⌋ := Int.floor_nonneg.mpr hd
  have hb : (lost (region l) (0,1)).card ≤ (Finset.Icc (-⌊D⌋) ⌊D⌋).card := by
    refine Finset.card_le_card_of_injOn Prod.fst ?_ ?_
    · intro z hz
      exact (Finset.mem_product.mp (mem_square.mpr (h z (Finset.mem_filter.mp hz).1))).1
    · intro i hi j hj e
      have hi' := Finset.mem_filter.mp hi
      have hj' := Finset.mem_filter.mp hj
      change i.1 = j.1 at e
      rcases lt_trichotomy i.2 j.2 with he|he|he
      · exact (hi'.2 (a.segment hi'.1 hj'.1
          ⟨by simp,by simp⟩ ⟨by simpa using e.le,by simp;omega⟩ (.inl e))).elim
      · exact Prod.ext e he
      · exact (hj'.2 (a.segment hj'.1 hi'.1
          ⟨by simp,by simp⟩ ⟨by simpa using e.ge,by simp;omega⟩ (.inl e.symm))).elim
  refine (Nat.cast_le.mpr hb).trans ?_
  rw [Int.card_Icc,← Int.cast_natCast,Int.toNat_of_nonneg (by omega)]
  push_cast
  linarith [Int.floor_le D]

end Nearest

end Holsm
