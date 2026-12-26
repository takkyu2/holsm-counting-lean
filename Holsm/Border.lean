module

public import Holsm.LineBoundary

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate

namespace Holsm

variable {G : Type} [AddCommGroup G] [Fintype G]
variable {q : Site →+ G} {l l' : G → Site} {x : G} {u v w : Site} {R D : ℝ}

open Classical in
/-- Sites where some displacement of size at most R leaves the domain. -/
def border (S : Finset Site) (R : ℝ) :=
  S.filter fun z => ∃ t : Site, ‖xy t‖ ≤ R ∧ z+t ∉ S

lemma in_border {S : Finset Site} :
    u ∈ border S R ↔ u ∈ S ∧ ∃ t : Site, ‖xy t‖ ≤ R ∧ u+t ∉ S := by
  classical
  exact Finset.mem_filter

namespace Nearest

lemma shift_loss (a : Nearest q l) (h : ∀ z ∈ region l, ‖xy z‖ ≤ D)
    (hz : ‖xy u‖ ≤ R) : ((lost (region l) u).card:ℝ) ≤ 2*R*(2*D+1) := by
  let S := region l
  have hx : (u.1.natAbs:ℝ) ≤ R := (Nat.cast_le.mpr (le_max_left _ _)
    : (u.1.natAbs:ℝ) ≤ (spanSize u:ℝ)) |>.trans ((span_size u).trans_le hz)
  have hy : (u.2.natAbs:ℝ) ≤ R := (Nat.cast_le.mpr (le_max_right _ _)
    : (u.2.natAbs:ℝ) ≤ (spanSize u:ℝ)) |>.trans ((span_size u).trans_le hz)
  have he : u.1 • ((1,0):Site) + u.2 • ((0,1):Site) = u := by
    ext <;> simp
  have hh := (lost_add S _ _).trans (Nat.add_le_add
    (lost_mul S ((1,0):Site) u.1) (lost_mul S ((0,1):Site) u.2))
  rw [he] at hh
  refine (Nat.cast_le.mpr hh).trans ?_
  push_cast
  rw [two_mul,add_mul]
  have hr := le_trans (Nat.cast_nonneg (α:=ℝ) _) hx
  exact add_le_add (mul_le_mul hx (a.upper_x h) (by positivity) hr)
    (mul_le_mul hy (a.upper_y h) (by positivity) hr)

theorem border_bound (a : Nearest q l) (h : ∀ z ∈ region l, ‖xy z‖ ≤ D) (hr : 0 ≤ R) :
    ((border (region l) R).card:ℝ) ≤ 8*R*(2*D+1) := by
  let n := ⌊R⌋
  let P : Finset ℤ := {-n,n}
  have hn : 0 ≤ n := Int.floor_nonneg.mpr hr
  have hc : P.card ≤ 2 := by
    unfold P
    exact (Finset.card_insert_le ..).trans (by simp)
  have hP (k : ℤ) (hk : k ∈ P) : k ∈ Finset.Icc (-n) n := by
    simp only [P,Finset.mem_insert,Finset.mem_singleton] at hk
    rw [Finset.mem_Icc]
    omega
  have sub : border (region l) R ⊆ (P ×ˢ P).biUnion (lost (region l)) := by
    intro z hz
    obtain ⟨hs,t,ht,hf⟩ := in_border.mp hz
    have hu := Finset.mem_product.mp (mem_square.mpr ht)
    by_contra hb
    apply hf
    refine a.rectangle (r:=n) z ?_ (Finset.mem_Icc.mp hu.1) (Finset.mem_Icc.mp hu.2)
    intro i hi j hj
    by_contra he
    exact hb (Finset.mem_biUnion.mpr ⟨(i,j),Finset.mem_product.mpr ⟨hi,hj⟩,
      Finset.mem_filter.mpr ⟨hs,he⟩⟩)
  have hd : 0 ≤ D := (norm_nonneg _).trans (h _ (a.owns 0))
  refine (Nat.cast_le.mpr ((Finset.card_le_card sub).trans Finset.card_biUnion_le)).trans ?_
  rw [Nat.cast_sum]
  refine (Finset.sum_le_card_nsmul _ _ (2*R*(2*D+1)) ?_).trans ?_
  · intro z hz
    obtain ⟨hx,hy⟩ := Finset.mem_product.mp hz
    exact a.shift_loss h (mem_square.mp (Finset.mem_product.mpr ⟨hP _ hx,hP _ hy⟩))
  · rw [nsmul_eq_mul,Finset.card_product]
    have ht : ((P.card*P.card:ℕ):ℝ) ≤ 4 := by exact_mod_cast Nat.mul_le_mul hc hc
    exact (mul_le_mul_of_nonneg_right ht (by positivity : 0 ≤ 2*R*(2*D+1))).trans_eq (by ring)

end Nearest

end Holsm
