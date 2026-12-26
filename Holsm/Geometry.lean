module

public import Holsm.Cone

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate

namespace Holsm

/-- Length coordinate read modulo L. -/
def Near (L J x y : ℝ) : Prop :=
  |x-y| ≤ J ∨ x+L-y ≤ J ∨ y+L-x ≤ J

def front (L u x : ℝ) : Prop := x < L/8+u ∨ 7*L/8+u ≤ x
def back (L x : ℝ) : Prop := 3*L/8 ≤ x ∧ x < 5*L/8
def strip (L u x : ℝ) : Prop := u ≤ x ∧ x < L/2
def first (L u x : ℝ) : Prop := u ≤ x ∧ x < 3*L/16+u
def last (L x : ℝ) : Prop := L/4 ≤ x ∧ x < L/2
def bridge (L u x : ℝ) : Prop := 3*L/16+u ≤ x ∧ x < L/4
def edge (u x : ℝ) : Prop := x < u
def margin (L x : ℝ) : ℝ := min (min x (L-x)) |x-L/2| - L/16

variable {L J x y u z : ℝ}

lemma margin_le (_hL : 0 < L) (_hx : x ∈ Ico 0 L) (hy : y ∈ Ico 0 L)
    (h : Near L J x y) : margin L x ≤ margin L y + J := by
  have h₁ : min (min x (L-x)) |x-L/2| ≤ x :=
    (min_le_left ..).trans (min_le_left ..)
  have h₂ : min (min x (L-x)) |x-L/2| ≤ L-x :=
    (min_le_left ..).trans (min_le_right ..)
  have h₃ : min (min x (L-x)) |x-L/2| ≤ |x-L/2| := min_le_right ..
  have h₄ : 0 ≤ min (min y (L-y)) |y-L/2| :=
    le_min (le_min hy.1 (sub_nonneg.mpr hy.2.le)) (abs_nonneg _)
  unfold margin
  rcases h with h|h|h
  · have hh := abs_le.mp h
    have hl : |x-L/2| ≤ |y-L/2|+J := by
      rw [abs_le]
      constructor <;> linarith [le_abs_self (y-L/2),neg_le_abs (y-L/2)]
    have hb : min (min x (L-x)) |x-L/2| - J ≤ min (min y (L-y)) |y-L/2| := by
      rw [le_min_iff,le_min_iff]
      exact ⟨⟨by linarith,by linarith⟩,by linarith⟩
    linarith
  · linarith [hy.2]
  · linarith [hy.1]

lemma near_inside (hJ : 64*J ≤ L) (_hx : x ∈ Ico 0 L) (hy : y ∈ Ico 0 L)
    (hu : u ∈ Icc 0 (L/32)) (hm : 0 < margin L x) (h : Near L J x y) :
    strip L u y ↔ strip L u x := by
  unfold margin at hm
  rw [sub_pos,lt_min_iff,lt_min_iff,lt_abs] at hm
  rcases hm with ⟨⟨ha,hb⟩,hd⟩
  rcases h with h|h|h
  · obtain ⟨h₁,h₂⟩ := abs_le.mp h
    rcases hd with hd|hd
    · exact iff_of_false (fun hs => by linarith [hs.2]) (fun hs => by linarith [hs.2])
    · exact iff_of_true ⟨by linarith [hu.2],by linarith⟩ ⟨by linarith [hu.2],by linarith⟩
  · linarith [hy.2]
  · linarith [hy.1]

lemma outside (hL : 0 < L) (_hx : x ∈ Ico 0 L) (hu : u ∈ Icc 0 (L/32))
    (hf : ¬front L u x) (hb : ¬back L x) : L/32 ≤ margin L x := by
  unfold front at hf
  unfold back at hb
  unfold margin
  push Not at hf hb
  rw [le_sub_iff_add_le,le_min_iff,le_min_iff,le_abs]
  refine ⟨⟨by linarith [hu.1],by linarith [hu.2]⟩,?_⟩
  by_cases ht : 3*L/8 ≤ x
  · exact Or.inl (by linarith [hb ht])
  · exact Or.inr (by linarith)

lemma seam_disjoint (hL : 0 < L) (hu : u ∈ Icc 0 (L/32))
    (hf : front L u x) (hb : back L x) : False := by
  rcases hf with hf|hf <;> linarith [hu.1,hu.2,hb.1,hb.2]

lemma front_remote (hL : 0 < L) (hJ : 64*J ≤ L) (hx : x ∈ Ico 0 L)
    (hu : u ∈ Icc 0 (L/32)) (hf : front L u x)
    (hy : 3*L/16 ≤ y ∧ y ≤ 5*L/8) : ¬ Near L J x y := by
  rintro (h|h|h)
  · rcases hf with hf|hf <;> linarith [hu.1,hu.2,hy.1,hy.2,(abs_le.mp h).1,(abs_le.mp h).2]
  · linarith [hx.1,hy.2]
  · linarith [hx.2,hy.1]

lemma back_remote (hL : 0 < L) (hJ : 64*J ≤ L) (hb : back L x)
    (hy : 0 ≤ y ∧ y ≤ 9*L/32) : ¬ Near L J x y := by
  rintro (h|h|h)
  · linarith [hb.1,hy.2,(abs_le.mp h).2]
  · linarith [hb.1,hy.2]
  · linarith [hb.2,hy.1]

lemma front_translate (hL : 0 < L) (hu : u ∈ Icc 0 (L/32))
    (hx : x ∈ Ico 0 L) (hy : y ∈ Ico 0 L) (he : y = x+u ∨ y = x+u-L) :
    front L u y ↔ front L 0 x := by
  unfold front
  rcases he with he|he
  · constructor <;> rintro (hh|hh)
    · left; linarith
    · right; linarith
    · left; linarith
    · right; linarith
  · exact iff_of_true (Or.inl (by linarith [hx.2])) (Or.inr (by linarith [hu.2,hy.1]))

lemma first_translate (hL : 0 < L) (hu : u ∈ Icc 0 (L/32))
    (hx : x ∈ Ico 0 L) (hy : y ∈ Ico 0 L) (he : y = x+u ∨ y = x+u-L) :
    first L u y ↔ first L 0 x := by
  unfold first
  rcases he with he|he
  · constructor <;> rintro ⟨_,_⟩ <;> constructor <;> linarith
  · exact iff_of_false (fun h => by linarith [h.1,hx.2]) (fun h => by linarith [hu.2,hy.1,h.2])

end Holsm
