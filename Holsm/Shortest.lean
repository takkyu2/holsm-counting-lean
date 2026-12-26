module

public import Holsm.Lattice

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate

namespace Holsm

def spanSize (z : Site) := max z.1.natAbs z.2.natAbs

lemma xy_injective : Function.Injective xy := by
  intro u v h
  exact Prod.ext (Int.cast_injective (congrArg Prod.fst h : (u.1:ℝ)=v.1))
    (Int.cast_injective (congrArg Prod.snd h : (u.2:ℝ)=v.2))

@[simp] lemma xy_zero : xy 0 = 0 := by simp [xy]
@[simp] lemma xy_add (u v : Site) : xy (u+v) = xy u + xy v := by ext <;> simp [xy]
@[simp] lemma xy_sub (u v : Site) : xy (u-v) = xy u - xy v := by ext <;> simp [xy]
@[simp] lemma xy_neg (u : Site) : xy (-u) = -xy u := by ext <;> simp [xy]
@[simp] lemma xy_nsmul (k : ℕ) (u : Site) : xy (k • u) = (k:ℝ) • xy u := by
  ext <;> simp [xy,nsmul_eq_mul]

variable {G : Type} [AddCommGroup G] [Fintype G]
variable {q : Site →+ G} {l : G → Site} {u v : Site} {x y : G} {R : ℝ}

lemma span_size (u : Site) : (spanSize u : ℝ) = ‖xy u‖ := by
  have hh (z : ℤ) : (z.natAbs:ℝ) = |(z:ℝ)| := by
    rw [← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs]
  simp only [spanSize,Nat.cast_max,hh,xy,Prod.norm_def,Real.norm_eq_abs]

omit [Fintype G] in
lemma shortest_exists (h : Function.Surjective q) : ∃ l, Shortest q l := by
  classical
  have hh (x : G) : ∃ n : ℕ, ∃ u, q u = x ∧ spanSize u = n := by
    obtain ⟨z,hz⟩ := h x
    exact ⟨_,z,hz,rfl⟩
  choose l hl he using fun x => Nat.find_spec (hh x)
  refine ⟨l,hl,?_⟩
  intro z
  rw [disp,← span_size,he,← span_size]
  exact Nat.cast_le.mpr (Nat.find_min' (hh (q z)) ⟨z,rfl,rfl⟩)

namespace Shortest

omit [Fintype G] in
lemma zero (s : Shortest q l) : disp l 0 = 0 := by
  have h := s.short 0
  rw [map_zero,xy_zero,norm_zero] at h
  exact norm_eq_zero.mp (le_antisymm h (norm_nonneg _))

omit [Fintype G] in
lemma minus (s : Shortest q l) (x : G) : ‖disp l (-x)‖ = ‖disp l x‖ := by
  have hh (y : G) : ‖disp l (-y)‖ ≤ ‖disp l y‖ := by
    simpa only [disp,map_neg,s.section',xy_neg,norm_neg] using s.short (-l y)
  exact le_antisymm (hh _) (by simpa only [neg_neg] using hh (-x))

omit [Fintype G] in
lemma plus (s : Shortest q l) (x y : G) :
    ‖disp l (x+y)‖ ≤ ‖disp l x‖ + ‖disp l y‖ := by
  have h := s.short (l x+l y)
  rw [map_add,s.section',s.section',xy_add] at h
  exact h.trans (norm_add_le ..)

omit [Fintype G] in
lemma diff (s : Shortest q l) (x y : G) :
    |‖disp l (x+y)‖-‖disp l x‖| ≤ ‖disp l y‖ := by
  have h := s.plus (x+y) (-y)
  rw [add_neg_cancel_right,s.minus] at h
  rw [abs_le]
  constructor <;> linarith [s.plus x y]

end Shortest

omit [Fintype G] in
lemma NoWrap.injective (h : NoWrap q R) (he : q u = q v)
    (hs : ‖xy u‖+‖xy v‖ < R) : u = v := by
  by_contra hn
  have hz := h (u-v) (by rw [map_sub,he,sub_self]) (sub_ne_zero.mpr hn)
  rw [xy_sub] at hz
  exact (not_lt.mpr (hz.trans (norm_sub_le ..))) hs

omit [Fintype G] in
lemma NoWrap.unique (h : NoWrap q R) (s : Shortest q l) (ht : 2*‖xy u‖ < R) :
    l (q u) = u :=
  h.injective (s.section' _) (by change ‖disp l (q u)‖+_ < R; linarith [s.short u])

lemma mem_square : u ∈ squareZ R ↔ ‖xy u‖ ≤ R := by
  have hh (x : ℤ) : -⌊R⌋ ≤ x ↔ -(x:ℝ) ≤ R := by
    rw [← neg_le,Int.le_floor,Int.cast_neg]
  simp only [squareZ,Finset.mem_product,Finset.mem_Icc,hh,Int.le_floor,
    xy,Prod.norm_def,Real.norm_eq_abs,max_le_iff,abs_le,neg_le]

lemma card_square (hr : 0 ≤ R) :
    R^2 ≤ ((squareZ R).card:ℝ) ∧ ((squareZ R).card:ℝ) ≤ (2*R+1)^2 := by
  have h0 := Int.floor_nonneg.mpr hr
  have h : ((squareZ R).card:ℝ) = (2*(⌊R⌋:ℝ)+1)^2 := by
    rw [squareZ,Finset.card_product,Int.card_Icc,← sq,Nat.cast_pow,← Int.cast_natCast,
      Int.toNat_of_nonneg (by omega)]
    push_cast
    ring
  rw [h]
  have hh : 0 ≤ (⌊R⌋:ℝ) := by exact_mod_cast h0
  constructor
  · gcongr
    linarith [Int.lt_floor_add_one R]
  · gcongr
    exact Int.floor_le _

end Holsm
