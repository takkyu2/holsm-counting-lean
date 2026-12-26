module

public import Holsm.Beam

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate

namespace Holsm

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
variable {H Y : Op E} {e f a b R rate err B M : ℝ}
  {ι κ : Type} [Fintype ι] [Fintype κ] {v : ι → E} {A : κ → Op E}
variable {G : Type} [AddCommGroup G] {T : G → Op E} {k p : AddChar G ℂ}
variable {D l u : ℝ}

/-- One layer of alternatives. Bounds on the raising side are pointwise;
those on the lowering side sum over all alternatives in this layer. -/
structure Layer (H Y : Op E) (T : G → Op E) (p : AddChar G ℂ)
    (A : κ → Op E) (a b M R rate err : ℝ) : Prop where
  inc : ∀ j, ∀ l u : ℝ, ∀ x ∈ levels H (Icc l u), A j x ∈ levels H (Icc (l+a) (u+b))
  move : ∀ j k, ∀ x ∈ momentum T k, A j x ∈ momentum T (k+p)
  back : ∀ j, ∀ y ∈ levels H (Iic M), star (A j) y ∈ levels H (Iic M)
  total : ∀ y ∈ levels H (Iic M), ∑ j, ‖star (A j) y‖^2 ≤ R*‖y‖^2
  raised : ∀ j, ∀ x ∈ levels H (Iic M), ‖A j x‖^2 ≤ R*‖x‖^2
  push : ∀ j, ∀ x ∈ levels H (Iic M), rate*‖Y x‖^2 ≤ ‖Y (A j x)‖^2 + err*‖x‖^2

def Restricted (H : Op E) (T : G → Op E) (v : ι → E) (k : AddChar G ℂ)
    (l u : ℝ) : Prop :=
  ∀ i, v i ∈ inWindow H T k (Icc l u)

omit [FiniteDimensional ℂ E] [Fintype ι] in
lemma Restricted.upper (h : Restricted H T v k l u) (hu : u ≤ M) (i) :
    v i ∈ levels H (Iic M) := levels_mono H (I:=Icc l u) (fun _ hx => hx.2.trans hu) (h i).1

omit [Fintype ι] in
lemma Layer.restrict (h : Layer H Y T p A a b M R rate err) (hv : Restricted H T v k l u) :
    Restricted H T (extend A v) (k+p) (l+a) (u+b) :=
  fun i => ⟨h.inc _ _ _ _ (hv i.2).1,h.move _ _ _ (hv i.2).2⟩

lemma Layer.estimates (h : Layer H Y T p A a b M R rate err) (hv : Restricted H T v k l u)
    (hu : u ≤ M) (hs : Bessel H M v B) (hb : 0 ≤ B) :
    Bessel H M (extend A v) (R*B) ∧
    powerSum (extend A v) ≤ Fintype.card κ * (R * powerSum v) ∧
    Fintype.card κ * (rate * score Y v) ≤
      score Y (extend A v) + Fintype.card κ * (err * powerSum v) :=
  ⟨hs.grow hb h.back h.total,powerSum_extend (fun _ j => h.raised _ _ (hv.upper hu j)),
    score_extend fun _ j => h.push _ _ (hv.upper hu j)⟩

omit [FiniteDimensional ℂ E] [Fintype ι] in
lemma Restricted.incl (h : Restricted H T v k l u) {l' u' : ℝ} (hl : l' ≤ l) (hu : u ≤ u') :
    Restricted H T v k l' u' :=
  fun i => ⟨levels_mono H (Icc_subset_Icc hl hu) (h i).1,(h i).2⟩

omit [Fintype ι] in
lemma Restricted.low (h : Restricted H T v k l u) (hh : IsSelfAdjoint H)
    (ht : ∀ z, Commute (T z) H) (e : ℝ) :
    Restricted H T (fun i => proj hh (Iic e) (v i)) k l e := by
  intro i
  refine ⟨?_,proj_momentum hh ht _ (h i).2⟩
  apply levels_of_orth hh
  intro j hj
  by_cases ht' : ev hh j ≤ e
  · exact levels_orth hh (proj_compat hh (Iic e) (h i).1) (apply_basis hh j)
      (fun hc => hj ⟨hc.1,ht'⟩)
  exact levels_orth hh (proj_mem hh (Iic e) _) (apply_basis hh j) ht'

omit [Fintype ι] in
lemma Restricted.high (h : Restricted H T v k l u) (hh : IsSelfAdjoint H)
    (ht : ∀ z, Commute (T z) H) (he : f ≤ e) (hu : u < M) (i : ι) :
    proj hh (Iic e)ᶜ (v i) ∈ inWindow H T k (Ioo f M) :=
  ⟨proj_remainder hh (h i).1 (fun _ hx hx' => ⟨he.trans_lt (lt_of_not_ge hx'),hx.2.trans_lt hu⟩),
    proj_momentum hh ht _ (h i).2⟩

structure Budget (R rate err D : ℝ) : Prop where
  one : 1 ≤ D
  cost : 0 ≤ R
  loss : 0 ≤ err
  pos : 0 < rate
  ample : 4*R + 1 ≤ rate * D

lemma Budget.step (h : Budget R rate err D) {X X' Y' W Z : ℝ} {n : ℕ}
    (hw : 0 ≤ W) (hz : 0 ≤ Z)
    (hX : rate*X ≤ 2*X' + 2*(R*Z) + err*W)
    (hY : Y' ≤ R*W)
    (hi : X' ≤ D^n * (err*Y' + R*Z)) :
    X ≤ D^(n+1) * (err*W + Z) := by
  have he := h.loss
  have hr := h.cost
  have hd := zero_le_one.trans h.one
  have hd' : 1 ≤ D^n := one_le_pow₀ h.one
  have hi' : X' ≤ D^n * (R*(err*W+Z)) :=
    hi.trans (mul_le_mul_of_nonneg_left (by linear_combination err*hY) (by positivity))
  apply le_of_mul_le_mul_left _ h.pos
  calc
    _ ≤ D^n * ((4*R+1)*(err*W+Z)) := by
      have ht : 2*(R*Z) + err*W ≤ D^n * (2*(R*Z) + err*W) :=
        le_mul_of_one_le_left (by positivity) hd'
      have hg : 0 ≤ D^n * (2*R*err*W+Z) := by positivity
      linear_combination hX + 2*hi' + ht + hg
    _ ≤ D^n * ((rate*D)*(err*W+Z)) := by gcongr; exact h.ample
    _ = _ := by rw [pow_succ]; ring

end Holsm
