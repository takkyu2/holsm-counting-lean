module

public import Holsm.SpinTorus

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate
open Classical

namespace Holsm

namespace Spin

variable {σ I G : Type} [Fintype σ] [DecidableEq σ] [Fintype I] [DecidableEq I]
variable [AddCommGroup G] [Fintype G] [DecidableEq G]

omit [Fintype σ] [DecidableEq σ] [Fintype G] [DecidableEq G] in
lemma pull_add (z w : G) (x : G → σ) : pull w (pull z x) = pull (z+w) x :=
  funext fun i => congrArg x (add_assoc z w i).symm

omit [Fintype σ] [DecidableEq σ] [Fintype G] [DecidableEq G] in
@[simp] lemma pull_zero (x : G → σ) : pull 0 x = x := by funext i; simp [pull]

omit [Fintype σ] [DecidableEq σ] [Fintype G] [DecidableEq G] in
lemma pulled (z : G) (x y : G → σ) : x = pull z y ↔ y = pull (-z) x := by
  constructor <;> rintro rfl <;> simp [pull_add]

omit [Fintype σ] [DecidableEq G] in
lemma shift_entry (z : G) (x y : G → σ) :
    shiftMatrix σ z x y = if y = pull z x then 1 else 0 := rfl

lemma shift_left (z : G) (A : Matrix (G → σ) (G → σ) ℂ) (x y : G → σ) :
    (shiftMatrix σ z * A) x y = A (pull z x) y := by
  simp [Matrix.mul_apply,shift_entry]

lemma shift_right (z : G) (A : Matrix (G → σ) (G → σ) ℂ) (x y : G → σ) :
    (A * shiftMatrix σ z) x y = A x (pull (-z) y) := by
  simp only [Matrix.mul_apply,shift_entry,pulled z y]
  simp

lemma shift_mul (σ : Type) [Fintype σ] [DecidableEq σ] (z w : G) :
    shiftMatrix σ z * shiftMatrix σ w = shiftMatrix σ (z+w) := by
  ext x y
  rw [shift_left,shift_entry,pull_add,shift_entry]

omit [Fintype σ] [DecidableEq G] in
lemma shift_star (σ : Type) [DecidableEq σ] (z : G) :
    star (shiftMatrix σ z) = shiftMatrix σ (-z) := by
  ext x y
  simp [Matrix.star_apply,shift_entry,pulled z x y]

lemma rep (σ G : Type) [Fintype σ] [DecidableEq σ]
    [AddCommGroup G] [Fintype G] [DecidableEq G] : Translations (U σ (G:=G)) := by
  have h₀ : U σ (0:G) = 1 := by
    have he : shiftMatrix σ (0:G) = 1 := by
      ext x y
      simp [shift_entry,Matrix.one_apply,eq_comm]
    rw [U,he,map_one]
  have hm (z w : G) : U σ (z+w) = U σ z * U σ w := by
    rw [U,← shift_mul,map_mul]
    rfl
  have hs (z : G) : star (U σ z) = U σ (-z) := by rw [U,← map_star,shift_star];rfl
  refine ⟨fun z => ?_,h₀,hm⟩
  exact ⟨by rw [hs,← hm,neg_add_cancel,h₀],by rw [hs,← hm,add_neg_cancel,h₀]⟩

def shiftBy (z : G) (f : I ↪ G) : I ↪ G :=
  f.trans (Equiv.addLeft z).toEmbedding

omit [Fintype σ] [DecidableEq σ] [Fintype G] [DecidableEq G] [Fintype I] [DecidableEq I] in
lemma pull_spectators (z : G) (f : I ↪ G) (x y : G → σ) :
    spectators f (pull z x) (pull z y) ↔ spectators (shiftBy z f) x y := by
  constructor
  · intro h i hi
    have he := h (-z+i) (by
      rintro ⟨j,hj⟩
      apply hi
      exact ⟨j,by change z+f j = _; rw [hj]; abel⟩)
    simpa [pull] using he
  · intro h i hi
    exact h (z+i) (by rintro ⟨j,hj⟩;exact hi ⟨j,add_left_cancel hj⟩)

lemma shift_onSites (z : G) (f : I ↪ G) (B : Op (Spins σ I)) :
    U σ z * onSites σ f B = onSites σ (shiftBy z f) B * U σ z := by
  have he (A : Matrix (I → σ) (I → σ) ℂ) :
      shiftMatrix σ z * amplify f A = amplify (shiftBy z f) A * shiftMatrix σ z := by
    ext x y
    rw [shift_left,shift_right,entry,entry]
    have hh := pull_spectators z f x (pull (-z) y)
    rw [pull_add,neg_add_cancel,pull_zero] at hh
    rw [hh]
    have hu : pull (-z) y ∘ shiftBy z f = y ∘ f := by
      funext i
      change y (-z+(z+f i)) = _
      simp
    rw [hu]
    rfl
  rw [U,onSites_eq,onSites_eq,← map_mul,← map_mul,he]

end Spin

end Holsm
