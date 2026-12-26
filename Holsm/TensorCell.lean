module

public import Holsm.Definitions

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate
open Classical

namespace Holsm

namespace Spin

variable {I J K σ : Type} {f : I ↪ J} {g : J ↪ K} {x y : K → σ}

lemma outside_nested (f : I ↪ J) (g : J ↪ K) (x y : K → σ) :
    spectators (f.trans g) x y ↔ spectators g x y ∧ spectators f (x ∘ g) (y ∘ g) := by
  constructor
  · intro h
    constructor
    · exact fun k hk => h k (by rintro ⟨i,rfl⟩; exact hk ⟨f i,rfl⟩)
    · intro j hj
      exact h (g j) (by rintro ⟨i,he⟩; exact hj ⟨i,g.injective he⟩)
  · rintro ⟨hg,hf⟩ k hk
    by_cases hx : k ∈ Set.range g
    · obtain ⟨j,rfl⟩ := hx
      exact hf j (by rintro ⟨i,rfl⟩; exact hk ⟨i,rfl⟩)
    exact hg k hx

lemma nested (f : I ↪ J) (g : J ↪ K) (A : Matrix (I → σ) (I → σ) ℂ) :
    amplify g (amplify f A) = amplify (f.trans g) A := by
  ext x y
  simp only [entry,outside_nested]
  by_cases h : spectators g x y
  · simp only [h,ite_true,true_and]; rfl
  simp [h]

/-- Off the two images, an intermediate configuration has to agree
with both endpoints. On either image its values are forced by the
opposite observable. -/
lemma paired (f : I ↪ K) (g : J ↪ K) (h : ∀ i j, f i ≠ g j)
    (x y : K → σ) (u : I → σ) :
    spectators g (splice f x u) y ↔ u = y ∘ f ∧
      ∀ k ∉ Set.range f, k ∉ Set.range g → x k = y k := by
  constructor
  · intro ht
    refine ⟨?_,fun k hf hg => ((outside f x u) _ hf).symm.trans (ht _ hg)⟩
    ext i
    rw [← congrFun (inside f x u) i]
    exact ht (f i) (by rintro ⟨j,hj⟩; exact h _ _ hj.symm)
  · rintro ⟨rfl,ht⟩ k hg
    by_cases hk : k ∈ Set.range f
    · obtain ⟨i,rfl⟩ := hk
      exact congrFun (inside f x (y ∘ f)) i
    exact ((outside f x (y ∘ f)) _ hk).trans (ht k hk hg)

variable [Fintype σ] [DecidableEq σ]
variable [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype K] [DecidableEq K]

omit [DecidableEq J] in
lemma product (f : I ↪ K) (g : J ↪ K) (h : ∀ i j, f i ≠ g j)
    (A : Matrix (I → σ) (I → σ) ℂ) (B : Matrix (J → σ) (J → σ) ℂ) (x y : K → σ) :
    (amplify f A * amplify g B) x y =
    if ∀ k ∉ Set.range f, k ∉ Set.range g → x k = y k then
      A (x ∘ f) (y ∘ f) * B (x ∘ g) (y ∘ g) else 0 := by
  have he (u) : splice f x u ∘ g = x ∘ g := by
    ext j
    exact (outside f x u) (g j) (by rintro ⟨i,hi⟩; exact h i j hi)
  rw [row_expand,Finset.sum_eq_single (y ∘ f)]
  · simp only [entry,paired f g h,he,true_and]
    split <;> simp
  · intro u _ hu
    simp [entry,paired f g h,hu]
  · simp

omit [DecidableEq J] in
lemma separated (f : I ↪ K) (g : J ↪ K) (h : ∀ i j, f i ≠ g j)
    (A : Matrix (I → σ) (I → σ) ℂ) (B : Matrix (J → σ) (J → σ) ℂ) :
    Commute (amplify f A) (amplify g B) := by
  unfold Commute SemiconjBy
  ext x y
  rw [product f g h,product g f (fun j i => (h i j).symm),mul_comm]
  congr 1
  exact propext ⟨fun u k a b => u k b a,fun u k a b => u k b a⟩

end Spin

end Holsm
