module

public import Holsm.Border

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate

namespace Holsm

variable {G : Type} [AddCommGroup G] [Fintype G]
variable {q : Site →+ G} {l l' : G → Site} {x : G} {u v w : Site} {R D : ℝ}
variable {G' : Type} [AddCommGroup G'] [Fintype G']
variable {q' : Site →+ G'} {m : G' → Site} {D' : ℝ}

open Classical in
/-- A translate with center z is retained if and only if its whole
fundamental domain fits. The centers lie in the period lattice of q. -/
def starts (q : Site →+ G) (l : G → Site) (m : G' → Site) :=
  (region m).filter fun z => q z = 0 ∧ ∀ x, z+l x ∈ region m

def place (q' : Site →+ G') (l : G → Site) (y : G') (i : G) := y + q' (l i)

def lay (q : Site →+ G) (l : G → Site) (q' : Site →+ G') (m : G' → Site)
    (x : ↥(starts q l m) × G) := q' (x.1.val+l x.2)

omit [AddCommGroup G'] in
open Classical in
lemma start_spec (z : ↥(starts q l m)) :
    q z.val = 0 ∧ ∀ x, z.val+l x ∈ region m :=
  (Finset.mem_filter.mp z.property).2

lemma lay_inj (a : Nearest q l) (b : Nearest q' m) :
    Function.Injective (lay q l q' m) := by
  rintro ⟨i,x⟩ ⟨j,y⟩ h
  have he : i.val+l x = j.val+l y := by
    rw [← b.mem.mp ((start_spec i).2 x),← b.mem.mp ((start_spec j).2 y)]
    exact congrArg m h
  have hc := congrArg q he
  rw [map_add,map_add,(start_spec i).1,(start_spec j).1,a.section',a.section',
    zero_add,zero_add] at hc
  subst y
  exact Prod.ext (Subtype.ext (add_right_cancel he)) rfl

lemma lay_border (a : Nearest q l) (b : Nearest q' m)
    (h : ∀ x, ‖xy (l x)‖ ≤ D) (y : G') (hy : y ∉ Set.range (lay q l q' m)) :
    m y ∈ border (region m) (2*D) := by
  classical
  rw [in_border]
  refine ⟨b.owns _,?_⟩
  by_contra! hn
  let i := q (m y)
  let z := m y - l i
  have ht (x : G) : z + l x ∈ region m := by
    rw [show z+l x = m y + (l x-l i) by unfold z;abel]
    apply hn
    rw [xy_sub]
    exact (norm_sub_le ..).trans (by linarith [h x,h i])
  have hz : z ∈ starts q l m := by
    refine Finset.mem_filter.mpr ⟨?_,?_,ht⟩
    · simpa only [a.zero,add_zero] using ht 0
    · simp [z,a.section',i]
  exact hy ⟨(⟨z,hz⟩,i),by simp [lay,z,b.section']⟩

open Classical in
def omitted {A B : Type} [Fintype B] (f : A → B) := Finset.univ.filter (· ∉ Set.range f)

lemma not_laid {A B : Type} [Fintype B] {f : A → B} {y : B} :
    y ∈ omitted f ↔ y ∉ Set.range f := by
  classical
  simp [omitted]

lemma omitted_size {A B : Type} [Fintype A] [Fintype B] {f : A → B}
    (h : Function.Injective f) : ((omitted f).card:ℝ) = vol B - vol A := by
  classical
  have he : omitted f = Finset.univ \ Finset.univ.image f := by
    ext y
    simp [not_laid]
  rw [he,Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_image_of_injective _ h,
    Finset.card_univ,Finset.card_univ,Nat.cast_sub (Fintype.card_le_of_injective f h)]
  rfl

theorem lay_loss (a : Nearest q l) (b : Nearest q' m)
    (h : ∀ x, ‖xy (l x)‖ ≤ D) (h' : ∀ y, ‖xy (m y)‖ ≤ D') :
    vol G' - (starts q l m).card * vol G ≤ 16*D*(2*D'+1) := by
  have hh : (omitted (lay q l q' m)).card ≤ (border (region m) (2*D)).card :=
    Finset.card_le_card_of_injOn m (fun y hy => lay_border a b h y (not_laid.mp hy))
      (Function.LeftInverse.injective b.section').injOn
  have hd := (norm_nonneg _).trans (h 0)
  have ht (z : Site) (hz : z ∈ region m) : ‖xy z‖ ≤ D' := by
    rw [← b.mem.mp hz]
    exact h' _
  have hu := (Nat.cast_le.mpr hh).trans (b.border_bound ht (by linarith))
  rw [omitted_size (lay_inj a b)] at hu
  simpa only [vol,Fintype.card_prod,Fintype.card_coe,Nat.cast_mul,
    show 8*(2*D) = 16*D by ring] using hu

end Holsm
