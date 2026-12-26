module

public import Holsm.SpinCover

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate
open Classical

namespace Holsm

namespace Spin

variable {I K D : Type}

@[simp] lemma move_apply (t : Site) (f : I ↪ Site) (i : I) : move t f i = t+f i := rfl

lemma move_zero (f : I ↪ Site) : move 0 f = f := Function.Embedding.ext fun _ => zero_add _

lemma move_add (t z : Site) (f : I ↪ Site) :
    move (t+z) f = move t (move z f) := Function.Embedding.ext fun _ => add_assoc _ _ _

lemma move_trans (t : Site) (f : I ↪ K) (g : K ↪ Site) :
    move t (f.trans g) = f.trans (move t g) := rfl

variable [Fintype I] [Fintype K] [Fintype D]

def sites (f : I ↪ Site) : Finset Site := Finset.univ.image f

lemma sites_iff {f : I ↪ Site} {z : Site} : z ∈ sites f ↔ ∃ i, f i = z := by
  simp [sites]

lemma in_sites (f : I ↪ Site) (i : I) : f i ∈ sites f := sites_iff.mpr ⟨i,rfl⟩

@[simp] lemma sites_inc (s : Finset Site) : sites (inc s) = s := by
  ext z
  rw [sites_iff]
  exact ⟨by rintro ⟨i,rfl⟩; exact i.property,fun h => ⟨⟨_,h⟩,rfl⟩⟩

def withinSites (f : I ↪ Site) {s : Finset Site} (h : sites f ⊆ s) : I ↪ ↥s where
  toFun i := ⟨f i,h (in_sites f i)⟩
  inj' := fun _ _ he => f.injective (congrArg Subtype.val he)

/-- Centers at which a translate of g meets f. -/
def touch (f : I ↪ Site) (g : K ↪ Site) : Finset Site :=
  Finset.univ.image (fun ij : I × K => f ij.1 - g ij.2)

lemma touches {f : I ↪ Site} {g : K ↪ Site} {z : Site} :
    z ∈ touch f g ↔ ∃ i j, f i = move z g j := by
  simp only [touch,Finset.mem_image,Finset.mem_univ,true_and,move_apply,Prod.exists,
    sub_eq_iff_eq_add]

lemma touch_trans (e : D ↪ I) (f : I ↪ Site) (g : K ↪ Site) :
    touch (e.trans f) g ⊆ touch f g := by
  intro z hz
  obtain ⟨i,j,hij⟩ := touches.mp hz
  exact touches.mpr ⟨e i,j,hij⟩

lemma touches_move {t z : Site} {f : I ↪ Site} {g : K ↪ Site} :
    z ∈ touch (move t f) g ↔ z-t ∈ touch f g := by
  simp only [touches,move_apply]
  exact exists_congr fun i => exists_congr fun j => by rw [sub_add_eq_add_sub,
    eq_sub_iff_add_eq,add_comm t]

lemma touches_neg {f : I ↪ Site} {g : K ↪ Site} {z : Site} :
    z ∈ touch f g ↔ -z ∈ touch g f := by
  simp only [touches,move_apply]
  constructor
  · rintro ⟨i,j,h⟩
    exact ⟨j,i,by rw [h]; abel⟩
  · rintro ⟨j,i,h⟩
    exact ⟨i,j,by rw [h]; abel⟩

end Spin

end Holsm
