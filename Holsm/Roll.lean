module

public import Holsm.Origin

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate
open Classical

namespace Holsm

namespace Spin

variable {σ ι : Type} [Fintype σ] [DecidableEq σ] [Fintype ι]
variable {A : Model σ ι} {p p' : Period} {J M : ℝ}
variable {x y : p.G} {z t w : Site} {R : ℝ}
open Ward

structure Clear (A : Model σ ι) (p : Period) (J R : ℝ) : Prop where
  reg : Regular A p J
  radius : 0 ≤ R
  wide : 30*(R+J) ≤ side p.G/J

def mask (A : Model σ ι) (R : ℝ) (p : Period) (x : p.G) (D : Finset p.G) :=
  (A.window R).filter fun u => x+p.q u ∈ D

/-- Unwrapping a fixed test only requires the shortest period to be long. -/
structure Unrolled (A : Model σ ι) (p : Period) (J R : ℝ) : Prop where
  room : Room A p J
  radius : 0 ≤ R
  space : NoWrap p.q (3*(R+J))

namespace Unrolled

variable (c : Unrolled A p J R)

lemma span (c : Unrolled A p J R) : 2*(R+J) < 3*(R+J) := by
  linarith [c.radius,c.room.size.pos]

def roll (c : Unrolled A p J R) (x : p.G) : ↥(A.window R) ↪ p.G where
  toFun u := x+p.q u
  inj' := fun u v he => Subtype.ext (c.space.injective (add_left_cancel he)
    (by linarith [c.span,Model.short_window c.room.size c.radius u,
      Model.short_window c.room.size c.radius v]))

lemma into (x : p.G) (i : ↥(centers R)) :
    (A.translate i).trans (c.roll x) = c.room.cluster (x+p.q i) := by
  apply Function.Embedding.ext
  intro s
  change x+p.q (i.val+s.val) = x+p.q i+p.q s
  rw [map_add,add_assoc]

include c in
lemma center_sum {V : Type} [AddCommMonoid V] (x : p.G) (u : p.G → V) :
    ∑ i : ↥(centers R), u (x+p.q i) = ∑ j ∈ patch p.d x R, u j := by
  refine Finset.sum_bij (fun i _ => x+p.q i.val) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro i _
    rw [patch_iff,c.room.grid.sep_symm,sep,add_sub_cancel_left]
    exact (p.shortest.short _).trans (centers_norm c.radius i)
  · intro i _ j _ hij
    exact Subtype.ext (c.space.injective (add_left_cancel hij)
      (by linarith [c.span,c.room.size.pos,centers_norm c.radius i,centers_norm c.radius j]))
  · intro j hj
    have ht := patch_iff.mp hj
    rw [c.room.grid.sep_symm] at ht
    refine ⟨⟨p.line (j-x),?_⟩,Finset.mem_univ _,?_⟩
    · rw [centers_eq c.radius]
      exact mem_square.mpr ht
    · simp [p.shortest.section']

lemma patch_image (x : p.G) :
    onSites σ (c.roll x) (A.patchH R) = fragmentOf p.d c.room.term x R := by
  simp only [Model.patchH,map_sum,onSites_nested,c.into,fragment_eq]
  exact c.center_sum _ c.room.term

lemma sampled (hl : J ≤ M) (x : p.G) (D : Finset p.G) (v : Plane) (i : ↥(centers R)) :
    let X := polarization p.d (atom A p) D M A.ρ v (x+p.q i)
    let B := c.room.term (x+p.q i)
    onSites σ (c.roll x) (A.patchCurrent (mask A R p x D) v i) = bracket B X ∧
      onSites σ (c.roll x) (onSites σ (A.translate i) (contactAt A v
        (fun s => i.val+s.val ∈ mask A R p x D))) = diamag B X := by
  have hm (s : ↥A.S) : i.val+s.val ∈ mask A R p x D ↔ (x+p.q i)+p.q s ∈ D := by
    simp only [mask,Finset.mem_filter,A.in_window i s,true_and,map_add,add_assoc]
  have he := c.room.local_flow hl D v _ hm
  simp only [Model.patchCurrent,onSites_nested,c.into]
  exact ⟨he.1.symm,he.2.symm⟩

lemma roll_test (hl : J ≤ M) (x : p.G) (D : Finset p.G) (s : ℝ) (v : Plane) :
    onSites σ (c.roll x) (A.test R (mask A R p x D) s v) =
      anchored p.d c.room.term c.room.herm (polarization p.d (atom A p) D M A.ρ v)
        R s x := by
  let Y := fun y => bracket (c.room.term y) (polarization p.d (atom A p) D M A.ρ v y)
  have hh := c.sampled hl x D v (origin R)
  have ht : x + p.q (origin R) = x := by simp [origin]
  simp only [ht] at hh
  have he : onSites σ (c.roll x)
      (∑ i : ↥(centers R), A.patchCurrent (mask A R p x D) v i) =
      ∑ j ∈ patch p.d x R, Y j := by
    rw [map_sum,← c.center_sum x Y]
    exact Finset.sum_congr rfl fun i _ => (c.sampled hl x D v i).1
  rw [Model.test,meter_map _ _ (fragment_herm p.d c.room.herm x R) (c.patch_image x),
    he,hh.1,Model.patchContact,hh.2]
  rfl

end Unrolled

lemma Clear.unrolled (c : Clear A p J R) : Unrolled A p J R :=
  ⟨c.reg.room,c.radius,c.reg.space.mono (by linarith [c.wide,c.radius,c.reg.size.pos])⟩

end Spin

end Holsm
