module

public import Holsm.PlaneWall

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
variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
variable (r : Representation σ F)

lemma project_meeting (he : z+w = cell p t x) : p.q (z-t) + p.q w = x := by
  rw [← map_add,sub_add_eq_add_sub,he,cell_project]

namespace Representation

lemma atSite_term (a : Room A p J) (h : 2*J < sep p.d (p.q (z-t)) y) :
    Commute (r.atSite A z) (r.π (cell p t) (a.term y)) := by
  rw [Room.term,r.nest]
  apply r.comm
  intro i j he
  have hh : p.q (z-t)+p.q i = y+p.q j := project_meeting (w:=i.val) (x:=y+p.q j) he
  have hu : p.q (z-t)-y = p.q (j.val-i.val) := by
    rw [map_sub p.q j.val i.val]
    exact sub_eq_sub_iff_add_eq_add.mpr (hh.trans (add_comm ..))
  rw [sep,hu] at h
  have ht := p.shortest.short (j.val-i.val)
  rw [xy_sub] at ht
  exact (not_lt.mpr (ht.trans ((norm_sub_le ..).trans
    (by linarith [a.size.support i,a.size.support j])))) h

lemma atSite_atom (a : Room A p J) (h : J < sep p.d (p.q (z-t)) y) (i : ι) :
    Commute (r.atSite A z) (r.π (cell p t) (atom A p i y)) := by
  rw [atom,r.nest]
  apply r.comm
  intro k _ he
  have hh : p.q (z-t)+p.q k = y := project_meeting (w:=k.val) (x:=y) he
  rw [a.grid.sep_symm,sep,← hh,add_sub_cancel_left] at h
  exact (not_lt.mpr ((p.shortest.short _).trans (a.size.support k))) h

lemma seam_term (a : Room A p J) (k : Seam A p t J) (h : 2*J < sep p.d (address k) y) :
    Commute (r.seam a t k) (r.π (cell p t) (a.term y)) := by
  rcases k with i | z
  · exact (r.atSite_term (z:=cell p t i) (t:=t) a (by rw [cell_project];exact h)).sub_left
      ((a.disjoint i y h).map _)
  · exact r.atSite_term a h

lemma seam_atom (a : Room A p J) (k : Seam A p t J) (h : J < sep p.d (address k) y)
    (i : ι) : Commute (r.seam a t k) (r.π (cell p t) (atom A p i y)) := by
  rcases k with x | z
  · exact (r.atSite_atom (z:=cell p t x) (t:=t) a (by rw [cell_project];exact h) i).sub_left
      ((a.off i x y h).map _)
  · exact r.atSite_atom a h i

lemma seam_density (a : Room A p J) (k : Seam A p t J) (h : 2*J < sep p.d (address k) y) :
    Commute (r.seam a t k) (r.π (cell p t) (density A p y)) := by
  simp only [density,weave,map_sum,map_smul]
  apply Commute.sum_right
  intro i _
  apply Commute.sum_right
  intro s _
  apply Commute.smul_right
  apply r.seam_atom a
  have hb : sep p.d (y-p.z s) y ≤ 1 := by
    rw [a.grid.sep_symm,sep,sub_sub_cancel]
    exact (p.shortest.short _).trans (step_short s)
  linarith [a.grid.tri (address k) (y-p.z s) y,a.size.one]

lemma seam_shift (a : Room A p J) [Nonempty σ] (k : Seam A p t J)
    (h : 2*J < sep p.d (address k) y) :
    Commute (r.seam a t k) (r.π (cell p t) (a.box.h y)) := by
  change Commute _ (r.π (cell p t) (a.term y - ((a.bottom/vol p.G:ℝ):ℂ) • 1))
  rw [map_sub,map_smul,map_one]
  exact (r.seam_term a k h).sub_right ((Commute.one_right _).smul_right _)

end Representation

end Spin

end Holsm
