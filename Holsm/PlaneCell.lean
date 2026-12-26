module

public import Holsm.Variation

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

def cell (p : Period) (t : Site) : p.G ↪ Site where
  toFun x := t+p.cut x
  inj' := fun _ _ he => Function.LeftInverse.injective p.nearest.section' (add_left_cancel he)

@[simp] lemma cell_apply (p : Period) (t : Site) (x : p.G) : cell p t x = t+p.cut x := rfl

lemma cell_project (p : Period) (t : Site) (x : p.G) :
    p.q (cell p t x-t) = x := by simp [p.nearest.section']

lemma cell_off (p : Period) (t : Site) {x : p.G} (hx : x ∉ cutSites p.cut R) (hw : ‖xy w‖ ≤ R) :
    cell p t (x+p.q w) = cell p t x+w := by rw [cell_apply,uncut p.nearest hx hw,← add_assoc,cell_apply]

lemma cell_sites (p : Period) (t : Site) (A : Model σ ι) :
    sites (cell p t) ⊆ touch (cell p t) (inc A.S) := by
  intro z hz
  obtain ⟨i,rfl⟩ := sites_iff.mp hz
  exact touches.mpr ⟨i,⟨0,A.center⟩,(add_zero _).symm⟩

def fringe (p : Period) (t : Site) (A : Model σ ι) :=
  touch (cell p t) (inc A.S) \ sites (cell p t)

lemma on_fringe (h : Bounds A J) (hz : z ∈ fringe p t A) :
    ∃ x ∈ cutSites p.cut J, ∃ s : ↥A.S, z = cell p t x - s.val := by
  obtain ⟨ha,hb⟩ := Finset.mem_sdiff.mp hz
  obtain ⟨x,s,hs⟩ := touches.mp ha
  have he : z = cell p t x-s.val := (eq_sub_iff_add_eq.mpr hs.symm)
  refine ⟨x,?_,s,he⟩
  by_contra hn
  have hu : ‖xy (-s.val)‖ ≤ J := by simpa using h.support s
  exact hb (sites_iff.mpr ⟨x+p.q (-s.val),by rw [cell_off p t hn hu,← sub_eq_add_neg,← he]⟩)

lemma fringe_size (p : Period) (t : Site) (h : Bounds A J) :
    (fringe p t A).card ≤ (cutSites p.cut J).card * A.S.card := by
  let g := fun a : p.G × Site => cell p t a.1 - a.2
  have hs : fringe p t A ⊆ ((cutSites p.cut J) ×ˢ A.S).image g := by
    intro z hz
    obtain ⟨x,hx,s,he⟩ := on_fringe h hz
    exact Finset.mem_image.mpr ⟨(x,s),Finset.mem_product.mpr ⟨hx,s.property⟩,he.symm⟩
  exact (Finset.card_le_card hs).trans (Finset.card_image_le.trans_eq (Finset.card_product _ _))

/-- A center with room to move by J in any direction is uncut. -/
lemma Regular.clean (a : Regular A p J) (hx : 3*(sep p.d 0 x+J) < side p.G/J) :
    x ∉ cutSites p.cut J := by
  rw [a.room.grid.sep_symm,sep,sub_zero] at hx
  have he : p.cut x = p.line x := by
    have ht := p.nearest.unique a.space (u:=p.line x)
      (by change 3*‖p.d x‖ < _;linarith [a.size.pos])
    rwa [p.shortest.section'] at ht
  intro hn
  obtain ⟨_,u,hu,hb⟩ := in_border.mp (cut_iff.mp hn)
  apply hb
  apply p.nearest.mem.mpr
  apply p.nearest.unique a.space
  rw [xy_add,he]
  have ht : ‖xy (p.line x)‖ = ‖p.d x‖ := rfl
  linarith [norm_add_le (xy (p.line x)) (xy u)]

abbrev Seam (A : Model σ ι) (p : Period) (t : Site) (J : ℝ) :=
  ↥(cutSites p.cut J) ⊕ ↥(fringe p t A)

def address (k : Seam A p t J) : p.G :=
  Sum.elim (fun i => i.val) (fun z => p.q (z.val-t)) k

lemma Regular.far (a : Regular A p J) (hl : 64*J ≤ side p.G/J)
    (k : Seam A p t J) (hy : sep p.d 0 y ≤ side p.G/J/10) :
    2*J < sep p.d (address k) y := by
  by_contra! hh
  have ht := a.room.grid.tri 0 y (address k)
  rw [a.room.grid.sep_symm y (address k)] at ht
  have hu : sep p.d 0 (address k) ≤ side p.G/J/10+2*J := by linarith
  rcases k with i | z
  · change sep p.d 0 i.val ≤ _ at hu
    exact a.clean (by linarith [a.size.pos]) i.property
  · obtain ⟨x,hx,s,hs⟩ := on_fringe a.size z.property
    have he : address (Sum.inr z : Seam A p t J) = x - p.q s := by
      change p.q (z.val-t) = _
      rw [hs,sub_right_comm,map_sub,cell_project]
    rw [he] at hu
    have hb : sep p.d (x-p.q s) x ≤ J := by
      rw [a.room.grid.sep_symm,sep,sub_sub_cancel]
      exact (p.shortest.short _).trans (a.size.support s)
    exact a.clean (by linarith [a.size.pos,a.room.grid.tri 0 (x-p.q s) x]) hx

end Spin

end Holsm
